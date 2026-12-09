import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Pi

open Finset Polynomial
open scoped BigOperators

private abbrev HessenbergEdge {n : ℕ} (h : Fin n → Fin n) (i j : Fin n) : Prop :=
  i < j ∧ j ≤ h i

private def hessenbergGraph {n : ℕ} (h : Fin n → Fin n) : SimpleGraph (Fin n) where
  Adj i j := HessenbergEdge h i j ∨ HessenbergEdge h j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i => by simp [HessenbergEdge]⟩

private def ascents {n : ℕ} {α : Type} [LinearOrder α]
    (h : Fin n → Fin n) (c : Fin n → α) : ℕ :=
  ((univ : Finset (Fin n × Fin n)).filter
    (fun ij => HessenbergEdge h ij.1 ij.2 ∧ c ij.1 < c ij.2)).card

private abbrev Cuts (m : ℕ) := Finset (Fin m)

private def rankAt {m : ℕ} (T : Cuts m) (i : Fin (m + 1)) : ℕ :=
  (T.filter (fun j => j.val < i.val)).card

private def cutWord {m : ℕ} (T : Cuts m) (i : Fin (m + 1)) : Fin (T.card + 1) :=
  ⟨rankAt T i, Nat.lt_succ_of_le (card_filter_le _ _)⟩

/-- In cut coordinates, a fundamental element contains each monomial whose strict
positions contain S. The coefficient is one because its sorted word is unique. -/
private noncomputable def fundamental {m : ℕ} (S : Cuts m) : Cuts m → ℝ :=
  fun T => if S ⊆ T then 1 else 0

private noncomputable def monomialImage {m : ℕ} (T : Cuts m) : Polynomial ℝ :=
  X ^ (T.card + 1) * (1 - X) ^ (m - T.card)

private noncomputable def psi (m : ℕ) : (Cuts m → ℝ) →ₗ[ℝ] Polynomial ℝ where
  toFun f := ∑ T : Cuts m, f T • monomialImage T
  map_add' f g := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_smul, RingHom.id_apply, smul_sum, smul_eq_mul]

private theorem psi_fundamental {m : ℕ} (S : Cuts m) :
    psi m (fundamental S) = X ^ (S.card + 1) := by
  classical
  let available : Finset (Fin m) := univ \ S
  have hAvailable : available.card = m - S.card := by
    simp [available, card_sdiff_of_subset (subset_univ S)]
  have hreindex :
      (∑ T ∈ (univ : Finset (Cuts m)).filter (S ⊆ ·), monomialImage T) =
      ∑ U ∈ available.powerset,
        X ^ (S.card + 1) * (X ^ U.card * (1 - X) ^ (available.card - U.card)) := by
    rw [← powerset_univ (α := Fin m), ← Icc_eq_filter_powerset,
      Icc_eq_image_powerset (subset_univ S), sum_image]
    · refine sum_congr rfl fun U hU => ?_
      have hdis : Disjoint S U :=
        disjoint_sdiff_self_right.mono_right (mem_powerset.1 hU)
      have hcard := card_union_of_disjoint hdis
      have hpow : (S ∪ U).card + 1 = (S.card + 1) + U.card := by omega
      have hexp : m - (S ∪ U).card = available.card - U.card := by omega
      rw [monomialImage, hpow, hexp, pow_add, mul_assoc]
    · intro U hU V hV hUV
      exact disjoint_injOn_union_left S
        (disjoint_sdiff_self_right.mono_right (mem_powerset.1 hU))
        (disjoint_sdiff_self_right.mono_right (mem_powerset.1 hV))
        (by simpa only [Finset.union_comm S] using hUV)
  change (∑ T : Cuts m, (if S ⊆ T then (1 : ℝ) else 0) • monomialImage T) = _
  simp only [ite_smul, one_smul, zero_smul, ← sum_filter]
  rw [hreindex, ← mul_sum, sum_pow_mul_eq_add_pow]
  simp

/-- Two words contribute the same monomial exactly when every color has
the same multiplicity in the two words. -/
private abbrev SameMonomial {n : ℕ} {α : Type} (c w : Fin n → α) : Prop :=
  (List.ofFn c).Perm (List.ofFn w)

private def palette {n : ℕ} (w : Fin n → ℕ+) : Finset ℕ+ := univ.image w

/-- The literal coefficient of the coloring sum at the monomial with color
word w. A coloring contributing to this coefficient uses colors in w. -/
private noncomputable def sourceColorings {n : ℕ} (h : Fin n → Fin n) (w : Fin n → ℕ+) :
    Finset (Fin n → palette w) := by
  classical
  exact univ.filter (fun c =>
    (∃ k : (hessenbergGraph h).Coloring ℕ+, ∀ i, k i = (c i).val) ∧
    SameMonomial (Subtype.val ∘ c) w)

private noncomputable def sourceCoefficient {n : ℕ} (h : Fin n → Fin n) (q : ℝ)
    (w : Fin n → ℕ+) : ℝ :=
  ∑ c ∈ sourceColorings h w, q ^ ascents h (Subtype.val ∘ c)

/-- One actual alphabet word realizing each cut pattern. -/
private def alphabetWord {m : ℕ} (T : Cuts m) : Fin (m + 1) → ℕ+ :=
  Nat.succPNat ∘ Fin.val ∘ cutWord T

private noncomputable def chromaticCoordinates {m : ℕ} (h : Fin (m + 1) → Fin (m + 1))
    (q : ℝ) (T : Cuts m) : ℝ :=
  sourceCoefficient h q (alphabetWord T)

/-- In positive degree the source defines Ψ by its values on the fundamental
basis. The computed monomial formula is a realization of this prescription. -/
private noncomputable def sourcePsi (m : ℕ) : (Cuts m → ℝ) →ₗ[ℝ] Polynomial ℝ :=
  Classical.choose (show ∃ L : (Cuts m → ℝ) →ₗ[ℝ] Polynomial ℝ,
    ∀ S, L (fundamental S) = X ^ (S.card + 1) from ⟨psi m, psi_fundamental⟩)

private noncomputable def sourceImage {n : ℕ} (h : Fin n → Fin n) (q : ℝ) : Polynomial ℝ :=
  match n with
  | 0 => 1
  | m + 1 => sourcePsi m (chromaticCoordinates h q)

/-- Alexandersson–Leite, Question 6.7, final yes/no clause (arXiv:2610.41502v1, p. 29). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (h : Fin n → Fin n), Monotone h →
    (∀ i, i ≤ h i) → ∀ (q : ℝ), 0 ≤ q → (sourceImage h q).Splits
