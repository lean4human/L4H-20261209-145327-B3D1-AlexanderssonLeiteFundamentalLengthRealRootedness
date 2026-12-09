# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Real-rootedness of weighted fundamental-length specializations (Alexandersson–Leite, Question 6.7)

## Original statement

    For a positive integer \(n\), let \([n]=\{1,\ldots,n\}\). Let \(h\colon[n]\to[n]\) be weakly increasing with \(h(i)\ge i\) for every \(i\), and let \(H_h\) be the natural unit interval graph with edges \(\{i,j\}\) for \(i<j\le h(i)\).
    
    For \(q\in\mathbb R_{\ge 0}\), define the chromatic quasisymmetric function
    \[
    X_{H_h}(X;q)=\sum_{\kappa\ \mathrm{proper}}q^{\operatorname{asc}(\kappa)}
      \prod_{i=1}^{n}x_{\kappa(i)},
    \qquad
    \operatorname{asc}(\kappa)=\#\{(i,j):i<j\le h(i),\ \kappa(i)<\kappa(j)\},
    \]
    where \(\kappa\colon[n]\to\mathbb Z_{>0}\). For \(S\subseteq[n-1]\), Gessel's fundamental function \(F_{n,S}\) is the sum of \(x_{a_1}\cdots x_{a_n}\) over \(1\le a_1\le\cdots\le a_n\), with \(a_j<a_{j+1}\) for each \(j\in S\). Define the linear map \(\Psi_t\) by \(\Psi_t(F_{n,S})=t^{|S|+1}\) and \(\Psi_t(1)=1\).
    
    Does \(\Psi_t(X_{H_h}(X;q))\) have only real zeros as a polynomial in \(t\) for every such \(n,h,q\)?

## Source or original work

    Per Alexandersson and Leonardo Saud Maia Leite, Sink Polynomials of Line Graphs and Weighted Matching Polynomials, arXiv:2610.41502v1 (30 October 2026). Question 6.7, final yes/no clause, §6.4, printed p. 29.

## Definitions and assumptions

    The graph has its natural labeling by \([n]\). Proper colorings assign distinct positive integers to the endpoints of each edge. The ascent weight \(q\) is any fixed nonnegative real number, including \(0\), and \(q^0=1\). Real-rootedness means splitting over \(\mathbb R\).
