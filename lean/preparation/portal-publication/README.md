# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nikolov–Savov Conjecture 3.7 on maximal polynomial minorants of renewal masses

## Original statement

    For each integer $k\ge 3$, let
    $$
    A_k=\left\{(p_1,\ldots,p_{k-1})\in\mathbb R^{k-1}: p_i\ge 0\ (1\le i<k),\ \sum_{i=1}^{k-1}p_i\le 1\right\},\qquad
    p_k=1-\sum_{i=1}^{k-1}p_i.
    $$
    For $p\in A_k$, define the renewal masses $u_n(p)$ by
    $$
    u_0(p)=1,\qquad u_n(p)=\sum_{\ell=1}^{\min(n,k)}p_\ell u_{n-\ell}(p)\quad(n\ge 1).
    $$
    Let $\mathcal A_k$ consist of the real polynomials $P$ in $k-1$ variables of total degree at most $k-1$ such that $P(p)\le u_n(p)$ for every $p\in A_k$ and every $n\ge 1$. Order them by $P\preceq R$ when $P(p)\le R(p)$ for every $p\in A_k$. Define
    $$
    Q_k(p)=\prod_{j=1}^{k-1}\left(\sum_{i=1}^{j}p_i\right).
    $$
    Is $Q_k$ maximal in $\mathcal A_k$ for every $k\ge 3$? In other words, does $Q_k\in\mathcal A_k$ hold and does each $P\in\mathcal A_k$ with $Q_k\preceq P$ satisfy $P=Q_k$?

## Source or original work

    Nikolai Nikolov and Mladen Savov, “Properties and conjectures regarding discrete renewal sequences”, arXiv:2307.00545v2 (1 May 2024). §3, Conjecture 3.7, maximality clause, p. 5. The renewal recurrence and product are in §2, equations (2.2) and (2.5), p. 2. The simplex, minorant class and maximality are defined in §2, equations (2.6)–(2.8), p. 3. Proposition 3.5, p. 4, gives the lower bound. Proposition 3.8, p. 5, proves the case k = 3.

## Definitions and assumptions

    The steps are independent and identically distributed on $\{1,\ldots,k\}$ with masses $p_1,\ldots,p_k$. Zero masses are allowed, so the quantifier covers the entire closed simplex, including periodic laws.
