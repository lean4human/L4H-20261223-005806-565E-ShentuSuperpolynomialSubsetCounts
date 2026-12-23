# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does Shentu's subset counting sequence outgrow every power?

## Original statement

    Set $a(1)=1$, $a(2)=2$ and $a(3)=3$. For every integer $n\ge4$, let $a(n)$ count the subsets $S\subseteq\{1,\ldots,n-1\}$ for which $\sum_{k\in S}a(k)=n$. Is it true that for every fixed real $d>0$, $\lim_{n\to\infty}a(n)/n^d=+\infty$?

## Source or original work

    Buyun Shentu introduced the sequence and the growth questions. His revision of December 6 distinguishes the unproved bound on successive terms from the implication it would yield.

## Definitions and assumptions

    Indices are positive integers. Each index may be chosen at most once. Equal values at different indices can be chosen independently, as with $a(1)=a(4)=1$.
