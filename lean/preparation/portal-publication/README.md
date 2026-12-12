# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Interval Property of Factorization Length Sets in the Reduced Skeleton Monoid

## Original statement

    Let $S^\sharp$ be the reduced multiplicative monoid of nonempty spectral duality skeletons. For each nonunit $a\in S^\sharp$, let $\mathsf{L}(a)$ be the set of numbers of factors in all factorizations of $a$ into atoms of $S^\sharp$. Is $\mathsf{L}(a)$ an integer interval for every such $a$? Equivalently, for every nonunit $a\in S^\sharp$ and all $i,j,k\in\mathbb{N}$ with $i\le j\le k$, does $i,k\in\mathsf{L}(a)$ imply $j\in\mathsf{L}(a)$?

## Source or original work

    Juan Antonio Vega Coso. The semiring of spectral duality skeletons: cancellation, characters and factorization. Version two, November 2026. Section Seven, item four, second question, page thirty-three.

## Definitions and assumptions

    An element of $S^\sharp$ is a pair $(P,f)$, where $P=\sum_{t\in\mathbb{R}}c_t(P)x^t$ is a nonzero finite formal sum with coefficients in $\mathbb{N}=\{0,1,2,\ldots\}$ and $c_t(P)=c_{-t}(P)$ for every real $t$. The number of fixed points $f\in\mathbb{N}$ satisfies $f\le c_0(P)$ and $f\equiv c_0(P)\pmod 2$.
    
    The product is $(P,f)(Q,g)=(PQ,fg)$, with $x^s x^t=x^{s+t}$. The sole unit is $(1,1)$. An atom is a nonunit $a$ such that every factorization $a=bc$ with $b,c\in S^\sharp$ has a unit factor. By Proposition 4.1 of the paper, every nonunit admits a factorization into atoms and has a finite set of lengths.
