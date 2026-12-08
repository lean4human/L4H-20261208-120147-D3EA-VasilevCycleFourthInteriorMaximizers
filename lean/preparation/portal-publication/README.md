# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Vasilev’s maximizer classification for the fourth power of a cycle in the interior size range

## Original statement

    Let $n\ge 10$ and $5\le k\le n-5$ be integers. On $\mathbb{Z}/n\mathbb{Z}$, join distinct vertices whose distance in the cycle $C_n$ is at most four, and write $e(U)$ for the number of undirected edges with both endpoints in $U$.
    
    Show that the maximum of $e(U)$ over $k$-element sets $U$ is $4k-10$, with the following complete classification of the sets attaining it.
    
    - For $n=10$, necessarily $k=5$. The maximizers are precisely the sets containing exactly one vertex from every antipodal pair $\{x,x+5\}$.
    - For $n\ge 11$, the maximizers are precisely the cyclic intervals $\{a,a+1,\ldots,a+k-1\}$, with addition modulo $n$.

## Source or original work

    Kristiyan Vasilev, The edge-isoperimetric inequality for powers of cycles, arXiv:2601.06912v1, 11 January 2026. arXiv v1, §1, p. 2, the unnumbered maximizer-classification question after Theorem 1. Theorem 1 is on p. 1. The classification question is on printed p. 79 of the proceedings. Mathematics and Education in Mathematics, Proceedings of the Fifty-Fifth Spring Conference of the Union of Bulgarian Mathematicians (2026), pp. 78–84. DOI 10.55630/mem.2026.55.078-084.

## Definitions and assumptions

    The power is exactly four. The integers $n,k$ satisfy $n\ge 10$ and $5\le k\le n-5$. Each candidate set satisfies $U\subseteq\mathbb{Z}/n\mathbb{Z}$ and $|U|=k$. Adjacency uses shortest-walk distance on the underlying cycle.
