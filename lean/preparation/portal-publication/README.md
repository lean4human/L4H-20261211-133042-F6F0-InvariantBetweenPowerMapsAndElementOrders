# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An invariant between power-map digraphs and element-order multisets

## Original statement

    For finite groups $G$ and $H$, let $G\sim_5 H$ mean that for every $t\in\mathbb{Z}$ there exists a bijection $f_t:G\to H$ such that $f_t(g^t)=f_t(g)^t$ for every $g\in G$. The bijection may depend on $t$.
    
    Let $G\sim_6 H$ mean that $G$ and $H$ have the same multiset of element orders, counted with multiplicity. Explicitly, for every $n\in\mathbb{N}$ the condition is
    $$
    \#\{g\in G:\operatorname{ord}(g)=n\}=\#\{h\in H:\operatorname{ord}(h)=n\}.
    $$
    
    Write $P_5$ and $P_6$ for the partitions of finite-group isomorphism classes induced by these two relations. Construct a group invariant whose equality relation induces a partition $P$ such that
    $$
    P_5<P<P_6.
    $$

## Source or original work

    Arthur Fernandes, Claudio Qureshi, Lucas Reis and Sávio Ribas. On a class of combinatorial group invariants. arXiv preprint, 2026. Section Six, third alternative of Problem Six dot Two, page twenty-three.

## Definitions and assumptions

    The domain is all finite groups, including the trivial group, taken up to isomorphism. For partitions $A$ and $B$, write $A<B$ if every block of $A$ is contained in a block of $B$ and some block of $B$ contains at least two blocks of $A$. Thus each strict refinement requires a pair of classes in the same coarser block but in different finer blocks.
