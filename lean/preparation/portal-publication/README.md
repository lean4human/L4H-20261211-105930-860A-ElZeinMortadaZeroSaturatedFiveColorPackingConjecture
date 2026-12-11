# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Five-color packing conjecture for zero-saturated subcubic graphs

## Original statement

    Every zero-saturated subcubic graph $G$ with $g_3(G)=4$ and $G\not\cong G_1$ admits a $(2,2,2,2,4)$-packing coloring.

## Source or original work

    Ayman El Zein and Maidoun Mortada. arXiv 2603.25113, version one, 2026. Page four, Table One, second zero-saturation entry in the Conjectured column. The exceptional graph is the left-hand graph in Figure Two on page twenty-four.

## Definitions and assumptions

    Graphs are finite, simple, and undirected. A subcubic graph has maximum degree at most three. It is zero-saturated if no two vertices of degree three are adjacent. The local girth $g(v)$ is the length of a shortest cycle containing $v$, or $\infty$ if none exists. For a graph with a vertex of degree three, $g_3(G)=\max\{g(v):d_G(v)=3\}$. Thus $g_3(G)=4$ means every vertex of degree three lies on a triangle or a four-cycle, and at least one such vertex lies on a four-cycle and on no triangle. The graph $G_1$ consists of two endpoints joined by three internally vertex-disjoint paths of lengths $2,2,3$, as drawn in Figure Two. The exception excludes graphs isomorphic to $G_1$. A $(2,2,2,2,4)$-packing coloring uses five labeled classes, any of which may be empty. Distinct vertices in the same one of the first four classes must have distance greater than $2$, and distinct vertices in the fifth class must have distance greater than $4$. Vertices in different connected components have distance $\infty$.
