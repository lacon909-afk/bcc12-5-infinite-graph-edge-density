# Average edge density in an infinite graph (BCC12.5)

For a countably infinite graph $G$, let $d_n$ be the average edge density of its distinct labeled induced subgraphs on $[n]$. The construction gives a single $G$ with $\liminf d_n=1/4$ and $\limsup d_n=3/4$. It answers the induced-subgraph question explicitly posed by Peter Cameron in 2011.

For ordinary subgraphs, the Janson–Uzzell theorem gives the limit $(1-1/r)/2$. Here $r$ is the largest number of parts for which $G$ contains every balanced complete $r$-partite graph as a subgraph. Set $1/r=0$ if the number of parts is unbounded.

[Cameron’s 1989 problem](https://maths.qmul.ac.uk/~pjc/bcc/allprobs.pdf#page=3) · [Induced-subgraph formulation](https://cameroncounts.wordpress.com/2011/05/19/graph-limits-and-random-graphs/) · [Janson–Uzzell](https://arxiv.org/abs/1404.2456)

## Proof and verification

- [Full proof in Chinese](BCC125.pdf)
- [LuaLaTeX source](BCC125.tex)
- [Lean verification of supporting lemmas](BCC125.lean)

The Lean file checks cutoff preservation in the diagonal argument, both quadratic inequalities in the mixed counting bound, and the obstruction to convergence given the two subsequential limits. The infinite graph and its asymptotic enumeration are proved in the paper. Compile the companion file with `lake env lean BCC125.lean` in a Lean 4.21.0 project with Mathlib v4.21.0.

## 中文摘要

构造一张可数无限图，其 $n$ 顶点有标号诱导子图的平均边密度下极限为 $1/4$、上极限为 $3/4$。普通子图的平均边密度由单调图类定理给出收敛公式。
