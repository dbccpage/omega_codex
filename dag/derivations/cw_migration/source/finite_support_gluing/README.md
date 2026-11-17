# Deterministic gluing on finite support covers

The archives define deterministic gluing by minimizing disagreement between supported local choices. The two archived CHSH tables also expose a wording issue. Full support gives compatible families, while independently chosen supported sections can disagree. [Earlier draft, lines 50–54 and 93](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_004952_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md). [Later draft, lines 34–67 and 119](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

## Local projections and global support

For a finite context \(C_i\), let \(S_i\) be the set of admitted assignments on \(C_i\). An assignment \(t\) on a scope \(U\) is locally admitted if each context \(C_i\) has a section \(s_i\in S_i\) with \(s_i|_{U\cap C_i}=t|_{U\cap C_i}\). If the supports have compatible projections and one context contains \(U\), this condition is equivalent to \(t\) being the restriction of one supported section in a containing context. One direction restricts the condition to that context. The other uses compatibility to find a supported match on every overlap.

The test over every context also works when no individual context contains \(U\). At \(U=\bigcup_i C_i\) it is the global support condition. It tests the restrictions of a single supplied assignment. For smaller \(U\), local admission can hold without a common extension beyond \(U\).

## Minimum overlap defect

For a chosen family \(s\in\prod_i S_i\), the integer defect is
\[
D(s)=\sum_{i<j}\sum_{x\in C_i\cap C_j} \mathbf 1[s_i(x)\ne s_j(x)].
\]
Each shared measurement contributes one comparison for each unordered pair of contexts that contains it. This is Hamming disagreement. When the outcomes are \(0\) and \(1\), the indicator is also the absolute difference. For other numeric labels, their absolute difference may give a different objective.

A zero sum means all overlapping values agree. Define \(g(x)\) using any context containing \(x\). The value is independent of that choice, and \(g|_{C_i}=s_i\) for all \(i\). This global assignment is unique on the covered measurements once the local family is fixed. If the ambient measurement type contains other measurements, Lean takes a default outcome there. Conversely, restrictions of a supported global assignment agree on every overlap and attain zero. Thus a feasible finite product has minimum zero exactly when at least one supported global assignment exists. An empty support leaves the product empty. The empty cover has a single empty family and minimum zero.

In the binary triangle with \(a=b\), \(b=c\), and \(c\ne a\), both outcomes occur in all singleton projections, yet the minimum defect is one. Conversely, a full-support two-context example allows both a zero-defect family and chosen sections that disagree on their shared site. These facts distinguish compatibility of support projections, compatibility of a particular chosen family, and existence of a common supported assignment. The CHSH probability obstruction is treated by the separate [rational repair derivation](../rational_chsh_gluing/README.md).

Lean proves 14 statements about local projection and the finite minimum. Rust computes overlap comparisons from measurement IDs and explores only prefixes whose nonnegative partial cost can improve the best result. It returns an attaining family, and at zero, the assignment on the covered measurements. The search may take exponential time. Six tests include all 4,096 support triples on a binary three-context cycle, with 3,375 feasible products and direct enumeration as the reference. The generic solver also agrees with the one-click solver on the full and sparse Born supports of the archived 18-ray table.

[Lean proof](../../../lean4/FiniteSupportGluing.lean) · [Rust implementation](../../../code/rust/src/finite_support_gluing.rs) · [Rust tests](../../../code/rust/tests/finite_support_gluing.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test finite_support_gluing
~~~
