# Pairwise satisfiability and global obstruction

On Boolean triples $(a,b,c)$, impose $a=b$, $b=c$, and $c\ne a$. The pairs formed by consecutive constraints have witnesses $(0,0,0)$, $(1,0,0)$, and $(0,0,1)$, respectively. Each edge projects onto both values at each endpoint. An equality edge can use the desired value at both endpoints. An inequality edge can use that value at the chosen endpoint and its complement at the other. A joint witness would have $a=c$ by transitivity and $c\ne a$ by the third constraint.

The [active Lean file](../../../lean4/PairwiseGlobalObstruction.lean) proves all three properties without axiom dependencies. Section 4.1 of the [archived manuscript](../../../atlas/archive/002_institutions_that_can_know/institutions_that_can_know_monograph.md) uses the triangle to distinguish the available local evidence from a global witness.

The [Rust checker](../../../code/rust/src/constraint_triangle.rs) enumerates the eight assignments of a Boolean triangle and reports pairwise satisfiability, singleton projection coverage, and global satisfiability. The [tests](../../../code/rust/tests/constraint_triangle.rs) replay the counterexample and compare the global result to even parity across all eight schedules of equality and inequality constraints. The Lean proof concerns the displayed counterexample. The Rust parity comparison covers this finite set of triangles.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/PairwiseGlobalObstruction.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml` from the repository root.
