# Exact running-intersection repair with local tables

The archived defect is the entrywise \(L_1\) distance from the observed context laws to the marginals of a normalized nonnegative joint distribution. This derivation allows a nonnegative coefficient \(c_i\) per context. Unit coefficients recover the archived objective. [Archived objective, line 67](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Fix a declared running-intersection order of scopes \(C_i\). Every root is disjoint from earlier scopes. The separator \(I_i\) of a child is its intersection with its parent, and contains every earlier measurement in the child. A candidate joint law projects to normalized local tables agreeing along every parent edge. Conversely, the running-intersection gluing theorem extends any family meeting those constraints. Its joint law realizes each local table, so the weighted entrywise \(L_1\) cost is exactly the same in both representations. Lean checks both directions at every rational budget.

The LP has one variable \(R_i(b)\) for each repaired cell and a nonnegative absolute-deviation bound \(t_{i,b}\). Use the two inequalities \(t_{i,b}\ge\pm(R_i(b)-P_i(b))\) with nonnegative slacks and minimize \(\sum_{i,b}c_i t_{i,b}\). A feasible table can take \(t_{i,b}=|R_i(b)-P_i(b)|\). Enforce one normalization row per context. For each separator cell equate the sum of the parent cells and the sum of the child cells that project to it. Since both marginals sum to one, omit the last cell equality. Lean checks this redundancy directly.

Rust validates the order using the same separator layout as joint reconstruction. It clears rational denominators, checks tableau and pivot limits, and verifies primal feasibility, dual feasibility and zero gap against the reduced LP. It independently recomputes the weighted probability residual and constructs a conditional-factor joint witness. Measurements outside the cover take outcome zero. A rejected order rejects that certificate and leaves general joint feasibility to other methods.

With \(L\) total local cells, \(n\) contexts and \(S_i\) cells on a child separator, the standard-form LP uses \(4L+1\) original columns and \(2L+n+1+\sum_i(S_i-1)\) equality rows. Its dense tableau still uses resources that grow with the size of the supplied cover. Neither the LP nor the witness allocates a table indexed by global words.

The tests compare an instance with two distinct separators and disjoint roots against the full exact LP, enumerate the reconstructed atoms to replay all local marginals, and reject a tampered certificate. A rationally weighted case attains \(5/3\) on a 130-measurement ambient space. On its conflicting edges the separator discrepancies are both two. Charging the two edges by \(1/3\) and \(1/2\) respects their shared middle context's weight one and gives the same lower bound. The tests also cover invalid topology, resource limits, and the empty cover.

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Rust implementation](../../../code/rust/src/deficiency_lp/probabilistic_gluing/forest_repair.rs) · [Rust tests](../../../code/rust/tests/probabilistic_gluing.rs) · [Running-intersection gluing](../probabilistic_running_intersection/README.md) · [Full exact LP](../probabilistic_gluing/README.md)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test probabilistic_gluing
~~~
