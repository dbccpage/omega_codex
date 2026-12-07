# Exact scalar minimax on finite record fibers

[The archived scalar recovery theorem](../../../atlas/archive/001_contextual_prediction_and_self_certification/contextual_prediction_monograph.md#61-exact-scalar-recovery-and-memory-capacity) gives endpoint certificates over real-valued tasks. This derivation represents finite input values by integer counts in a common unit. A prediction is represented by twice its value, and a radius by twice its value, so odd midpoints and radii are exact.

For endpoints $\ell(o)\le u(o)$ on an occupied record $o$, the doubled midpoint is $\ell(o)+u(o)$ and the doubled error bound is $u(o)-\ell(o)$. For an integer input $v$ between the endpoints, each of $2v-(\ell+u)$ and $(\ell+u)-2v$ is at most $u-\ell$. Conversely, for any common doubled prediction $c$ and doubled allowance $r$, the endpoint inequalities $2u-c\le r$ and $c-2\ell\le r$ give $u-\ell\le r$. This arithmetic argument also applies when $c$ is real.

[Lean](../../../lean4/FiberMinimax.lean) checks the two inequalities for the integer representation and combines them for a declared radius. The midpoint is feasible if each interval width is at most the radius in doubled units. A same-record pair separated by that width forces the matching lower bound. The axiom reports are checked by the repository verifier. The archived real-valued theorem has its own evidence.

The [Rust generator and verifier](../../../code/rust/src/fiber_minimax.rs) use arbitrary-precision integers. The generator scans each record for the row indices of its extrema and reports one globally widest same-record pair. The verifier checks those indices and their labels, checks every row is covered by its interval, recomputes midpoint and width identities, and checks the attaining pair. The empty input returns zero radius and no witness. Tied widest pairs use lexicographic row-index order in the generator, while the verifier accepts any valid witness.

The [Rust tests](../../../code/rust/tests/fiber_minimax.rs) compare 1,555 small input lists with an independent all-pairs width calculation. They also exercise an odd width at large negative magnitudes and reject certificates with missing coverage, forged extrema, a mismatched radius, or an invalid witness.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/FiberMinimax.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml`.
