# Sharp finite bounded-loss transfer

Fix two equal-mass vectors and write their coordinate differences as $d_i$. Let $M=\sum_i\max(d_i,0)$. Since $\sum_i d_i=0$, the sum of negative magnitudes equals $M$, and $2M=\sum_i |d_i|$.

For losses $0\le L_i\le B$, the signed gap $\sum_i d_i L_i$ lies between $-BM$ and $BM$. Positive coordinates contribute at most $Bd_i$, and negative coordinates contribute at least $Bd_i$. The loss equal to $B$ on positive coordinates and zero elsewhere attains $BM$. With positive $B$, dividing by $B$ recovers the unit-interval bound. Nonnegative normalized masses give its probability interpretation. [Archived theorem](../../../atlas/archive/001_contextual_prediction_and_self_certification/contextual_prediction_monograph.md#62-statistical-experiment-simulation).

[Lean](../../../lean4/BoundedLoss.lean) checks the half-L1 identity, both inequalities, and attainment in exact integer units. The [Rust implementation](../../../code/rust/src/bounded_loss.rs) checks equal lengths, positive loss scale, loss range, and equal mass before returning the exact gap numerator, half-L1 mass, and attaining event. The integer specialization has separate evidence from the archived real-valued theorem. The result concerns a supplied pair of vectors, so a simulation kernel and a bound uniform over parameters remain separate inputs to risk transfer.

The [tests](../../../code/rust/tests/bounded_loss.rs) replay 3,136 balanced signed-difference and bounded-loss combinations against independent half-L1 and dot-product calculations. They also check error cases and exact products beyond machine width.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml`.
