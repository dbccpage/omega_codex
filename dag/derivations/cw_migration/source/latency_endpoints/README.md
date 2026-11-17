# Latency endpoint agreement and warm-up

The archived endpoint predicate checks the equality of the sender's report at the delayed and current ticks in each direction of a covered edge. The correction distinguishes that check from constancy inside the window. Its alternating example depends on where the comparisons begin. [Archived predicate](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/quantum_relational_rsi/OmegaQuantumRelationalRsi/Core.lean#L85), [archived correction](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/REVIEW_CORRECTIONS_2026_10_24.md)

For fixed lag \(\ell\), a complete comparison window at tick \(t\ge\ell\) asks whether \(r_{t-\ell}=r_t\). Reindexing by \(t=s+\ell\) shows that agreement on all complete windows is equivalent to \(r_s=r_{s+\ell}\) for every \(s\). Constancy on the entire window suffices. At lag two the alternating trace \(r_t=t\bmod 2\) passes every complete comparison and changes at every adjacent pair. In particular \(0,1,0\) has agreement at its endpoints.

The archived natural subtraction clips the delayed tick to zero for \(t<\ell\). If all ticks are compared with this convention and a fixed positive lag, agreement forces \(r_t=r_0\) at every tick. For \(t>0\), the compared source is strictly earlier than \(t\), so induction applies. At clipped tick one, the lag-two alternating example compares \(0\) with \(1\) and fails. This warm-up check matters when interpreting a claim of no mismatch over an entire run. A change within a complete window alone gives no deadline for finding a mismatch.

For a finite list \(P\) of directed coverage probes, an exact nonnegative endpoint defect is

\[
D(t)=\sum_{(a,b)\in P} \mathbf 1\!\left[r_a\!\left(\max(0,t-\ell_{ab}(t))\right)\ne r_a(t)\right].
\]

The sum is zero precisely when every comparison agrees. A positive sum has a concrete covered mismatch witness. The result is for this indicator defect, with independent comparisons per direction. A signed simplicial coboundary has a separate criterion that permits cancellation. [Signed difference derivation](../delayed_cochain_defect/README.md)

[Lean](../../../lean4/LatencyEndpoints.lean) proves both warm-up results, the alternating counterexample, and the finite defect equivalences. [Rust](../../../code/rust/src/latency_endpoints.rs) reports one witness per mismatch under either explicit warm-up convention and surfaces missing reports or sites. The [tests](../../../code/rust/tests/latency_endpoints.rs) compare it with a direct endpoint calculation on 6,144 cases across all binary traces of length six, eight lags, six current ticks, and both conventions.

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
