# Delayed delivery and coboundary defect

The [RSI monograph](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/docs/pre_integration_monograph.md) connects uncompensated latency, held packets, and timestamp inversions with positive cochain defect. Its [latency fixture](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/code/higher_cell_async_hypergraph.py#L649) changes a selected closing face of an exact cochain when a particular stale-to-live discrepancy is nonzero. Its reordering and rewiring fixture adds a positive amount on a selected face when the model flags fire. These are premises about how the model assembles its cochain.

Fix an oriented simplex \(S=[v_0,\ldots,v_{k+1}]\) and let \(F_i=S\setminus v_i\) inherit that order. At live tick \(t\), let \(a_t(F_i)\) be the live face value, and let \(\sigma(F_i)\le t\) be the delivered timestamp. Write \(a_\sigma(F_i)=a_{\sigma(F_i)}(F_i)\) and \(\Delta_i=a_\sigma(F_i)-a_t(F_i)\). Then

\[
(da_\sigma)(S)-(da_t)(S)=\sum_i(-1)^i\Delta_i.
\]

When the live cochain is closed on \(S\), the delivered defect is nonzero exactly when this sum is nonzero. In particular one nonzero mismatch on \(S\) suffices when every other face of \(S\) agrees. If the complex changes with time, the same identity applies on a newly admitted simplex whenever both live and delivered data are defined on all its faces. A premise of closedness has to hold on that simplex for the comparison with zero to apply.

A stationary source keeps all \(\Delta_i=0\), even across positive lag, holds, or inversions. Nonstationary mismatches also need not produce a defect. At tick one, let edges \(01\) and \(02\) both carry one and edge \(12\) carry zero. The live triangle sum is \(0-1+1=0\). Deliver both edges \(01\) and \(02\) from tick zero, when their values were zero, and deliver edge \(12\) live. The signed mismatch is \(0-(-1)+(-1)=0\). Delaying only edge \(01\) gives defect \(-1\).

[Lean](../../../lean4/CochainExactness.lean) proves the signed identity in every degree, the closed-reference criterion, the triangle single-mismatch case, and the stationary and nonstationary counterexamples. [Rust](../../../code/rust/src/cochain_exactness.rs) computes both sums on the same ordered simplex with rational arithmetic. It requires a timestamp for each face and a value at both needed times, and rejects future timestamps. The [fixtures](../../../code/rust/tests/cochain_exactness.rs) also verify the signed identity on 45 combinations of simplex sizes and live ticks. The derivation addresses the local cochain mechanism. A claim about the resulting termination rate or horizon still needs the trajectory and refusal rules that produce it.

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
