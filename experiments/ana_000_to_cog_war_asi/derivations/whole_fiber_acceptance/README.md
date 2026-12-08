# Whole-fiber acceptance

Let \(r:X\to R\) record each state and let \(P(x)\) mean the answer at \(x\) is correct. Define \(W(b)\) by \(\forall x,\ r(x)=b\Rightarrow P(x)\). Then \(W(r(x))\) implies \(P(x)\) by choosing \(x\) itself. For any sound report-only rule \(A\), if \(A(b)\) and \(r(x)=b\), substituting gives \(A(r(x))\), so soundness yields \(P(x)\). Thus \(A\subseteq W\). An empty fiber satisfies \(W\) vacuously. This definition certifies a universal conditional over the supplied model, and gives no witness that a report is realized.

[The active Lean proof](../../../lean4/WholeFiberAcceptance.lean) checks soundness, maximality, and empty fibers without axiom dependencies. The archived [MindContracts source](../../../atlas/archive/001_contextual_prediction_and_self_certification/lean4/MindContracts.lean#L5) supplies the first two arguments. The [ledger](../../../atlas/atlas_claim_ledger.md#claim-claim-ced0b094ac7ea135) links the claims back to the manuscript.

[The Rust implementation](../../../code/rust/src/whole_fiber.rs) stores the labels of supplied counterexamples. Its complement is exactly the greatest sound rule for the supplied finite table. The [tests](../../../code/rust/tests/whole_fiber.rs) independently enumerate all eight possible rules over three labels for each of the 216 report and correctness assignments on three states. The test compares the implementation with the union of the rules that satisfy soundness. Real-world coverage of the supplied table remains an input premise.

Replay from the repository root with `lean +leanprover/lean4:v4.35.0 lean4/WholeFiberAcceptance.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml`.
