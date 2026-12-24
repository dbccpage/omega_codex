# Report fibers under finite update words

The source equivalence is [Bridge.lean](../../../atlas/archive/001_contextual_prediction_and_self_certification/lean4/Bridge.lean#L24). The two directional obligations are [finite-word preservation](../../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#claim-aud-826ce1e0f74c388f6504) and [single-update preservation](../../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#claim-aud-40872f5f371345e6eb80).

Let \(r:S\to R\) be a report and \(F_u:S\to S\) a deterministic update for each permitted letter \(u\). Assume \(r(s)=r(t)\) implies \(r(F_u(s))=r(F_u(t))\) for every \(u\). Apply this implication at the head of a word and induct on the tail. The empty word leaves both states unchanged. Conversely, if every finite word preserves report equality, the singleton word \([u]\) gives the single-update condition.

[ReportFibers.lean](../../../lean4/ReportFibers.lean) checks both directions for arbitrary types in Lean 4.35.0. The declarations have no axiom dependencies.

[The Rust checker](../../../code/rust/src/report_fibers.rs) works on a finite report table and total transition rows. It compares each member of a report fiber with a representative after each update. A returned pair is a counterexample of length one. If every representative comparison passes, equality after each update holds throughout each fiber, so the Lean induction applies to this finite model. [The tests](../../../code/rust/tests/report_fibers.rs) compare against reachability in the paired-state graph for all 5,832 binary report and two-update tables on three states, and validate empty domains and malformed rows. This is an independent finite check of the implementation. A Lean-to-Rust refinement proof is outside the evidence here.

Replay from the repository root with `lean +leanprover/lean4:v4.35.0 lean4/ReportFibers.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml`.
