# Authorization in the Genesis programme

Two runs both report “halted.” One leaves a blank tape cell. The other leaves a mark. If the contract accepts only a blank cell, try deciding both runs from the report alone. Then look at the cell and try again. That is the gap the [manuscript](paper.md) studies. First ask whether the report carries what a decision needs. Then ask what the supplied policy permits. [Tape control model](../../../../../../fm/lean/U1/19L57G1/TapeControl.lean)

## One question across the programme

**What must be retained for the parties to tell the difference that matters to them, on the terms of the question they are asking?**

- **Genesis** starts with Jeremy’s question about experience and reciprocal witnessing. In the supplied filing example, two histories give the same joint “no” and respond differently to Liv’s next keep. The local warrant question in U1 asks whose correction reached a grip on this occasion. A model of the reports leaves the original occurrence question open. [U0 filing exercise](../../../ANA-000-PREGEN/levels/05_decision_memory_authority_and_handoff.md#does-tom-still-stand) · [U1 contact](../../../../../../fm/lean/U1/BypassContact.lean) · [OWE-05](../../../../../../dag/derivations/owe_05_occurrence_license/README.md)
- **Witnessed Difference Programme** asks what a reader can retain while still answering the named questions. Its finite behavioral quotient compares whole future readout sequences on a supplied transition model. It makes precise which differences a summary can forget while preserving those answers. [WD2 finite distinction carriers](../01_substantiated/wd2_finite_distinction_carriers.md) · [DER-11 report factorization](../../../../../../dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md)
- **Finite Obstruction Calculus** asks what can be repaired or certified in the supplied system and which action the supplied authority allows. A calculation can settle the evidence question while the policy leaves the action open. Its authority firewall and the authorization replay put that difference in two distinct models. [Authority firewall](../../../../../../atlas/archive/002_finite_obstruction_calculus/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/README.md) · [Replay policy theorem](../../../../../../fm/lean/U1/19L57G1/Replay.lean)
- **Authorization incompleteness** makes the same report question about a specific contract. It then asks a further question about what an allowed class of deciders can compute, even with access to the full proposal. The class and the reduction both have to be supplied. [Paper 0 boundary](../../../../../../fm/lean/Math/ProjectionObstruction/Factorization/AuthorizationBoundary.lean) · [Computability transport](../../../../../../fm/lean/U1/19L57G1/GlobalLift.lean)

## When a decision can use a report

**Statement.** Write `p(x)` for the report and `v(x)` for the contract’s validity bit. One pair with `p(x) = p(y)` and `v(x) ≠ v(y)` rules out any exact decision based on that report. If validity is constant across proposals sharing a report and the reader is given a representative for every attainable report, reading validity on the representative gives an exact answer there.

**Holds on.** The proposals, report, contract, and exactness question are supplied. Constructing a decoder this way uses the representative rule. An allowed implementation over a larger report type also needs a rule for reports the proposals never produce.

**Discharges or extends.** The same equality test applies to Liv’s next decision and the halted tape. Replay adds a binding to the checker, contract, schema, and submitted payload. A separate supplied policy turns a verified status into a terminal.

**Counterexamples and excluded scope.** The marked and blank halted runs defeat the control-only report. In the finite Lean model, a co-located checker can decide the contract when its report carries the needed bit. A physically separate checker receiving only the collapsed report still fails. For arbitrary programs, the class-relative no-decider result additionally needs a proved validity-preserving reduction into the target proposal encoding and evidence that the proposed decision lies in the allowed class. This is where the general proposal-language route stays open.

**Proof and receipts.** The finite Lean core gives the split-fiber obstruction and its positive control. The existing Rust replay distinguishes the marked and blank traces and checks the recorded packet. The concrete pair is `haltedBlank` and `haltedMarked`, both with the control report `stay`. On the supplied policy the packet verifies and the terminal remains `open`. The axiom receipt records the scope of the earlier Lean builds. [Lean core](../../../../../../fm/lean/Authorization/AuthIncompleteness/Core.lean) · [Logical externality](../../../../../../fm/lean/U1/19L57G1/Externality.lean) · [Rust replay](../../../../../../code/rust/auth_incompleteness) · [Recorded recomputation](evidence/replay_results/recompute_report.json) · [Lean verification receipt](../../../../../../dag/derivations/integration/tfqm/authorization_formal_verification.json)

For the controlled-machine route, read the [input-request check](../../../../../../fm/lean/ProofChecks/ComputabilityDtm2InputRequestPlanned.lean), [carrier selection control](../../../../../../fm/lean/Studies/CarrierAdmissionGate.lean), and [finite behavior table](../../../../../../fm/lean/ProofChecks/ComputabilityRiceTheoremImport.lean) alongside the manuscript.

## Replay and extend

From the repository root, run the maintained Rust entry point against the recovered packet:

```powershell
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p tfqm_auth_incompleteness --bin auth_incompleteness_replay -- --root .
```

For a new case, record two proposals, the common report, the protected question, the actual answers, and the policy in force. Try adding just the missing field, then check that it answers the question throughout the declared case set. Record the checked submission and decision separately. If the claim concerns an entire language, add the encoding, decision class, and reduction terms before claiming an impossibility.

The manuscript moved from the experiment shelf at revision `15ed8a5a4189a8253a900ecf1e2cf52dceb7d375`, and the [recovered prospectus](sources/README.md), [recovery notes](RECOVERY_NOTES.md), and [retained evidence](evidence/original/formal_binding_manifest.md) now live alongside it here (with the [earlier shelf layout](https://github.com/dbccpage/omega_codex/tree/5b8cfc1c7e4c5e83e67ce776ede8eba0450ebcd4/experiments/authorization_incompleteness) preserved in Git). The [Lean core](../../../../../../fm/lean/Authorization/AuthIncompleteness/Core.lean) and [relocated authorization modules](../../../../../../fm/lean/U1/19L57G1/AuthIncompleteness.lean) remain the maintained Lean entries for this route. The [source catalog](../../../../../../experiments/0_u0_u1_genesis_results/source_catalog.yaml) lists the recovered files and the current reading entry.
