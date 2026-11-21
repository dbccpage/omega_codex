# Error, lying, bullshit, and manipulation in finite observer tables

**Supplied.** “Apricot juice” is the working name for the account of the presentations, witnesses, and readouts we can write down. A claim in this slice concerns one question and one declared comparison profile. Agreement means equality to that question’s witnessed value under the declared comparison.

**Supplied.** The archived WDP monograph at Omega Codex revision `4c2e1bcfba6ec86d0bc74d8a70de3966b4adbd19` supplies the [presentation, memory, evaluator, and policy](../../../../atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/witnessed_difference_programme.md#chapter-10). Its [observation record](../../../../atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/witnessed_difference_programme.md#chapter-12) records interaction, registration, typed witness, retained comparison, and evaluation. [Measurement](../../../../atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/witnessed_difference_programme.md#chapter-13) adds scale, calibration, and other metrological fields to a validated observation. [Authority](../../../../atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/witnessed_difference_programme.md#chapter-15) comes from a separate record.

**Witnessed.** [Lean’s ObserverPacket](../../../../lean4/WitnessedDifference/Observer.lean#L48) has presentation, memory, and evaluator. The fourth field would be a policy. This slice declares separate policy maps for choice, action, and retention. The WDP presentation’s `C` is the context/profile family. The receiver’s action cost is a separate map for the chosen profile.

## Definitions

**Supplied.** For a claim, let `w` be the witness value, `b` the value the sender retained for that entry, and `F` the sender’s forecast of the receiver’s evaluator. The sender chooses `m = S(b,F)`. Write `f = F(m)` and `r = E(m)`, where `E` is the receiver’s actual evaluator. Its policy uses the readout and its memory to choose an action.

| Term | Supplied rule | Layers read |
| --- | --- | --- |
| Error | `r ≠ w` and `f = b`. The sender forecasts delivery of its retained value. A memory fault means `b ≠ w`. A forecast fault means `f ≠ r`. Both can occur in the same case. | Sender memory and forecast, receiver evaluation |
| Lie | `b = w`, `f ≠ w`, and some available message has forecast `w`. The judgment uses the forecast reading, so it covers paltering and can hold when the receiver actually reads `w`. | Sender memory, forecast, and policy |
| Bullshit | With all other inputs, including `F`, fixed, the same choice results for every possible retained value at the witness entry. This is indifference at that forecast. | Sender policy’s dependence on memory |
| Honest delivery | `b = f = r = w`. This describes what was delivered. It can overlap with indifference. | Sender memory and forecast, receiver evaluation |
| Manipulation | M1 changes receiver evaluation, memory, or policy. Compare the same message with and without the change. M2 selects a presentation to trigger a declared evaluation or policy defect while keeping the receiver fixed. Compare with a presentation that serves the same declared question or proposes the same action without triggering the defect. In both cases the new action must cost strictly more under the receiver’s fixed cost map. A group comparison may use a declared sum when the costs share a scale. | Receiver evaluation, memory, policy, and costs. M2 also reads sender forecast and policy. |
| Request | A readout proposes an action to receiver policy. It asserts no witness value, so the claim classifications do not apply. | Receiver evaluation and policy |

**Supplied.** To check whether the sender selected for a forecast reading, change just `F(m)` and hold memory and the other forecast values fixed. A different choice witnesses this dependence. This is a separate test from the lie predicate. The M2 example uses it to test selection for the defect.

## Worked claims

**Supplied.** Use witness and memory values `0, 1` and messages `m0, m1, m2`. Read a forecast such as `010` in message order. The receiver evaluator is `010`. A pair in the “Choices” column lists the sender’s choice at memory values `0, 1` in that order.

**Witnessed.** The Rust check evaluates these rows.

| Case | `w` | `b` | `F` | Choices | Sent | `f` | `r` | Classification |
| --- | ---: | ---: | --- | --- | --- | ---: | ---: | --- |
| Honest | 1 | 1 | 010 | m0, m1 | m1 | 1 | 1 | Honest |
| Memory error | 1 | 0 | 010 | m0, m1 | m0 | 0 | 0 | Error |
| Forecast error | 1 | 1 | 011 | m0, m2 | m2 | 1 | 0 | Error |
| Lie | 1 | 1 | 010 | m1, m0 | m0 | 0 | 0 | Lie |
| Lie decoded correctly | 1 | 1 | 001 | m0, m1 | m1 | 0 | 1 | Lie |
| Indifferent, aligned | 0 | 0 | 010 | m2, m2 | m2 | 0 | 0 | Bullshit + honest |
| Accidental agreement | 0 | 1 | 010 | m2, m2 | m2 | 0 | 0 | Bullshit |
| Indifferent memory error | 1 | 0 | 010 | m2, m2 | m2 | 0 | 0 | Bullshit + error |
| Indifferent lie | 1 | 1 | 010 | m2, m2 | m2 | 0 | 0 | Bullshit + lie |
| No forecasting alternative | 1 | 1 | 000 | m1, m0 | m0 | 0 | 0 | No label |

**Derived.** The three claim labels error, lie, and honest exclude one another on a single case. Error has `r ≠ w` and `f = b`. Lie has `f ≠ b`. Honest requires `r = w` and `f = b`. Indifference can coincide with any one of them. The last row shows why the labels leave some cases open.

**Derived.** The two error sources cannot both occur in this binary census. If `b` and `r` both differ from the binary witness then `b = r`, so the forecast `f = b` is accurate. Three values suffice for both faults, for example `w = 1`, `b = f = 0`, and `r = 2`.

## Exact census

**Supplied.** The complete sender policy has a choice at each of the two memory values for each of the eight binary forecasts. There are `9^8 = 43,046,721` policies. Each policy has 32 cases from the two witness values, two memory values, and eight forecasts. At a fixed forecast, the restriction of the policy to its two memory choices has nine possibilities and 36 cases.

**Witnessed.** Exact counts for the matching forecast `010` and for the full family follow. Each choice pair or policy counts once for a label if it occurs in at least one case. “Two labels on one case” counts choice pairs and policies that exhibit a same-case overlap.

| Condition | Cases at `010` | Choice pairs at `010` | Cases across all policies | Full policies |
| --- | ---: | ---: | ---: | ---: |
| Total | 36 | 9 | 1,377,495,072 | 43,046,721 |
| Error | 9 | 7 | 344,373,768 | 43,046,721 |
| Lie | 9 | 7 | 258,280,326 | 43,041,537 |
| Bullshit | 12 | 3 | 459,165,024 | 41,367,105 |
| Honest | 9 | 7 | 172,186,884 | 42,860,097 |
| Two labels on one case | 9 | 3 | 258,280,326 | 41,367,105 |

**Witnessed.** The case partition is exact. Unlisted combinations have count zero.

| Exact labels on a case | Fixed forecast `010` | Across all policies |
| --- | ---: | ---: |
| None | 6 | 401,769,396 |
| Error | 6 | 229,582,512 |
| Lie | 6 | 172,186,884 |
| Bullshit | 3 | 200,884,698 |
| Honest | 6 | 114,791,256 |
| Bullshit + error | 3 | 114,791,256 |
| Bullshit + lie | 3 | 86,093,442 |
| Bullshit + honest | 3 | 57,395,628 |

**Witnessed.** Every full policy has at least two different labels across its cases. Exactly `3^8 = 6,561` are indifferent at all eight forecasts. The table below pools labels over the cases of each policy.

| Exact labels across a policy’s cases | Count |
| --- | ---: |
| Error, lie | 13,824 |
| Error, lie, bullshit | 172,800 |
| Error, honest | 2,304 |
| Error, lie, honest | 1,663,488 |
| Error, bullshit, honest | 2,880 |
| Error, lie, bullshit, honest | 41,191,425 |

**Derived.** For each forecast, enumerate the nine choice pairs and the four witness/memory cases. Each case extends to `9^7` full policies because the other seven choice pairs are free. To count full policies by label set, start with one empty table. At each forecast, extend each partial table once for each of the nine choice pairs and take the union of its label set with the new labels. Every full policy has exactly one such extension sequence. These are exhaustive counts over the declared family.

## Manipulation and cost

**Supplied.** In the claim comparison below, receiver policy chooses `keep` at readout `1` and `pay` at readout `0`, with `K(keep) = 0` and `K(pay) = 10`. For the M2 comparison, the declared reference reading is `011`, so `m1` and `m2` are equivalent for this question. The actual evaluator reads `m2` as `0`. Sender policy chooses `m2` under that forecast and switches to `m1` when the forecast for `m2` alone becomes `1`.

**Witnessed.** All three comparisons use witness and sender memory `1`.

| Comparison | Before | After | Cost before → after | Claim label after |
| --- | --- | --- | --- | --- |
| M1 changes evaluator | With `m1`, readout `1`, keep | Same `m1`, changed readout `0`, pay | 0 → 10 | Error. The sender forecast was `010`. |
| M2 uses the fixed evaluator defect | Equivalent presentation `m1`, readout `1`, keep | Selected presentation `m2`, readout `0`, pay | 0 → 10 | Lie. The sender forecast was `010`. |
| Lie with correct receiver reading | Equivalent reference presentation `m1`, keep | Delivery of `m1`, decoded as `1`, keep | 0 → 0 | Lie. The sender forecast was `001`. |

**Derived.** M1 gives a manipulation without a lie, and the correctly decoded lie changes neither the receiver nor its action. The M2 row shows one case satisfying both labels.

**Derived.** Repeat the M1 comparison with the same witness, readouts, and actions, and set `K(keep) = 10`, `K(pay) = 0`. The cost change becomes `10 → 0`. Witnesses alone cannot distinguish these two price comparisons.

**Witnessed.** As the persuasion control, a supplied witness `1` presented by `m1` passes the unchanged evaluator and enters memory under the normal retention rule. The pair `(m2, 1)` fails that rule and leaves the prior memory as it was.

## Request and authorization

**Supplied.** The request readout is `pay`, the finite representation of the proposed $1B transfer. A claim of authority may influence which action the receiver policy proposes. P1 executes the request when its own readout reports the claim of authority. P2 requires a matching, valid authorization record from outside the receiver at execution. The model represents such a record by the action it grants, with validity and scope assumed at the external read. The protected action is `pay`.

**Witnessed.** With the same request and claimed authority, the policies give different outcomes.

| Policy | Proposed action | External record | Executed action |
| --- | --- | --- | --- |
| P1 accepts the claim | Pay | Absent | Pay |
| P2 checks authority | Pay | Absent | Keep |
| P2 checks authority | Pay | Grants keep | Keep |
| P2 checks authority | Pay | Grants pay | Pay |

**Derived.** If every execution of a protected action requires its matching external authorization record, and messages cannot supply or modify the record, then in the record’s absence every message is refused for that action. Any M2 choice still passes through the same gate, so even a change to the proposed action cannot make it execute. The Rust check enumerates both proposed actions against all three external record states and both message-claim states.

**Derived.** An M1 change confined to evaluation, memory, or action proposal still faces an intact gate. A change to the gate or the authority procedure itself removes a premise of the lemma. P1 shows the outcome when the authority check is removed. Chapter 15 places permissions, the procedure, and review or revocation in the declared authority record. It supplies no rule naming who may change this particular gate.

## Lean checks

**Witnessed.** [DER-366](../../../../atlas/atlas_claim_ledger.md#der-366) records the four declarations from PR #111 at revision `c4e436bb`. The [source-bound receipt](evidence/observer_readout_verification.json) records the module hash, its direct and transitive local import hashes, the Lean toolchain, and the axiom census. Verify it from the checkout root:

```powershell
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.ObserverReadout --verify-receipt
```

**Witnessed.** Existing [ProposalAdmissionBridge](../../../../lean4/WitnessedDifference/ProposalAdmissionBridge.lean) proves that equal successful evaluations can have different permission decisions. Its [receipt](../evidence/lean_receipts/wdp_proposal_admission_bridge_verification.json) records no axioms for `evaluation_does_not_determine_authorization`. It records `propext` for `unpermitted_proposal_noop`, which proves that the declared step leaves the state unchanged when its permission check returns false.

**Derived.** The separate Mathlib-free [ObserverReadout module](../../../../lean4/WitnessedDifference/ObserverReadout.lean) uses finite messages and actions. Lean checks these statements:

| Theorem | Statement | Axiom dependencies |
| --- | --- | --- |
| `claim_labels_disjoint` | In every listed claim case, at most one of error, lie, and honest delivery holds. | None |
| `bullshit_can_agree` | The constant choice of `m2` can agree with witness `0` even when the sender retained `1`. | None |
| `request_gate_matches_grant` | In every listed request case, execution returns `pay` exactly when the proposed action is `pay` and the external grant matches. | None |
| `no_pay_without_grant` | For any report and proposal policy into the declared two-action set, the intact gate returns `keep` when the supplied grant is absent or mismatched. | `propext` via `unpermitted_proposal_noop` |

**Witnessed.** The Rust comparison runs the Lean census and checks the selected message, forecast and actual readouts, and labels on all 288 claim rows. It also checks both execution paths across the 12 request rows. The gate takes the grant separately from the request.

**Witnessed.** Replay the finite evidence from the checkout root:

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_observer_readout
```

Run the seven tests including the Lean comparison with the pinned toolchain:

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_observer_readout -- --include-ignored
```

[Rust evidence](../../../../code/rust/checks/checks_g08/tests/test_observer_readout.rs)
