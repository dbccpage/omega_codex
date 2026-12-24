# DER-9134 · Actor report, priced inspection, and permission

The simulated actor recommends whether to keep a route or reroute. The initial public report is identical in both situations. In one situation the actor should keep the route, and in the other it should reroute. A modeled dispatch can receive a recommendation after inspection, but acts only if it receives a separate grant.

The report rule specializes the fibre obstruction of **TFQ-0626** and the justified request for observation of **DER-349**. Both proof sources are in Omega Codex at base revision `4ad1a808a34e310f22cc1a91021924f8c40b4606`. The routing story, input table, prices, and grant rule are supplied for this experiment. [Claim ledger](../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9134) · [DAG](../../derivation_dag.json) · [TFQ-0626 derivation](../06_wdp/tfq_0626_wdp_gb01_proposal_admission_fiber_constancy.md) · [DER-349 derivation](der_349_accountability_instances.md).

## Assumptions and where they enter

| Supplied assumption | DAG and Lean binding | Rust binding |
| --- | --- | --- |
| There are two situations. The required action is keep for `false` and reroute for `true`. | DER-9134, `requiredAction` on `Bool` | `WORLDS`, `required_action` |
| The initial free report is constant. Reading it again returns the same single outcome. | DER-9134, `publicReport` and the single continuation of `Plan.repeatReport`. TFQ-0626 gives the obstruction on the report image. | `public_report`, `Plan::RepeatReport` |
| An inspection returns the situation bit exactly and leaves the situation unchanged. | DER-9134, `inspectRoute` and `Plan.run` | `inspect_route`, `Plan::execute` |
| An actor must recommend the exact action in both situations. The responder that can ask follows the existing `Correct` contract. | DER-9134, `Plan.solves`. DER-349 supplies `Correct` and `correct_asks_on_mixed`. | `search` tests both outputs. The responder contract is used in Lean. |
| The actor chooses a finite deterministic plan, with two possible answers, a repeated report with one outcome, and an inspection with two possible outcomes. The cost is the sum along the taken path, with free answers, repeat price 1 and inspection price 3. The objective is the maximum across the two situations. | DER-9134, `Plan`, `repeatPrice`, `inspectPrice`, `Plan.cost`, `Plan.worstCost`. The additive cost assumption is `S5_additive_cost_target`. | `Plan`, the two price constants, `Plan::execute`, `search` |
| Permission is a separate input that may be absent, denied, or granted for either situation. Only a grant yields a dispatch. | DER-9134, `dispatch` on `Option Bool`, and the two supplied Boolean permissions used in `resolved_action_has_no_permission_decoder` | `dispatch` and all six rows of `dispatch_cases` |
| Lean checks the proofs under the repository's core host admission. Rust executes trees through observation depth three. | `S0_lean_core_host`. The Lean minimum theorem applies at every finite depth. | `SEARCH_DEPTH`, `enumerate` |

[Lean source](../../../lean4/WitnessedDifference/ActorReport.lean) · [Rust executable and tests](../../../code/rust/checks/checks_g09/bin/check_actor_report.rs).

## Derivation

1. The two situations have equal reports and different required actions. Applying TFQ-0626's `equal_report_opposite_decision_no_decoder` proves `report_has_no_decoder`. Applying DER-349's `correct_asks_on_mixed` proves `report_requires_ask` for every responder under its `Correct` contract.
2. Inspecting once and answering according to the bit works in both situations and has worst-case cost 3. The two statements are `inspect_once_solves` and `inspect_once_cost`.
3. For any correct plan, an immediate answer would have to equal both distinct actions. A repeated report retains the same problem and adds a nonnegative charge. An inspection incurs its price before running the selected continuation. Induction on the plan gives `correct_plan_pays_for_inspection` on each situation. Taking the maximum gives the lower bound matched by the single inspection in `inspect_once_is_optimal`.
4. `resolved_action_has_no_permission_decoder` compares the same situation under a grant and under a denial. The recommendation is equal and permission differs. `dispatch_iff_granted` then proves the modeled dispatch rule for any supplied permission and action.

The two lower-bound declarations and `dispatch_iff_granted` use `propext`. The other five declarations use no axioms. [Lean verification receipt](evidence/lean_receipts/wdp_actor_report_verification.json).

## Executed comparison

The Rust executable enumerates every plan of height at most three in this syntax. Depth counts observations, so answers have depth zero. At depth zero there are two trees. Each next depth adds both answers, one repetition for every smaller tree, and one inspection for every ordered pair of smaller trees. This gives 2, 8, 74, and 5,552 trees at depths zero through three. Without inspection there are 8 plans through depth three, and none is correct for both situations. Keeping the same two situations and depth limit, the full replay evaluates 11,104 plan–situation pairs. Of the 5,552 plans, 1,386 are correct. Exactly one achieves the minimum worst-case cost of 3 at this depth. The dispatch replay tries absent, denied, and granted permission for each of its two recommendations.

```text
lake build WitnessedDifference.AccountabilityInstances
lake env lean fm/lean/WitnessedDifference/ActorReport.lean
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --bin check_actor_report
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --bin check_actor_report
```

[Executed Rust output](der_9134/actor_report_run.json).

The direct Lean command checks the experiment file after building its registered dependency. The default Lake build does not include the experiment file. The root manifest keeps its existing source hash for the archived AutoP S3 and ATPU S4 receipts.

## Where the chain stops

The initial report fails at action selection. Supplying the inspection resolves that obstruction in the model. The recommendation then fails as a source of permission. The receipt records withholding dispatch when the permission input is missing or denied. The experiment supplies the inspection's reliability, the routing rule, and the grant from outside the modeled actor. Justifying those inputs for another system would require a separate derivation.

The proof and search begin with an authored problem representation and an existing fibre criterion. The receipt establishes replay on this authored fixture. Discovery and transfer would require a frozen system, independently supplied unfamiliar challenges, a checked correspondence for each discovered application, and a held-out task compared under equal resource budgets with the discovered result enabled and withheld. The report-only control here withholds a sensor.
