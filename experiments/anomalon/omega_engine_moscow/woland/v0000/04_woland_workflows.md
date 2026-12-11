# Woland workflows

AuthorityEffect: None.

The deposit's workflow list is [experiments/pfp/workflows/README.md](../../../../experiments/pfp/workflows/README.md). WF50 is the maintenance workflow. The other numbered folders are the research workflows. The measured split is in the [index](../../index/INDEX.md). This run does not pilot WF4, WF39, or WF46 beyond the gate tests, and it does not run the WF55 or WF56 learning trials.

What the swarm can establish jointly is one of three evaluator results: a joint witness, a contradiction, or an unresolved question. Who may authorize is the authorizer, and only under a grant whose current validity is established, that the operator's merge bit records as merged, with scope, budget, expiry, and revocation all checked. The license is single-use and bound to one state change. Execution consumes it once, or, if the commit does not finish, consumes nothing and records nothing.

The existing provenance gate still checks declared identities. It does not by itself issue a license. The action layer is the same crate, [three_role_gate](../../../../code/rust/three_role_gate/lib.rs), not a second gate.

## Bridges, not derivations

These Omega nodes were read. None is the triangle theorem. The new note does not derive them, and it does not discharge them.

| Node | Where it lives | Relation |
| --- | --- | --- |
| [DER-155](../../../../atlas/documentation/atlas_claim_ledger.md#der-155) | [SignedGraphBalance.lean](../../../../../lean4/WitnessedDifference/SignedGraphBalance.lean). The ledger maps no dossier path. | Proposed bridge: `cycle_parity_iff` is XOR on one cycle. |
| [DER-367](../../../../atlas/documentation/atlas_claim_ledger.md#der-367) | [woland_final_candidate](../../../../dag/derivations/06_wdp/woland_final_candidate/README.md) | Proposed bridge: one report, two endings. |
| [DER-368](../../../../atlas/documentation/atlas_claim_ledger.md#der-368) | [woland_acceptance_successor](../../../../dag/derivations/06_wdp/woland_acceptance_successor/README.md) | Proposed bridge: a successor changes the command. |
| [DER-369](../../../../atlas/documentation/atlas_claim_ledger.md#der-369) | [woland_successor_recheck](../../../../dag/derivations/06_wdp/woland_successor_recheck/README.md) | Proposed bridge: a missing successor recheck stays open. |
| [DER-370](../../../../atlas/documentation/atlas_claim_ledger.md#der-370) | [woland_newest_recheck](../../../../dag/derivations/06_wdp/woland_newest_recheck/README.md) | Proposed bridge: which replay pair is current. |
| [DER-371](../../../../atlas/documentation/atlas_claim_ledger.md#der-371) | [woland_selected_recheck_verdict](../../../../dag/derivations/06_wdp/woland_selected_recheck_verdict/README.md) | Proposed bridge: verdict order after selection. |
| [DER-372](../../../../atlas/documentation/atlas_claim_ledger.md#der-372) | [woland_first_binding_mismatch](../../../../dag/derivations/06_wdp/woland_first_binding_mismatch/README.md) | Proposed bridge: first mismatched binding field. |
| [DER-14852](../../../../atlas/documentation/atlas_claim_ledger.md#der-14852) | [Stage 9 ledger contract](../../../../dag/derivations/witnessed_difference/der_14850_learning_swarm_stage9.md), [SwarmClaimLedgerContract.lean](../../../../../lean4/WitnessedDifference/SwarmClaimLedgerContract.lean) | Proposed bridge: a missing receipt refuses elevation. |

## ATLAS-008-GATE: one license, one change

Owner: `code/rust/three_role_gate/action.rs`.

- **Statement** On this gate, a proposer may submit a candidate and its lineage and may not change the checker, the grant, or the active version. An evaluator returns a joint witness only when the recorded marks meet the requirements, a contradiction when the requirements have no common assignment, or unresolved otherwise. An authorizer issues one license for one state change after the current grant checks, an admitted pairwise-distinct packet, and a verified test-only envelope whose subject digest is the live candidate bytes and whose predicate names that state change. Execution rechecks that issuing grant and that envelope, and either consumes the displayed license and writes the run together, or writes neither.
- **Holds On (Terms)** Test keys only. Live delegation is off. Current grant validity is an input, not something this process infers. The three role identities stay distinct. The envelope check is the existing test-only authorization verifier, bound to the live candidate and the state change. The grant key must be one of the verified key ids.
- **Discharges / Extends** Discharges nothing in the DAG. Proposed bridges to DER-367 through DER-372 and DER-14852 are listed above and are not derivations.
- **Counterexamples / Excluded Scope** countermodel: A second execution of the same license is refused as a replay, and an interrupted commit leaves the license unconsumed with no run record. obstructs: A local pass or a joint witness is itself permission to run, and a license may be used twice.
- **Lean / Rust / Receipt Pointers** No Lean module. Rust: [action.rs](../../../../code/rust/three_role_gate/action.rs) and [action_gate.rs](../../../../code/rust/three_role_gate/tests/action_gate.rs). Not a node of `dag/derivation_dag.json`.
