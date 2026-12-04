---
id: "DER-136"
code: "L57-STAKE-DEMAND-INERTIA-WF-CONTEXTS"
title: "Stake Demand Locality and Inertia of Supply, Impose and Form Admission over Well-Formed Contexts, with Inert-Run First-Demand Index"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
lean_module: "WitnessedDifference.StakeDemandInertia"
lean_file: "fm/lean/WitnessedDifference/StakeDemandInertia.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_stake_demand_inertia_verification.json"
parents:
  - "DER-106"
  - "DER-72"
  - "OWE-01"
  - "OWE-04"
children:
  - "OWE-21"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_stake_demand_inertia_mutations.rs"
ledger_rows:
  - "N12"
  - "N27"
  - "N28"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-136: Stake Demand Locality and Inertia of Supply, Impose and Form Admission over Well-Formed Contexts, with Inert-Run First-Demand Index

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction.

Setting: `RungRegime` with `RungIso`'s `wf`, `separable`, `collapsed` and `Demand`, and
`WdpBatch10`'s declared two-sided `Stake` (a labelling of pairs of data as same or apart).
`Demand S r i j` is the proposition that the stake `S` makes a demand at the pair `(i, j)` of the
regime `r`.

In plain English: which events can create or destroy a demand?

1. Locality. A demand at a pair depends on the stake only through that pair's label, and on the
   regime only through its datum count, forms, instances and rules.
2. Inertia. On a well-formed regime, an accepted `supply`, `impose` or `admitForm` event changes
   no demand of any stake. Datum, rule and instance admission are each not inert (one decided
   witness each).
3. Inert runs. An accepted history of inert events from a well-formed base reaches only regimes
   with exactly the base's demands. So under such a run no successor index is a first-demand
   index: the only possible first-demand index is 0, where the base already has the demand.
4. Closed forms. With no instances, a held pair `i < j < data` is a demand iff the stake labels it
   apart. With no forms, every apart-labelled held pair is a demand.

## §2. Derivation

Closed forms. `collapsed_of_no_insts`; `demand_iff_apart_of_no_insts :
Demand S r i j <-> S i j = .apart` (for `r.insts = []`, `i < j < r.data`; rules allowed);
`apart_demand_of_no_forms`; `demandAtPairBool_iff_demand_of_no_insts` ties the proposition to
`WdpBatch10`'s Boolean test. Instance `no_insts_instance`; negative fixture
`needs_no_insts_fixture` (a regime with a form and an instance where an apart-labelled held pair
is no demand).

Locality. `demand_depends_only_on_label`, `label_locality_instance`. With
`SameCore r s := r.data = s.data and r.forms = s.forms and r.insts = s.insts and r.rules = s.rules`:
`separable_of_sameCore`, `demand_of_sameCore`.

Inertia of one event. `supply` and `impose` do not touch the core, so `demand_of_sameCore`
applies. For `admitForm`: on a well-formed regime no instance sits on a form index at or beyond
the current form count (`not_derivable_of_new_form`), so appending a form changes no
separability (`separable_addForm`). Together: `demand_inert_step :
wf r -> InertEvent e -> stepRung r e = some r' -> (Demand S r' i j <-> Demand S r i j)`.
Negative fixture `admitForm_needs_wf`: a stray instance on an unadmitted form makes `admitForm`
destroy a demand. Non-inertia: `admitDatum_not_inert` (creates a demand),
`admitRuleAll_not_inert` (creates one), `admitInst_not_inert` (destroys one).

Inert runs. `demands_replay_inert` (induction over the history, well-formedness kept by
`RungIso.wf_step`). `demandAt_inert_run`: `DemandAt S base h k` iff the state at `k` exists and
the base has a demand. `take_succ_split`, `stateAt_pred_some` are index helpers.
`no_first_demand_under_inert_run : not (IsFirstDemandIndex (DemandAt S base h) n (k + 1))`, via
`WdpBatch10.successor_first_demand_not_inert`. `first_demand_index_zero`: a first-demand index is
0 and the base has a demand. `no_demand_is_first_under_an_inert_run` is the source's form: a base
with no demand reaches, by an inert run, a regime with no demand.

Fixtures: `inert_run_instance` (a three-event inert run from `baseR2L`, first-demand index 0).
Negative: `run_needs_wf_fixture` (without `wf` a single `admitForm` gives first-demand index 1);
`datum_run_first_demand_two` (two `admitDatum` events give first-demand index 2, so inertness is
needed).

## §3. Lean Correspondence

Module `WitnessedDifference.StakeDemandInertia` in `fm/lean/WitnessedDifference/StakeDemandInertia.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_stake_demand_inertia_verification.json`: 27 theorems, axiom tally Quot.sound, propext: 17; none: 1; propext: 9. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 27 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`collapsed_of_no_insts`, `demand_iff_apart_of_no_insts`, `apart_demand_of_no_forms`, `demandAtPairBool_iff_demand_of_no_insts`, `no_insts_instance`, `needs_no_insts_fixture`, `demand_depends_only_on_label`, `label_locality_instance`, `separable_of_sameCore`, `demand_of_sameCore`, `not_derivable_of_new_form`, `separable_addForm`, `demand_inert_step`, `admitForm_needs_wf`, `admitDatum_not_inert`, `admitRuleAll_not_inert`, `admitInst_not_inert`, `demands_replay_inert`, `demandAt_inert_run`, `take_succ_split`, `stateAt_pred_some`, `no_first_demand_under_inert_run`, `first_demand_index_zero`, `no_demand_is_first_under_an_inert_run`, `run_needs_wf_fixture`, `inert_run_instance`, `datum_run_first_demand_two`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_stake_demand_inertia_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`.

Edges:

- from `DER-106` (derives): Imports RungIso: wf, wfCtx, separable, collapsed, Demand, stateAt, DemandAt, step_cases, wf_step, replay_append.
- from `DER-72` (derives): Uses WdpBatch10 Stake, IsFirstDemandIndex, successor_first_demand_not_inert, demandAtPairBool, unarySeparatedBool_false_of_no_insts through RungIso.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-04` (requires_admission): Contexts RungCtx are an indexed family over a regime; wfCtx selects the ones a regime reads. stepRung and replayRung index regimes by event histories (inert replay sections).
- to `OWE-21` (motivates_bridge): The demand-inertia module states demands over well-formed contexts as propositions and carries no decision function for them.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of 19L57G1@217130a
`research/second_nofirst/lean/SecondNoFirst/NoFirst.lean`, `Inert.lean`, `Run.lean`.

Differences recorded in the node: Omega's carrier and `RungIso.Demand` replace the sealed kernel;
the inert-run statement is for accepted histories only; `collapsed_of_not_separable` and
`demand_needs_label` are cited from `RungIso`, not restated; inertness of the three kinds is
stated per accepted event, not as a claim that no other event is inert for any stake.

## §6. Limits and What Is Not Claimed

- Admissions without a catalog key, named in the node: carrier `RungRegime` with `Nat`-indexed
  data and list components; the stake is declared and supplied, not an event; `InertEvent` is the
  chosen predicate for the three inert kinds; the well-formed base hypothesis.
- No minimum is stated.
- "No first demand under an inert run" is conditional on the run being inert and accepted. It does
  not say where a first demand comes from, and it is not a statement that nothing happens first.
- OPEN (node): whether datum or rule admission is inert at some regime and stake is not stated;
  the three non-inertia theorems are single witnesses.
- Demands are propositions; no decision function for them is carried (OWE-21).

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
