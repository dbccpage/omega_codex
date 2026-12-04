---
id: "DER-127"
code: "L57-SIMULATION-CYCLE-COLLAPSE-COUNTER-ENCODING"
title: "Simulation Into a Monotone Host: Cycle Core Collapse, Register Counter-Encoding and Observation Constancy"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
lean_module: "WitnessedDifference.SimulationCycleCollapse"
lean_file: "fm/lean/Math/WitnessedDifference/SimulationCycleCollapse.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_simulation_cycle_collapse_verification.json"
parents:
  - "DER-18"
  - "DER-59"
  - "OWE-01"
  - "OWE-04"
children:
  - "OWE-34"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_simulation_cycle_collapse_mutations.rs"
ledger_rows:
  - "N14"
  - "N15"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-127: Simulation Into a Monotone Host: Cycle Core Collapse, Register Counter-Encoding and Observation Constancy

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction. No physical reading.

Setting: total deterministic step functions `f : S -> E -> S`; `run f l s` replays an event list;
`Reach f s t` means some list takes `s` to `t`. A `MonotoneHost f K` supplies a measure
`mu : S -> Nat` that no step lowers and a core `core : S -> K` kept by every step that keeps `mu`.
A commuting translation `Sim g f` supplies an encoding `enc`, target event lists `tr s e`, and the
square `run f (tr s e) (enc s) = enc (g s e)`.

In plain English:

1. In a monotone host, all states on a cycle have the same core. If the measure is strict, a
   cycle is a single state and a nonempty run never returns.
2. A commuting translation carries runs, reachability and cycles. So a source cycle is sent to
   states with equal cores, and if the core of the encoding is injective the source has no cycle
   through two different states.
3. Refutation (counter-encoding). Every system with an injective numbering commutes into a
   register host with an injective encoding whose core is constant. So "a commuting square with an
   injective encoding" does not force the core of the encoding to reproduce the source.
4. Observation. If the target observation factors through the core, the translated observation is
   constant on source cycles; with a faithful observation map the source observation is constant
   on cycles. The Bool toggle observed by itself has no faithful observation map into any monotone
   host.

## §2. Derivation

Runs. `run_append`, `reach_trans`, `reach_step`.

Cycle core. `mu_run : H.mu s <= H.mu (run f l s)`. `core_run_of_mu_le`: if a run does not raise
`mu`, it keeps the core. `cycle_core`: from `Reach f s t` and `Reach f t s`,
`H.mu s <= H.mu t <= H.mu s`, so the run from `s` to `t` keeps `mu` and hence the core:
`H.core t = H.core s`. `swap_core` is the one-event reversible case.

Strict case. `strict_reach_antisymm` applies `cycle_core` with `core = id`. `plus_head`,
`plus_of_run` turn a nonempty run into a `PlusStep` chain, and `strict_no_return_run` is then
`InternalMetatheory.strict_measure_no_return` (DER-18): `run f (e :: l) s != s`.

Translations. `run_trHist : run f (m.trHist s l) (m.enc s) = m.enc (run g l s)`,
`trHist_append`, `lift_reach`, `comp_trHist`. `lift_cycle_core` and `lift_cycle_core_comp` apply
`cycle_core` to the lifted cycle. `acyclic_of_core_injective`: if
`H.core (m.enc a) = H.core (m.enc b) -> a = b` then `Reach g s t` and `Reach g t s` give `t = s`.

Instances on declared toy hosts (FIXTURE). A faithful counter into the occurrence-record host:
`counter_core_injective`, `counter_acyclic`. The Bool toggle: `toggle_cycle`,
`toggle_core_collapse`. The quarter turn on `Int x Int`: `rot_period_four`, `rot_cycle`,
`rot_period_exact`, `rot_core_collapse`, `rot_no_faithful_counter`, `rot_const_sim_exists`.

Counter-encoding. `counter_encoding`: for any `g` and injective `code : S -> Nat`, the translation
`regSim g code` into `regHost` has injective `enc` and constant core on encodings.
`toggle_counter_encoding`: for the toggle the two encodings differ, share a core, and lie on a
cycle.

Observation. `replay_obs`, `obs_on_cycle`, `obs_const_on_cycle`, `host_obs_const_on_cycle`.
`toggle_no_faithful_obs` derives `False` from a faithful observation map of the self-observed
toggle into a monotone host whose observation factors through the core.
`toggle_obs_sim_regHost` shows non-faithful ones exist; `idObsSim_faithful` is a non-emptiness
witness by construction, not a result.

Negative fixtures: `acyclic_needs_core_injective`, `cycle_core_needs_keep`,
`cycle_core_needs_mono`, `obs_const_needs_faithful`.

## §3. Lean Correspondence

Module `WitnessedDifference.SimulationCycleCollapse` in `fm/lean/Math/WitnessedDifference/SimulationCycleCollapse.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_simulation_cycle_collapse_verification.json`: 41 theorems, axiom tally Quot.sound, propext: 3; none: 32; propext: 6. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 41 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`run_append`, `reach_trans`, `reach_step`, `mu_run`, `core_run_of_mu_le`, `cycle_core`, `swap_core`, `strict_reach_antisymm`, `plus_head`, `plus_of_run`, `strict_no_return_run`, `run_trHist`, `trHist_append`, `lift_reach`, `comp_trHist`, `lift_cycle_core`, `lift_cycle_core_comp`, `acyclic_of_core_injective`, `counter_core_injective`, `counter_acyclic`, `toggle_cycle`, `toggle_core_collapse`, `counter_encoding`, `toggle_counter_encoding`, `acyclic_needs_core_injective`, `cycle_core_needs_keep`, `cycle_core_needs_mono`, `rot_period_four`, `rot_cycle`, `rot_period_exact`, `rot_core_collapse`, `rot_no_faithful_counter`, `rot_const_sim_exists`, `replay_obs`, `obs_on_cycle`, `obs_const_on_cycle`, `toggle_no_faithful_obs`, `toggle_obs_sim_regHost`, `obs_const_needs_faithful`, `idObsSim_faithful`, `host_obs_const_on_cycle`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_simulation_cycle_collapse_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `M3_step_history_dynamics`.

Edges:

- from `DER-18` (derives): Imports InternalMetatheory: strict_measure_no_return and PlusStep, used in strict_no_return_run.
- from `DER-59` (extends_to): sits beside the observer adapter results without importing them; adds commuting translations, cycle core collapse and observation constancy on cycles.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-04` (requires_admission): Runs are replays of event lists through a step function, as in the step-history setting of the parent nodes.
- to `OWE-34` (motivates_bridge): The commuting translation carries runs and cycles but takes its target event lists as supplied data.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of 19L57G1@217130a
`research/native_bridge/lean/ResearchNativeBridge/Path.lean`, `Sim.lean`, `Observe.lean`,
`research/domain_adapters/lean/ResearchDomainAdapters/Adapter.lean`, `Domains.lean` and
`research/native_bridge/CLAIMS.md`.

Differences recorded in the node: paths are the proposition `Reach`, not the dependent `Path`
type; host-specific passage statements are restated for a generic or Omega-local host (the legacy
passage is sealed); the register host replaces the budget field.

## §6. Limits and What Is Not Claimed

- Admissions without a catalog key, named in the node: total step functions (Option-valued steps
  are not adapted); supplied measure, core and keep-or-grow premises; supplied translation data;
  supplied observation and observation map with the factoring hypothesis; declared toy hosts;
  chosen carriers.
- The translation is data. Nothing selects the target event lists `tr`; that is OWE-34 (legacy
  item NB-15). NB-17 stays open. OWE-12 is mentioned by the module and not discharged.
- No minimum is claimed.
- Passage-specific cycle results of the source (NB-6) are not carried.
- "Monotone host" is a hypothesis on a supplied host. The module does not say any particular
  physical or computational system is one.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
