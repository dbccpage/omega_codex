# Claim Ledger — Discrete Deformation Calculus

**Atlas ID:** `ANA-080-DDC`
**Canonical manuscript:** [`paper.md`](paper.md) (v1.0.3, 2026-10-03)
**Paper key:** `finite_obstruction_calculus/021_discrete_deformation_calculus`
**Source ID:** `SRC-FOC-021` · **Legacy IDs:** `oe_010_dda_trace_calculus`, `OE-010`
**AuthorityEffect:** `None`

This ledger records every substantive claim in [`paper.md`](paper.md),
including its inlined Part II letter chapters (Chapters 1–8), and its fenced appendices
([`docs/appendices.md`](docs/appendices.md)). Version history lives only in
[`paper_change_log.md`](paper_change_log.md).

## Epistemic status vocabulary

- **Definition:** declared notation, construct, or model rule.
- **Scope:** boundary on interpretation or explicit local policy.
- **Finite theorem:** checked in Lean 4 without Mathlib (strictly within
  `{propext, Quot.sound}` per [`lean4/axiom_report.txt`](lean4/axiom_report.txt),
  61 theorems, Lean v4.34.0) or supported by a written finite-dimensional proof
  over $\mathbb{Q}$ with Python test checks.
- **Conditional theorem:** supported strictly under the explicitly listed
  hypotheses.
- **Computed fixture:** exact output checked for explicitly supplied finite data.
- **Model consequence:** follows inside a declared engineering/security model
  (e.g., assuming SHA-256 collision resistance and an independently retained head).
- **Positioning:** comparison with prior work or programme intent; not an
  expressivity separation or empirical result.
- **Open problem:** unresolved question or proposal; no formal proof or
  deployed-runtime evidence is claimed.

Lean declarations check only their typed abstract statements (natural-number
diagnostics, integer residual lists, and Boolean witness assumptions). Python
tests check executable counterparts on finite examples; they do not establish
deployed Rust parity, licence authentication, or authorization.

---

## Table 1 — Spine Part I: Calculus, diagnostics, laws, and demos

| Claim ID | Status | Section | Statement summary | Lean 4 / proof / Python binding | Scope and limits |
|---|---|---|---|---|---|
| `OE010-09` | Definition | §1 Def 1.1 | A DDC regime consists of a finite carrier, coboundary maps $d_0, d_1$ with $d_1 d_0 = 0$, a detector for $\Phi_1, \Gamma_2$, and a terminal policy; steps emit one letter from $\{E,R,C,I,\Lambda,D,M,T\}$; tapes are lawful when step and control laws hold. | Lean: `Ddc.run`, `Ddc.stepLaw`; Python: `code/ddc/automaton.py` | Abstract regime definition; no ontology claim. |
| `OE010-02` | Scope | §1 | CODA primitives (`Carrier`, `ZeroRel`, `Observer`, `Witness`, `Residual`, `Quotient`, `CompletionLaw`, `AuthorityEffect`) are used only as defined in §1 and §3. | Scope fence in `paper.md` §1, §3 | Adapter-conditional; no implicit cochain structure on raw artifacts. |
| `Def 3.1` | Definition | §3 Def 3.1 | FOC diagnostics $\Phi_1(x) = \min_\varphi \sum_e w_e \lvert x_e - (d_0\varphi)_e\rvert$ and $\Gamma_2(x) = \lVert d_1 x\rVert_1$ partition states into `ActiveClosureFailure` ($\Gamma_2 > 0$), `ExactRepair` ($\Gamma_2 = 0, \Phi_1 = 0$), and `ClosedResidual` ($\Gamma_2 = 0, \Phi_1 > 0$), with $\Gamma_2 > 0$ dominant. | Lean: `Ddc.cls_exact_iff`, `Ddc.cls_closed_iff`, `Ddc.cls_active_iff`; Python: `test_cochain.py::test_exactness_gamma2_and_classes_on_a_filled_triangle` | Finite weighted complex with positive weights $w$; abstract `State` accepts inconsistent supplied pairs, with $\Gamma_2 > 0$ taking priority. |
| `DDC-TAPE-11` | Finite theorem | §3 Prop 3.2 | On a finite graph, $\Phi_1$ is attained at a spanning-forest potential over $\mathbb{Q}$; a fixed forest representative norm need not equal $\Phi_1$ ($K_4$ counterexample: norm $3$ vs $\Phi_1 = 2$). | Written proof (`paper.md` §3); Python: `cochain.phi1`, `cochain.phi1_certificate`, `test_cochain.py::test_phi1_is_gauge_invariant_and_matches_brute_force_on_small_grids`, `test_cochain.py::test_phi1_certificates_close_the_duality_gap_exactly`, `test_publication_regressions.py::test_forest_register_norm_is_not_the_quotient_minimum` | Not mechanized in Lean (`R-DDC-07`); refuses as `BUDGET_UNKNOWN` above subset budget. |
| `OE010-01` | Finite theorem | §3 Thm 3.3 | Over $\mathbb{Q}$ with the standard inner product, $C^1 = \operatorname{im} d_0 \oplus \operatorname{im} d_1^\top \oplus \mathcal{H}^1$ with $\mathcal{H}^1 = \ker d_1 \cap \ker d_0^\top$. | Written proof (`paper.md` §3); Python: `cochain.hodge_split`, `test_cochain.py::test_hodge_split_is_orthogonal_and_matches_the_classes` | Holds over $\mathbb{Q}$ (not general $\mathbb{Z}$); not mechanized in Lean (`R-DDC-07`). |
| `DDC-TAPE-10` | Finite theorem | §3 Thm 3.3 | Under the rational Hodge split $x = x_E + x_C + x_H$, $\Gamma_2(x) > 0 \iff x_C \neq 0$ and $\Phi_1(x) = 0 \iff x_C = x_H = 0$. | Written proof (`paper.md` §3); Python: `test_cochain.py::test_hodge_split_is_orthogonal_and_matches_the_classes` | Holds over $\mathbb{Q}$; not mechanized in Lean (`R-DDC-07`). |
| `§6 Policy` | Scope | §6 | Diagnostic class, routing terminal, extension status, and authority status are separate axes; this package sets `F_term: REFUSED` as its explicit unlicensed-terminal policy. | Policy definition in `paper.md` §6 | Local package policy, not an application of an external theorem. |
| `DDC-TAPE-03` | Finite theorem | §7 Thm 7.1 | Every step admitted by the paper laws satisfies the deposited historical comparison laws (`engineLaw` / `engine_violations`, pinned to commit `e4a1214bb3e47570b0f74ecc9117c98f27a26b5e`) on the abstract state. | Lean: `Ddc.paper_refines_engine`; Python: `test_automaton.py::test_paper_laws_refine_the_engine_laws_on_every_step`, `test_automaton.py::test_engine_checks_less_than_the_paper` | Compares local abstract models only; does not execute Rust or assert current runtime parity. |
| `§8 Demos 1–5` | Computed fixture | §8 | Five minimal demos and unlawful falsifiers: (1) boundary cancellation (`C·R·E·T`, `C·R·M`), (2) local green/global red (`C·R·M`), (3) stabilized survivor (`C·R·T`, `C·R·Λ·T`, `C·R·M·T`), (4) detector collapse (`C·M`, `C·Λ·T`), (5) descent with loss (`D·I·T`, `M·T`). | Python: `code/ddc/demos.py`, `test_fsm_and_demos.py::test_every_demo_reaches_its_stated_verdict`, `test_fsm_and_demos.py::test_lifts_do_not_dissolve_a_survivor` | Finite declared complexes; unlawful variants are retained as falsifiers. |

---

## Table 2 — Spine Part III: Tape automaton, tape theorems, driver, deformations, and open laws

| Claim ID | Status | Section | Statement summary | Lean 4 / proof / Python binding | Scope and limits |
|---|---|---|---|---|---|
| `Def 10.1` | Definition | §10 Def 10.1 | Finite-control tape automaton with control states `Open`, `Refused`, `Terminalized`; `T` moves to `Terminalized`, `M` to `Refused`, `C`/`Λ` after `Refused` to `Open`; replay stops at first unlawful step without recording it. | Lean: `Ddc.run`, `Ddc.stepLaw`, `Ddc.law_E`, `Ddc.law_R`, `Ddc.law_C`, `Ddc.law_I`, `Ddc.law_L`, `Ddc.law_D`, `Ddc.law_M`, `Ddc.law_T`; Python: `code/ddc/automaton.py`, `test_automaton.py::test_lawful_examples_of_every_letter`, `test_review_regressions.py::test_carrier_bound_replay_rejects_forged_diagnostics_and_quotients` | Lean uses $\mathbb{N}$ diagnostics and abstract witness flags; Python uses exact nonnegative rationals and optional `carriers=...` recomputation. |
| `OE010-03` | Finite theorem | §7 Law 1, §11 Thm 11.1 | Replay composes (`run_append`, `lawful_append`) with the empty tape as identity (`lawful_nil`); lawful tapes form morphisms of a category on control-state pairs. | Lean: `Ddc.run_append`, `Ddc.lawful_append`, `Ddc.lawful_nil`; Python: `test_automaton.py::test_lawful_append` | Abstract transition system; trace equivalence remains open (`DDC-OPEN-01`). |
| `OE010-10` | Finite theorem | §7 Law 2, §11 Thm 11.2 | Terminal absorption: no step is admitted after `T`, so `T` is the last letter of any lawful tape. | Lean: `Ddc.terminal_absorbing`, `Ddc.run_last_T`, `Ddc.lawful_T_is_last`; Python: `test_automaton.py::test_terminal_and_refusal_absorption` | Applies to the finite-control tape automaton. |
| `DDC-TAPE-01` | Finite theorem | §7 Law 3, §11 Thm 11.3 | Refusal absorption: after `M` only `C`, `Λ`, or `T` is admitted. | Lean: `Ddc.refusal_absorbing`; Python: `test_automaton.py::test_terminal_and_refusal_absorption` | Applies to the finite-control tape automaton. |
| `DDC-TAPE-02` | Finite theorem | §11 Thm 11.4 | Every step of a lawful tape satisfies its letter's step law at the state it was taken from. | Lean: `Ddc.well_typed_step`, `Ddc.law_E`–`Ddc.law_T`; Python: `test_automaton.py::test_each_law_fires_on_its_own_violation` | Witness flags remain unauthenticated abstract hypotheses. |
| `OE010-04` | Finite theorem | §11 Thm 11.5 | Every receipt emitted by replay carries `AuthorityEffect.none` and the receipt list grows monotonically. | Lean: `Ddc.authority_effect_none`, `Ddc.receipts_prefix`; Python: `test_automaton.py::test_run_tape_stops_at_the_first_unlawful_step_and_chains_receipts` | Constant field invariant inside this model; external authorization is out of scope. |
| `OE010-17` | Finite theorem | §11 Thm 11.6 | No free decrease: any lawful step that lowers $\Phi_1$ or $\Gamma_2$ has letter `D` or `Λ`. | Lean: `Ddc.no_free_decrease`; Python: `test_automaton.py::test_no_free_decrease` | Does not forbid `E` from lowering the raw defect norm when $\Phi_1 = \Gamma_2 = 0$. |
| `DDC-TAPE-04` | Finite theorem | §11 Thm 11.7 | From $\Gamma_2 > 0$ and non-terminal control, a lawful tape containing neither `D` nor `Λ` preserves $\Gamma_2 > 0$ and never terminalizes. | Lean: `Ddc.open_needs_priced_move`; Python: `test_automaton.py::test_open_obstruction_is_never_sealed_without_a_priced_move` | Exhaustive Python check covers a 32-state abstraction; Lean proof covers all abstract states. |
| `DDC-TAPE-05` | Finite theorem | §11 Thm 11.8 | The tape `C·R·E·D·I·T` is lawful iff each of its six steps satisfies its step law. | Lean: `Ddc.credit_lawful_iff`; Python: `test_fsm_and_demos.py::test_credit_needs_an_exact_start_and_a_booked_descent` | "CREDIT" is only a mnemonic. |
| `DDC-TAPE-06` | Finite theorem | §11 Thm 11.8 | Any lawful `C·R·E·D·I·T` starts from $\Phi_1 = \Gamma_2 = 0$. | Lean: `Ddc.credit_starts_exact`; Python: `test_automaton.py::test_credit_is_lawful_only_from_an_exact_start` | Necessary condition, not sufficient by itself. |
| `DDC-TAPE-07` | Finite theorem | §11 Thm 11.8 | `C·R·E·D·I·T` without a loss ledger at `D` is not lawful. | Lean: `Ddc.credit_needs_ledger`; Python: `test_fsm_and_demos.py::test_credit_needs_an_exact_start_and_a_booked_descent` | Necessary condition, not sufficient by itself. |
| `DDC-TAPE-08` | Finite theorem | §11 Thm 11.8 | `C·R·E·D·I·T` is realizable on finite data (exact defect on hollow triangle repaired and descended). | Lean: `Ddc.credit_realizable`; Python: `demos.credit`, `test_fsm_and_demos.py::test_credit_needs_an_exact_start_and_a_booked_descent` | Witness of satisfiability only. |
| `OE010-16` | Finite theorem | §11 Thm 11.9, §12 | Corrected §12 driver soundness: never proposes `T` on an open or blind state, proposes `E` only on `ExactRepair`, and proposes `Λ` only with a Law 4 trigger. | Lean: `Ddc.driver_never_seals_open`, `Ddc.driver_repairs_only_exact`, `Ddc.driver_lift_trigger`; Python: `code/ddc/fsm.py`, `test_fsm_and_demos.py::test_driver_never_seals_open_or_blind_states_and_repairs_only_exact_ones`, `test_fsm_and_demos.py::test_admissible_respects_control` | Replaces the legacy v0.1.0 §23.1 table that swapped `ActiveClosureFailure` and `ClosedResidual`. |
| `OE010-05` | Finite theorem | §14 Prop 14.1 | A window deformation $d_i \mapsto d_i + \mu_i$ preserves $d_1 d_0 = 0$ iff $d_1 \mu_0 + \mu_1 d_0 + \mu_1 \mu_0 = 0$ (Maurer–Cartan condition). | Written proof (`paper.md` §14); Python: `cochain.deformation_obstruction`, `test_cochain.py::test_maurer_cartan_obstruction_detects_unlawful_deformations` | Exact rational matrix check; not mechanized in Lean. |
| `DDC-OPEN-01` | Open problem | §13 | Trace equivalence: criteria for when two distinct tapes denote the same obstruction handling. | Open (`paper.md` §13) | No equivalence relation is defined here. |
| `DDC-OPEN-02` | Open problem | §13 | Normal forms: whether finite tapes reduce to canonical forms such as `C·R·E·I·T`, `C·R·M·T`, `C·R·Λ·I·T`, `D·I·T`. | Open (`paper.md` §13) | No normal-form claim is made. |
| `§13 Open` | Open problem | §13 | General detector adequacy (beyond constant detector), separation from rewriting logic, lift minimality, and universal obstruction completeness. | Open (`paper.md` §13, §16, §19) | Research questions only. |

---

## Table 3 — Spine Part IV: Positioning and scope fences

| Claim ID | Status | Section | Statement summary | Evidence / reference | Scope and limits |
|---|---|---|---|---|---|
| `DDC-POS-01` | Positioning | §16 | Prior-art comparison against rewriting logic/Maude, Constructor Theory, structural realism, hypergraph rewriting, and coalgebra. | Prose positioning (`paper.md` §16, `docs/references.md`) | No expressivity separation from rewriting logic is established. |
| `DDC-POS-02` | Positioning | §17 | Six-part programme novelty statement combining finite cochain diagnostics, role-typed letters, replayable receipts, formal/runtime counterparts, governance boundaries, and non-authority firewall. | Programme claim (`paper.md` §17) | Pending Module F prior-art review. |
| `§0 / §9 / §18 Fences` | Scope | §0, §9, §18, §20 | Nonclaims (no physical/cosmological/semantic/authority claims), runtime verification ceiling (no deployed Rust test or authenticated licence evaluator), and risk fences (`NoRule`, `DetectorInadequate`, `OracleNeeded`). | Scope fences (`paper.md` §0, §9, §18, §20) | Unconditional ceiling on interpretation. |

---

## Table 4 — Part II: The eight letter chapters (inlined in `paper.md`)

### Chapter 1 — Letter `E`: Exact repair ([`paper.md#chapter-1`](paper.md#chapter-1))

| Claim ID | Status | Section | Statement summary | Lean 4 / proof / Python binding | Scope and limits |
|---|---|---|---|---|---|
| `DDC-E-01` | Finite theorem | Ch. 1 §1.1 Prop 1.1 | An exact defect has potential $\varphi$ with $d_0\varphi = x$, unique up to one constant per connected component. | Written proof (Ch. 1 Prop 1.1); Python: `test_letter_modules.py::test_exact_potentials_are_unique_up_to_a_constant_per_component`, `test_letter_modules.py::test_exact_repair_fixes_a_gauge_per_component_and_discharges_to_zero` | Exact finite graph over $\mathbb{Q}$. |
| `DDC-E-02` | Finite theorem | Ch. 1 §1.4 Thm 1.2 | If $d_0\varphi = x$, then $x - d_0\varphi = 0$. | Lean: `Ddc.E_gauge_repair_discharges`; Python: `test_exact_repair.py::test_exact_repair_cycle_zero_curl`, `test_exact_repair.py::test_exact_repair_tree_path` | Local algebraic gauge adjustment. |
| `DDC-E-03` | Finite theorem | Ch. 1 §1.4 Thm 1.3 | Gauge moves $x \mapsto x - d_0\varphi$ preserve $d_1 x$ and exactness; no gauge repair crosses classes. | Lean: `Ddc.E_exact_is_closed`, `Ddc.E_gauge_preserves_closure`, `Ddc.E_gauge_preserves_exactness`; Python: `test_automaton.py::test_engine_checks_less_than_the_paper` | Abstract additive complex with $d_1 d_0 = 0$; historical comparison model admits class-crossing edit (`R-DDC-02`). |
| `DDC-E-04` | Finite theorem | Ch. 1 §1.4 Thm 1.4 | Any defect with nonzero cycle circulation is not in $\operatorname{im} d_0$ and is refused with `REFUSED_NON_ZERO_CURL`. | Lean: `Ddc.E_triangle_open_not_exact`; Python: `test_exact_repair.py::test_exact_repair_refusal_non_zero_curl`, `test_letter_modules.py::test_exact_repair_refuses_any_cycle_with_circulation` | Wire label kept for compatibility; means "not in $\operatorname{im} d_0$". |
| `DDC-E-05` | Finite theorem | Ch. 1 §1.4 Thm 1.5 | Exact repair is idempotent: repairing zero changes nothing. | Lean: `Ddc.E_repair_idempotent` | Defect-level idempotence. |

### Chapter 2 — Letter `R`: Residual projection ([`paper.md#chapter-2`](paper.md#chapter-2))

| Claim ID | Status | Section | Statement summary | Lean 4 / proof / Python binding | Scope and limits |
|---|---|---|---|---|---|
| `DDC-R-01` | Finite theorem | Ch. 2 §2.1 Prop 2.1 | Every defect over $\mathbb{Q}$ splits uniquely into exact, co-exact, and harmonic parts. | Spine Thm 3.3; Python: `cochain.hodge_split`, `test_cochain.py::test_hodge_split_is_orthogonal_and_matches_the_classes` | Three parts (not two) when faces are present; over $\mathbb{Q}$ only. |
| `DDC-R-02` | Finite theorem | Ch. 2 §2.4 Thm 2.3 | Canonical `R` is a gauge move keeping $\Gamma_2$, $\Phi_1$, and exactness; lawful `R` keeps the class. | Lean: `Ddc.R_gauge_move_is_lawful`, `Ddc.R_keeps_diagnostics`, `Ddc.R_keeps_class`; Python: `test_letter_modules.py::test_graph_projector_keeps_one_coordinate_per_independent_cycle` | Equal diagnostics alone do not identify quotient classes; carrier-bound replay checks exact difference. |
| `DDC-R-03` | Finite theorem | Ch. 2 §2.4 Prop 2.4 | Edgewise conservation: exact component plus residual component equals raw defect. | Python: `test_letter_modules.py::test_projection_conserves_the_defect` | Unweighted representative norm can exceed $\Phi_1$ (`test_publication_regressions.py::test_forest_register_norm_is_not_the_quotient_minimum`). |
| `DDC-R-04` | Finite theorem | Ch. 2 §2.4 Prop 2.5 | Projecting the canonical representative again returns it unchanged (idempotence). | Python: `test_letter_modules.py::test_graph_projector_keeps_one_coordinate_per_independent_cycle` | Fixed spanning forest. |
| `DDC-R-05` | Finite theorem | Ch. 2 §2.4 Prop 2.6 | Terminalizing an unchanged non-exact state never yields `CheckPassed`. | Spine Thm 11.7; Python: `test_automaton.py::test_run_tape_stops_at_the_first_unlawful_step_and_chains_receipts` | Closed residual seals only on residual terminal; open defect cannot seal. |
| `DDC-R-06` | Finite theorem | Ch. 2 §2.1 Prop 2.2 | For a graph with $c$ components, the register has $b_1 = |E| - |V| + c$ fundamental-cycle coordinates; all vanish iff exact. | Python: `test_letter_modules.py::test_graph_projector_keeps_one_coordinate_per_independent_cycle`, `test_cochain.py::test_a_hollow_cycle_carries_a_closed_residual` | Graph cycle rank, not necessarily $H^1$ rank after faces are attached. |
| `Aux (Ch. 2 §2.3)` | Computed fixture | Ch. 2 §2.3 | Secondary metric $\Xi$ tie-breaker requires exact nonnegative primary equality ($\Phi_{1,A} = \Phi_{1,B}, \Gamma_{2,A} = \Gamma_{2,B}$). | Python: `test_residual_projection.py::test_xi_tie_break_success_and_equality`, `test_residual_projection.py::test_xi_tie_break_precondition_rejection`, `test_publication_regressions.py::test_xi_primary_diagnostics_have_the_state_exact_nonnegative_domain` | Checks supplied diagnostics only; does not authenticate or remeasure candidates. |

### Chapter 3 — Letter `C`: Context exposure ([`paper.md#chapter-3`](paper.md#chapter-3))

| Claim ID | Status | Section | Statement summary | Lean 4 / proof / Python binding | Scope and limits |
|---|---|---|---|---|---|
| `DDC-C-01` | Finite theorem | Ch. 3 §3.4 Prop 3.1 | Internal, boundary, and remaining edges partition $E$. | Python: `test_context_exposure.py::test_context_window_disjoint_partition` | Finite graph window $V_W \subseteq V$. |
| `DDC-C-02` | Finite theorem | Ch. 3 §3.4 Prop 3.2 | Internal-edge edits leave the boundary interface cochain unchanged. | Python: `test_letter_modules.py::test_exposure_is_read_only_and_internal_edits_keep_the_boundary` | Strict boundary separation. |
| `DDC-C-03` | Finite theorem | Ch. 3 §3.4 Prop 3.3 | Two exposures agreeing on shared edges glue uniquely on their union; disagreement is refused. | Python: `test_letter_modules.py::test_context_exposure_glues_agreeing_windows_uniquely` | Finite edge sets. |
| `DDC-C-04` | Finite theorem | Ch. 3 §3.4 Prop 3.4 | Exposure is read-only and never alters the ambient cochain. | Python: `test_letter_modules.py::test_exposure_is_read_only_and_internal_edits_keep_the_boundary` | Read-only restriction only. |
| `DDC-C-05` | Finite theorem | Ch. 3 §3.4 Thm 3.5 | $\partial_E(W_1 \cap W_2) \subseteq \partial_E W_1 \cup \partial_E W_2$. | Lean: `Ddc.C_boundary_of_intersection`; Python: `test_letter_modules.py::test_boundary_of_an_intersection_lies_in_the_union_of_boundaries` | Finite subset/edge model. |
| `DDC-C-06` | Finite theorem | Ch. 3 §3.4 Thm 3.6 | A lawful `C` step changes the carrier and never lowers $\Phi_1$ or $\Gamma_2$ (Law 8). | Lean: `Ddc.C_is_not_repair`, `Ddc.C_changes_carrier`; Python: `test_automaton.py::test_each_law_fires_on_its_own_violation` | Monotonicity clause is paper-only relative to historical comparison (`R-DDC-04`). |

### Chapter 4 — Letter `I`: Integration ([`paper.md#chapter-4`](paper.md#chapter-4))

| Claim ID | Status | Section | Statement summary | Lean 4 / proof / Python binding | Scope and limits |
|---|---|---|---|---|---|
| `DDC-I-01` | Finite theorem | Ch. 4 §4.4 Thm 4.1 | Tape and replay receipts grow monotonically (prefix property), and every letter including `I` enters the chain. | Lean: `Ddc.I_commit_prefix`, `Ddc.I_receipts_prefix`, `Ddc.receipts_prefix`; Python: `test_integration_tape.py::test_tape_append_and_verify`, `test_letter_modules.py::test_every_letter_including_I_enters_the_chain` | Append-only commitment. |
| `DDC-I-02` | Model consequence | Ch. 4 §4.4 Prop 4.2 | Broken links are located by `first_broken_index`; `verify_integrity(checkpoint)` detects rehashed replacements and truncation against an independently retained head and length. | Python: `test_review_regressions.py::test_tape_checkpoint_detects_rehashed_replacement_and_truncation`, `test_letter_modules.py::test_tampering_is_located`, `test_letter_modules.py::test_a_self_consistent_forged_entry_breaks_the_link` | Assumes SHA-256 collision resistance and trusted external checkpoint. |
| `DDC-I-03` | Finite theorem | Ch. 4 §4.4 Prop 4.3 | Replaying identical steps from the same state reproduces every state and head hash deterministically. | Python: `test_automaton.py::test_replay_is_deterministic`, `test_fsm_and_demos.py::test_every_demo_reaches_its_stated_verdict` | Canonical JSON; floats refused. |
| `DDC-I-04` | Finite theorem | Ch. 4 §4.4 Prop 4.4 | Unlawful steps are not committed; `I` requires a receipt flag (Law 5). | Lean: `Ddc.I_needs_receipt`; Python: `test_automaton.py::test_run_tape_stops_at_the_first_unlawful_step_and_chains_receipts` | Receipt flag presence does not authenticate the receipt. |

### Chapter 5 — Letter `Λ`: Structural lift ([`paper.md#chapter-5`](paper.md#chapter-5))

| Claim ID | Status | Section | Statement summary | Lean 4 / proof / Python binding | Scope and limits |
|---|---|---|---|---|---|
| `DDC-L-01` | Finite theorem | Ch. 5 §5.4 Thm 5.1 | Zero-padding inclusion $\iota : \mathbb{Q}^n \hookrightarrow \mathbb{Q}^{n+k}$ preserves $\ell^1$ norm and inner products on old vectors. | Lean: `Ddc.L_pad_preserves_l1`, `Ddc.l1_append`, `Ddc.l1_replicate_zero`; Python: `test_letter_modules.py::test_lift_trigger_law_and_norm_preservation` | Finite vector padding. |
| `DDC-L-02` | Finite theorem | Ch. 5 §5.4 Prop 5.2 | Lawful `Λ` requires both a licence and a Law 4 trigger (`ClosedResidual` or inadequate detector). | Lean: `Ddc.L_needs_licence_and_trigger`; Python: `test_letter_modules.py::test_lift_trigger_law_and_norm_preservation` | A trigger does not supply a licence; licence flag is unauthenticated. |
| `DDC-L-03` | Finite theorem | Ch. 5 §5.4 Prop 5.3 | Newly introduced coordinates are orthogonal to $\operatorname{im}\iota$ (disjoint support). | Python: `test_letter_modules.py::test_new_lift_coordinates_are_orthogonal_to_the_old_image` | Standard finite inner product. |
| `DDC-L-04` | Finite theorem | Ch. 5 §5.4 Prop 5.4 | Unlicensed or untriggered lift fails closed, returning the original vector. | Python: `test_structural_lift.py::test_unlicensed_lift_refusal`, `test_review_regressions.py::test_lift_needs_an_explicit_trigger_and_snapshots_licences` | Explicit finite licence set. |
| `DDC-TAPE-09` | Finite theorem | Ch. 5 §5.4 Thm 5.5 | When restriction along a complex extension commutes with $d_0$, exactness of the lifted residual implies exactness before the lift. | Lean: `Ddc.L_cannot_exactify`; Written proof (Ch. 5 Thm 5.5); Python: `test_fsm_and_demos.py::test_lifts_do_not_dissolve_a_survivor` | Commuting-restriction hypothesis required; abstract tape law for `Λ` does not check it. |
| `Aux (Ch. 5 §5.3)` | Computed fixture | Ch. 5 §5.3 | `FiniteLambdaLedger` checks exact nonnegative diagnostics, frozen row storage, endpoint matching, adjacency, non-final `is_descent`, and final `is_valid` booleans. | Python: `test_structural_lift.py::test_finite_lambda_ledger_valid_chain`, `test_structural_lift.py::test_finite_lambda_ledger_broken_invariants`, `test_publication_regressions.py::test_lambda_ledger_snapshots_rows_and_normalizes_exact_integer_inputs`, `test_publication_regressions.py::test_lambda_rows_and_endpoints_refuse_inexact_or_negative_diagnostics`, `test_publication_regressions.py::test_lambda_flags_are_booleans_instead_of_truthy_claims` | Consistency gate on supplied flags only; does not execute Rust certificate methods or require a resolved final endpoint. |

### Chapter 6 — Letter `D`: Descent ([`paper.md#chapter-6`](paper.md#chapter-6))

| Claim ID | Status | Section | Statement summary | Lean 4 / proof / Python binding | Scope and limits |
|---|---|---|---|---|---|
| `DDC-D-01` | Finite theorem | Ch. 6 §6.4 Prop 6.1 | Loss scalar $L(x) = \sum_{i>n} |x_i|$ is nonnegative. | Python: `test_letter_modules.py::test_loss_is_never_negative` | Sum of absolute values; $\mathbb{N}$ in Lean. |
| `DDC-D-02` | Finite theorem | Ch. 6 §6.4 Thm 6.2 | Descent is lossless iff every dropped coordinate is zero ($x \in \iota(\mathbb{Q}^n)$). | Lean: `Ddc.D_lossless_iff`, `Ddc.l1_eq_zero_iff`; Python: `test_descent.py::test_lossless_descent` | Coordinate projection $\pi$. |
| `DDC-D-03` | Finite theorem | Ch. 6 §6.4 Thm 6.3 | Projection is idempotent ($\pi \circ \pi = \pi$). | Lean: `Ddc.D_projection_idempotent` | Same target dimension. |
| `DDC-D-04` | Finite theorem | Ch. 6 §6.4 Prop 6.4 | Nonzero loss never emits `LOSSLESS_DESCENT`, and a lawful `D` carries a loss ledger (Law 6). | Lean: `Ddc.D_needs_ledger`; Python: `test_descent.py::test_descent_with_positive_loss`, `test_letter_modules.py::test_descent_books_its_ledger`, `test_review_regressions.py::test_descent_ledgers_are_immutable_and_consistent` | Abstract step law checks presence flag, not numerical loss ledger. |

### Chapter 7 — Letter `M`: Typed refusal ([`paper.md#chapter-7`](paper.md#chapter-7))

| Claim ID | Status | Section | Statement summary | Lean 4 / proof / Python binding | Scope and limits |
|---|---|---|---|---|---|
| `DDC-M-01` | Finite theorem | Ch. 7 §7.4 Thm 7.1 | Lawful `M` preserves state, names a reason from the closed vocabulary, and moves control to `Refused`. | Lean: `Ddc.M_preserves_state`, `Ddc.M_refuses`; Python: `test_automaton.py::test_every_reason_in_the_vocabulary_is_admitted_by_M`, `test_automaton.py::test_each_law_fires_on_its_own_violation` | Closed vocabulary is paper-owned (`R-DDC-05`). |
| `DDC-M-02` | Definition | Ch. 7 §7.4 Prop 7.2 | Ungrounded locus is an intake refusal (`enters_ddc_trace = false`) and never enters the tape. | Python: `test_letter_modules.py::test_ungrounded_locus_is_an_intake_refusal_that_never_enters_the_tape`, `test_typed_refusal.py::test_refusal_ungrounded_locus` | Pre-admission intake gate. |
| `DDC-M-03` | Computed fixture | Ch. 7 §7.4 Prop 7.3 | Missing or invalid witness yields `REFUSED_INVALID_WITNESS`. | Python: `test_typed_refusal.py::test_refusal_invalid_witness` | Finite request gate. |
| `DDC-M-04` | Computed fixture | Ch. 7 §7.4 Prop 7.4 | Cost above remaining budget yields `REFUSED_BUDGET_EXHAUSTED`. | Python: `test_typed_refusal.py::test_refusal_budget_exhausted` | Finite budget check. |

### Chapter 8 — Letter `T`: Terminalization ([`paper.md#chapter-8`](paper.md#chapter-8))

| Claim ID | Status | Section | Statement summary | Lean 4 / proof / Python binding | Scope and limits |
|---|---|---|---|---|---|
| `DDC-T-01` | Conditional theorem | Ch. 8 §8.4 Prop 8.1 | If every charged step costs at least $\varepsilon > 0$ from budget $B_0$, at most $\lfloor B_0 / \varepsilon \rfloor$ charged steps occur. | Written proof (Ch. 8 Prop 8.1); Python: `test_letter_modules.py::test_budget_bounds_the_number_of_charged_steps` | Requires nonnegative budget and uniform positive step charge. |
| `DDC-T-02` | Computed fixture | Ch. 8 §8.4 Prop 8.2 | Under the simple policy, zero residual with $\Gamma_2 = 0$ and adequate detector yields `LOCAL_GREEN_FOR_SCOPE` with `authority_terminal = "F_term:REFUSED"`. | Python: `test_terminalization.py::test_terminal_local_green`, `test_letter_modules.py::test_terminal_evaluator_refuses_to_seal_open_or_blind_states` | Local policy only; does not test nine-fact policy for deployed systems. |
| `DDC-T-03` | Computed fixture | Ch. 8 §8.4 Prop 8.3 | Non-decreasing residual over lookback window halts with `HALTED_STAGNANT_PROGRESS`. | Python: `test_terminalization.py::test_terminal_stagnant_progress` | Simple policy fixture. |
| `DDC-T-04` | Finite theorem | Ch. 8 §8.4 Thm 8.4 | `T` seals: control becomes `Terminalized` and admits no further letters. | Lean: `Ddc.T_seals`, `Ddc.terminal_absorbing`; Python: `test_automaton.py::test_terminal_and_refusal_absorption` | Abstract automaton law. |
| `DDC-T-05` | Finite theorem | Ch. 8 §8.4 Thm 8.5 | Lawful `T` preserves state, requires $\Gamma_2 = 0$ and adequate detector, and lands on `ExactRepair` or `ClosedResidual`. | Lean: `Ddc.T_never_seals_open`, `Ddc.T_routing`; Python: `test_automaton.py::test_each_law_fires_on_its_own_violation`, `test_automaton.py::test_open_obstruction_is_never_sealed_without_a_priced_move` | Detector adequacy is a supplied assumption. |
| `DDC-T-06` | Finite theorem | Ch. 8 §8.4 Thm 8.6 | `CanContinue_n` holds iff all nine strict Boolean conjuncts hold. | Lean: `Ddc.canContinue_iff`; Python: `test_letter_modules.py::test_can_continue_is_the_conjunction_of_the_nine_named_conjuncts`, `test_review_regressions.py::test_explicit_continuation_facts_gate_terminal_admission` | Supplied Boolean facts are assumptions, not independently verified runtime facts. |

---

## Table 5 — Fenced appendices ([`docs/appendices.md`](docs/appendices.md))

| Claim ID | Status | Appendix | Statement summary | Evidence / binding | Scope and limits |
|---|---|---|---|---|---|
| `DDC-OPEN-03` | Open problem | App. A | Candidate ZX-to-cochain adapter with colour-relative affine coboundary $(d_0\theta)_{u\to v} = \theta_v - \theta_u - H_{u,v}$. | Spec sketch (`docs/appendices.md` App. A) | Not core DDC; $d_1 d_0 = 0$ for affine $H$ and rational phase shadow remain open. |
| `DDC-OPEN-04` | Open problem | App. B | Observer-gauge comparison on a hollow 6-cycle: separable $\ell^1$ norm $2$ vs rotation-invariant $\ell^2$ norm $\sqrt{2}$ for $(1,1)$. | Note (`docs/appendices.md` App. B) | Leaves $\mathbb{Q}$ at $\sqrt{2}$; formal Fenchel–Rockafellar finite certificate open. |
| `OE010-06` | Positioning | App. C.1 | Trajectory recording mapping tool/human actions to cochain classes and readable evidence. | Positioning (`docs/appendices.md` App. C.1) | Legacy recorder is outside this deposit; no claim depends on it. |
| `OE010-07` | Positioning | App. C.2 | Projection-context congruence via coalgebraic partition refinement (Birkmann et al., arXiv:2204.06248). | Positioning (`docs/appendices.md` App. C.2) | No implementation imported or relied on here. |
| `OE010-08` | Computed fixture | App. C.3 | Newton–Leibniz integration of $f(x)=x$ on $[0,10]$ over exact $\mathbb{Q}$ as `C·R·E·I·T` (left sum $45$, defect $5$, exact $50$). | Python: `demos.newton_leibniz`, `test_fsm_and_demos.py::test_newton_leibniz_is_exact` | Exact $\mathbb{Q}$ path fixture; no pasted hash in prose. |
| `OE010-11` | Open problem | App. D | Self-maintenance mode relating `C·R·Λ·I·T` to an $E_\infty$ filtration page. | Proposal (`docs/appendices.md` App. D) | No code in this deposit implements it. |
| `OE010-12` | Open problem | App. D | Skill objects proposed as residual classes surviving licensed attachments. | Proposal (`docs/appendices.md` App. D) | Definition proposal; open. |
| `OE010-13` | Open problem | App. D | Meta-skills proposed as classes persisting across carrier families. | Proposal (`docs/appendices.md` App. D) | Definition proposal; open. |
| `OE010-14` | Open problem | App. D | Spectral sequence on a minimal complex for licensed cell attachments. | Constrained by Demo 3, Thm 5.5, and `test_review_regressions.py::test_attaching_a_face_must_pair_nontrivially_with_the_residual` | Page-by-page account over a declared filtration remains open. |
| `OE010-15` | Open problem | App. D | Coloured operads of skills with loss-ledger accumulation. | Design sketch (`docs/appendices.md` App. D) | Associativity and unit laws open; composition mints no authority. |

---

## Table 6 — Residuals (`paper.md` §21) and legacy obligations

| ID | Status | Summary | Route / note |
|---|---|---|---|
| `R-DDC-01` | Discharged | Tape automaton and Part III theorems (v1.0.0) | Discharged in `paper.md` §§10–12, `lean4/Ddc/`, `code/ddc/automaton.py`. |
| `R-DDC-02` | Historical gap | Historical comparison model's `E` law admits class-crossing edits; paper requires exact class before `E`. | Recorded in `paper.md` §7, Ch. 1; resolved in governance contracts; current Rust parity requires separate pinned audit. |
| `R-DDC-03` | Historical gap | Historical comparison model's `R` law does not fix $\Gamma_2$. | Recorded in `paper.md` §7, Ch. 2; resolved in governance contracts; current Rust parity requires separate pinned audit. |
| `R-DDC-04` | Historical gap | Historical comparison model does not enforce Law 8 (no scope laundering by `C`). | Recorded in `paper.md` §7, Ch. 3; resolved in governance contracts; current Rust parity requires separate pinned audit. |
| `R-DDC-05` | Historical gap | Historical comparison model does not check Laws 3–6, refusal vocabulary, or detector adequacy at step level. | Recorded in `paper.md` §7, Ch. 4–8; resolved in governance contracts; current Rust parity requires separate pinned audit. |
| `R-DDC-06` | Discharged | $\Phi_1$ needed a dual witness, not only a primal potential. | Discharged by `cochain.phi1_certificate` and `test_cochain.py::test_phi1_certificates_close_the_duality_gap_exactly`. |
| `R-DDC-07` | Open | Proposition 3.2 and Theorem 3.3 have written proofs only; core Lean lacks the required linear algebra. | Deferred to a later Lean version. |
| `PL-OE010-1` | Archived | Legacy v0.1.0 extraction obligation: claim-type body and build ledger. | Superseded by this v1.0.3 reconciliation. |
| `PL-OE010-2` | Archived | Legacy v0.1.0 extraction obligation: adversary pass record. | Historical v0.2.0 pass recorded in `paper_change_log.md`; superseded by v1.0.0–v1.0.3 revisions. |
| `PL-OE010-3` | Archived | Legacy v0.1.0 extraction obligation: confirm Omega Engine Primitives box. | Bound by scope note (`OE010-02`) in `paper.md` §1, §3. |

---

## Lean 4 axiom census summary

- **Report:** [`lean4/axiom_report.txt`](lean4/axiom_report.txt)
- **Toolchain:** Lean `4.34.0` (`commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`, Release), no Mathlib
- **Theorem count:** 61
- **Allowed axioms:** `propext`, `Quot.sound` (zero `sorry`, zero custom axioms reported in `axiom_report.txt`)
