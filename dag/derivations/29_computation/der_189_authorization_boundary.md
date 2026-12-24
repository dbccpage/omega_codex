---
id: "DER-189"
code: "COMP-AUTHORIZATION-BOUNDARY"
title: "Authorization Boundary: Report Factorization, Closed Two-Sided Verdicts and Finite Extensions"
stage: "07_computation"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
placeholder: "C07B"
lean_module: "Computation.AuthorizationBoundary"
lean_file: "../../../fm/lean/Math/Computation/AuthorizationBoundary.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_authorization_boundary_verification.json"
parents:
  - "OWE-01"
  - "DER-05"
  - "TFQ-0684"
children:
  - "DER-190"
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_authorization_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-189: Authorization Boundary: Report Factorization, Closed Two-Sided Verdicts and Finite Extensions

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

In ../../../fm/lean/Math/Computation/AuthorizationBoundary.lean (core-only reconstruction of TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d:fm/lean/Authorization/AuthIncompleteness/Core.lean, Terminal.lean, Externality.lean, PDModels.lean, PDBridge.lean, and atlas 090_computation_complexity_pvnp/computation_proofs.md sections 3.0, 3.2, 3.3 items 1 and 2, 3.4 item 2; layer structural obstruction with finite fixtures, no physical, organizational or LLM reading): a decision reading only a report is totally correct only if validity is constant on report fibers (total_authorization_requires_adequacy), so one fiber with two validity values blocks every report-only decision (split_fiber_blocks_total_authorization), while the identity report decides every validity (identity_report_decides, by definition); the one-bit packet with the receipt into Unit is blocked (self_receipt_blocks_authorization) and the complete receipt decides (complete_receipt_decides_toy_contract, by definition, since the receipt is the validity bit). For a terminalizer into authorized, rejected, unresolved, the acceptance bit (true exactly at authorized, acceptance_bit_true_iff) decides validity iff the terminalizer is acceptance-sound and acceptance-complete (acceptance_bit_decides_iff); a rejection-sound closed terminalizer is acceptance-complete (closed_two_sided_terminalization_is_acceptance_complete); hence under the supplied premise NoTotalDecider allowed valid and allowed (acceptanceBit t), t is not both sound and complete (no_total_decider_blocks_sound_complete_authorization) and not acceptance-sound, rejection-sound and closed (no_total_decider_blocks_closed_two_sided_terminalization); each of the five hypotheses is needed, by countermodels on Bool with the class of all deciders, the empty class, or the class holding only the bit of a constant terminalizer (closed_two_sided_needs_no_decider, _allowed_bit, _acceptance_sound, _rejection_sound, _closed), and likewise each of the four hypotheses of the sound-and-complete theorem (sound_complete_needs_no_decider, _allowed_bit, _acceptance_sound, _acceptance_complete) and each of the two of the acceptance-completeness theorem, by reject-all and leave-all-unresolved (acceptance_complete_needs_rejection_sound, _closed); on Bool with validity the bit, true to authorized and false to rejected has all four properties (finite_closed_terminalizer_remains_possible). By definition, report-only authorization of a presentation does not depend on its site labels, because CanAuthorize does not read the site fields (can_authorize_site_independent, Iff.rfl); hence, again by definition as far as the sites go, all four corners hold: same site and complete report authorizes, distinct sites and collapsed report does not, distinct sites and complete report authorizes, same site and collapsed report does not (physical_separation_neither_needed_nor_sufficient_for_toy_authorization, site_relation_irrelevant_all_corners); the only content is the report adequacy of the complete report and the split fiber of the collapsed one. Over the Bool primitive the identity and rejecting extensions differ in validity and terminal value at the same point (primitive_interface_has_distinct_authorization_extensions, extensions_differ; fixture evaluation: the extensions read only the carrier type of the primitive, not mark or zero, so this is not a fact about difference structure). Over the zero-equivalence kernel of DER-05 a decision reading only the residual class exists iff validity is constant on ZeroRel classes (pd_quotient_decision_exists_iff; its if direction holds by definition via Quotient.lift), and the collapse kernel on Bool blocks it (collapse_pd_blocks_report_only_authorization). Differences from the source: Decides and NoTotalDecider restated locally (the transport theorems of GlobalLift.lean are C06); PDBridge carried over OmegaCodex.ZeroEquivalence.Kernel instead of its TFQM import Core (lean4/Core.lean, present at the pin and core-only; ProjectionFiber.J011 is defined in PDBridge.lean itself), whose PrimitiveDifference has the same five fields, so the carried statements and the legacy ones are definitionally interchangeable; the converse of the acceptance-bit theorem, the identity-report theorem, site independence with the two missing corners, the eleven necessity countermodels, extensions_differ and the quotient iff are new; fixture evaluations are kept and marked. Admissions: Lean core host, Bool verdicts, the decision class and the no-decider premise as supplied inputs (no Rice or halting theorem), the declared fixtures, ZeroEquivalence.Kernel. No minimum is claimed.

## §2. Lean Correspondence

Module `Computation.AuthorizationBoundary` in `../../../fm/lean/Math/Computation/AuthorizationBoundary.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_authorization_boundary_verification.json`: 52 theorems, axiom tally Quot.sound, propext: 4; none: 48. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED):

- `OmegaCodex.Computation.AuthorizationBoundary.total_authorization_requires_adequacy`
- `OmegaCodex.Computation.AuthorizationBoundary.split_fiber_blocks_total_authorization`
- `OmegaCodex.Computation.AuthorizationBoundary.identity_report_decides`
- `OmegaCodex.Computation.AuthorizationBoundary.self_receipt_blocks_authorization`
- `OmegaCodex.Computation.AuthorizationBoundary.complete_receipt_decides_toy_contract`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.acceptance_bit_true_iff`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.acceptance_bit_decides_iff`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.acceptance_bit_decides_of_sound_complete`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.no_total_decider_blocks_sound_complete_authorization`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.closed_two_sided_terminalization_is_acceptance_complete`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.no_total_decider_blocks_closed_two_sided_terminalization`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.finite_closed_terminalizer_remains_possible`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.closed_two_sided_needs_no_decider`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.closed_two_sided_needs_allowed_bit`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.closed_two_sided_needs_acceptance_sound`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.closed_two_sided_needs_rejection_sound`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.closed_two_sided_needs_closed`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.sound_complete_needs_no_decider`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.sound_complete_needs_allowed_bit`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.sound_complete_needs_acceptance_sound`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.sound_complete_needs_acceptance_complete`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.acceptance_complete_needs_rejection_sound`
- `OmegaCodex.Computation.AuthorizationBoundary.Terminal.acceptance_complete_needs_closed`
- `OmegaCodex.Computation.AuthorizationBoundary.Externality.physical_separation_neither_needed_nor_sufficient_for_toy_authorization`
- `OmegaCodex.Computation.AuthorizationBoundary.Externality.site_relation_irrelevant_all_corners`
- `OmegaCodex.Computation.AuthorizationBoundary.PDModels.primitive_interface_has_distinct_authorization_extensions`
- `OmegaCodex.Computation.AuthorizationBoundary.PDModels.extensions_differ`
- `OmegaCodex.Computation.AuthorizationBoundary.PDBridge.pd_quotient_decision_exists_iff`
- `OmegaCodex.Computation.AuthorizationBoundary.PDBridge.collapse_pd_blocks_report_only_authorization`

All 52 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`.

Named modelling inputs (hypotheses or declared carriers, not Lean axioms):

- Lean core host
- Bool verdict carrier
- decision class allowed and premise NoTotalDecider allowed valid supplied as inputs (no Rice or halting theorem here; transport is C06)
- declared validity predicates, reports, site labels, policies and extensions of the fixtures
- OmegaCodex.ZeroEquivalence.Kernel as the carrier of the primitive difference quotient (DER-05)

Edges:

- from `OWE-01` (requires_admission): DER-189 names S0_lean_core_host, provided by OWE-01.
- from `DER-05` (derives): imports ZeroEquivalence and carries the bridge over Kernel, its quotient and class map.
- from `TFQ-0684` (extends_to): the evaluator-authorization factorization obstruction is the same boundary in the projection-obstruction carrier; cited, not imported.
- to `DER-190` (extends_to, DERIVED): Authorization Machines: Direct Machine Halt, Token Code Round Trip, Tape-Control Reports and Replay Binding. machine-level fixtures for the boundary statements; cited, not imported.

## §4. Legacy Differences and Falsification Boundary

Decides and NoTotalDecider restated (legacy GlobalLift.lean, slice C06); PDBridge.lean imports the TFQM module Core (lean4/Core.lean, present at fdf9bbd6, core Lean only, deleted only in the local working tree; it supplies ProjectionFiber.Core.PrimitiveDifference, ResidualQuotient, classOf and classOf_eq_iff, while ProjectionFiber.J011 with pdSetoid, pdProj and collapsePD is defined in PDBridge.lean itself); the bridge is carried over OmegaCodex.ZeroEquivalence.Kernel, which has the same five fields, with pdProj = classOf and the duplicate FactorsThrough merged; copying the fields, ZeroRel agrees by Iff.rfl, the residual quotients by rfl, and the carried and legacy main theorems imply each other (checked against the legacy files compiled under Lean 4.33); new: acceptance_bit_decides_iff and its converse, identity_report_decides (by definition), can_authorize_site_independent (by definition, Iff.rfl), separatedComplete and coLocatedCollapsed with site_relation_irrelevant_all_corners (site part by definition), the five closed_two_sided_needs_*, four sound_complete_needs_* and two acceptance_complete_needs_* countermodels, extensions_differ (fixture evaluation), pd_quotient_decision_exists_iff; id replaced by explicit lambdas.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_authorization_boundary_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.
