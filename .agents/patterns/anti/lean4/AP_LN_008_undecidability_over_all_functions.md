---
pattern_id: AP_LN_008
name: undecidability_over_all_functions
category: anti_pattern
operad_type: AntiMorphism
operad_source_colours: ["Proof"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: HP_LN_008_decider_class_named
language: lean4
authority_effect: None
---

# Anti-Pattern: Undecidability Over All Functions (`AP_LN_008`)

## Description

A theorem concludes that no Boolean function decides a predicate. Classical logic gives such a function for every predicate, so the hypotheses cannot all hold and the theorem is empty.

## Detection Signature

`lean --run omega_engine/moscow/operads/skills/techne-code-lean4-anti-patterns/scripts/StatementCensus.lean MODULE...` flags a conclusion `¬ ∃ d, ∀ …, d … = true ↔ P …` that asks nothing else of `d`.

## Hazard & Failure Mode

`cm28_semithue_reach_undecidable_of_universal` assumed that every function on codes is realized by a machine. `diag_hypothesis_unsatisfiable` refutes that assumption (ANM-047).

## Limits

Other spellings, such as `IsEmpty (DecidablePred P)`, are not matched.

## Regression Case

`test_lean_statement_shapes.py::test_census_flags_each_shape`; the benign twin restricts `d` to a class.

## Dual Healthy Pattern

See [HP_LN_008_decider_class_named](../../helpful/lean4/HP_LN_008_decider_class_named.md).
