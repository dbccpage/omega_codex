# Canonical Aleph references — 110_fiber_descent_and_observational_obstruction (Wave 6 snippet, append to paper_claim_ledger.md; manuscript not overwritten)

AuthorityEffect: None. GenesisEffect: None. Base main `3deaf5d7118b78a2363fbbbf427c6af3741238d1`. Full rows: `fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv`. Discovery-declaration rows (807) are in the crosswalk, not repeated here.

| claim_id | verified | disposition | canonical_module | canonical_declaration | remaining_obligation |
|---|---|---|---|---|---|
| C01 | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.0.0.0.3.Obstruction.lean | Aleph.Obstruction.O_blocks_factors |  |
| C02 | PROVED | DISCHARGED | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.directed_not_obstruction_applied |  |
| C03 | PROVED | DISCHARGED | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.kernelLe_iff_realized_decode |  |
| C04 | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean | Aleph.Discovery.FiberDescent.exists_descent_iff_fiber_law | classical choice in construction; quotient/section forms choice-free |
| C05 | PROVED | EXISTING_OWNER | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean | FiberDescentExamples.hiddenToggle_descends_explicit | paper-local example retained |
| C06 | PROVED | DISCHARGED | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.quotient_descent_iff_and_unique |  |
| C07 | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean | Aleph.Discovery.TransformationDescent.projected_comp | WitnessedDifference section_factorization (Math side) not in Aleph closure; remains read-only |
| C08 | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean | Aleph.Discovery.TransformationDescent.projected_comp |  |
| C09 | PROVED | PROMOTED | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.fiber_law_of_selected_comp_all_inner | AbsorbResidue copy becomes duplicate after landing |
| C10 | REFUTED | COUNTERMODEL | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.selected_comp_single_inner_not_enough_T2 |  |
| C11 | REFUTED | COUNTERMODEL | fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean | Aleph.Discovery.FiberDescent.descent_unique_empty_unit |  |
| C12 | PROVED | DISCHARGED | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.descent_unique_applied |  |
| C13 | PROVED | DISCHARGED | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.surjective_of_unique_descent |  |
| C14 | PROVED | DISCHARGED | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.induced_unique_on_image_applied |  |
| C15 | BLOCKED | BLOCKED |  |  | rerun code/test_fiber_descent.py in equipped env |
| C16 | PROVED | EXISTING_OWNER | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean | FiberDescentExamples.quarterTurn_selected_not_compose |  |
| C17 | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.2.3.1.4.SixPredicates.lean | Aleph.Discovery.SixPredicates.observationalZero_of_total |  |
| C18 | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.2.3.1.4.SixPredicates.lean | Aleph.Discovery.SixPredicates.literalInvariance_iff_not_escape | independence not claimed |
| C19 | CHECKED | EXISTING_OWNER |  | check_fiber_classifier.py (work_w01) | 4-section agreement not separately enumerated in w01 checker |
| C20 | BLOCKED | BLOCKED | fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean | Aleph.Discovery.FiberDescent.descent_unique_empty_unit | exact map counts (4/2/1) fixture not rerun |
| C21 | BLOCKED | BLOCKED |  |  | rerun population_descent |
| C22 | PROVED | CONDITIONAL | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean | FiberDescentExamples.no_orthogonal_null_section | rational-carrier Lean form not built; Wave4 geometry |
| C23 | BLOCKED | BLOCKED |  |  | rerun metric_controls(8) |
| C24 | CONJECTURE | OPEN |  |  | open; no claim |
| C25 | CHECKED | BLOCKED |  |  | historical provenance not re-derived |
| C26 | BLOCKED | BLOCKED |  |  | rerun test_stop_bit_machines.py |
| C27 | PROVED | EXISTING_OWNER | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean | FiberDescentExamples.stopBit_blocked | machine dynamics themselves Python-only (C26) |
| C28 | REFUTED | COUNTERMODEL | fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean | Aleph.Discovery.FiberDescent.sufficient_not_constant_within_answer_classes |  |
| C29 | PROVED | DISCHARGED | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.kernelLe_iff_refines | minimally_sufficient_iff_kernel_eq owner in FiberDescent |
| C30 | PROVED | EXISTING_OWNER | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean | FiberDescentExamples.four_values_need_more_than_three | 98-map enumeration fixture not rerun |
| C31 | BLOCKED | BLOCKED | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean | FiberDescentExamples.encode_factors | Python fixture not rerun |
| C32 | CONJECTURE | OPEN |  |  | open; capacity/existence/discoverability separate |
| C33 | PROVED | CONDITIONAL | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean | FiberDescentExamples.delayed_halted_at_four | Python horizon_stop_bit not rerun |
| C34 | PROVED | EXISTING_OWNER | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean | FiberDescentExamples.productive_invariant | stage record, not Python object |
| C35 | PROVED | EXISTING_OWNER | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean | FiberDescentExamples.silent_tape_differs |  |
| C36 | BLOCKED | BLOCKED |  |  | historical only |
| C37 | CONJECTURE | OPEN |  |  | open |
| C38 | CONJECTURE | OPEN |  |  | open |
| C39 | REFUTED | INVALID |  |  |  |
| W1-01 | PROVED | PROMOTED | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.descent_classifier |  |
| W1-02 | PROVED | PROMOTED | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.findObstruction_some |  |
| W1-03 | PROVED | PROMOTED | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean | Aleph.Discovery.FiberDescent.admissible_iff_refines_joint |  |
| W1-04 | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.3.0.2.0.WitnessExtraction.lean | Aleph.Discovery.FiberDescent.mistake_iff_O |  |
