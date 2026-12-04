# Map: H3V7N5QF@e38945d `lean4/` onto Omega Codex

Source pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Clone (read-only): `C:\Users\a343o\AppData\Local\Temp\H3V7N5QF-e38945d\lean4`.
Omega destination considered: `lean4/` (reconstructions under `lean4/WitnessedDifference/`), plus DAG notes under `dag/derivations/` that name a source path. Neither tree was modified. `lean4_core/` was not mapped.

A declaration is a `theorem`, `lemma`, `def`, `abbrev`, `structure`, or `inductive` found by search. A file is **carried** only when an opened Omega Lean file or DAG derivation note names that source path and accounts for every declaration. **Partial** means the path is named and at least one declaration is omitted. **Absent** means the path is not named there. Root files that only import their directory are **reference-only**. `Axioms.lean` files are `#print axioms` scripts with no declarations of the searched kinds: **do-not-import**. Deletion blocker is yes for absent or partial, and no otherwise.

Reconstructions are core-only rebuilds on lists or bounded functions. They are not byte copies. Destination of a carried or partial file is Omega `lean4` (the module named in the table). Destination of absent, reference-only, and do-not-import files is none.

## Counts

| Item | Count |
| --- | ---: |
| Lean files | 134 |
| Declarations | 1744 |
| Carried files | 2 (17 declarations) |
| Partial files | 39 (819 declarations) |
| Absent files | 51 (908 declarations) |
| Reference-only files | 21 (0 declarations) |
| Do-not-import files | 21 (0 declarations) |

No source file is fully carried except `lean4/Seventeenth/Answers.lean` and `lean4/Seventeenth/Rename.lean`.

## Table

| source path | declaration count | status | omega module opened | DAG ids | omitted declaration names (if partial) | deletion blocker |
| --- | ---: | --- | --- | --- | --- | --- |
| lean4/Eighteenth.lean | 0 | reference-only | — | — | — | no |
| lean4/Eighteenth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Eighteenth/Writing.lean | 5 | partial | — (cited only in the ledger) | — | braWritten, swappedGiven, given_ne_bra, swapped_ne_given, swapped_ne_bra | yes |
| lean4/Eighth.lean | 0 | reference-only | — | — | — | no |
| lean4/Eighth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Eighth/Compare.lean | 9 | absent | — | — | — | yes |
| lean4/Eighth/Cost.lean | 28 | partial | fm/lean/WitnessedDifference/TwoRelationChangeCost.lean | DER-99, OWE-42 | lostA8, lostB8, costA8, costB8, costA8_eq, costB8_eq, costA8_ofR, costB8_ofR, Step8.split, Step8.size_step, Reach8.size_parity, lostA8_step, lostB8_step, Step8.costA_le, Step8.costB_le, Reach8.costA_le, Reach8.costB_le, costA8_givenA8, costB8_givenB8, fewest_changes8_lower_A, fewest_changes8_lower_B, reach8_raise, reach8_from_ofR, fewest_changes8_A, fewest_changes8_B, fewest_changes8_of_r_A, fewest_changes8_of_r_B, s_costs_its_total | yes |
| lean4/Eighth/Reach.lean | 19 | partial | fm/lean/WitnessedDifference/TwoRelationChangeCost.lean | DER-99, OWE-42 | reach8_clear_s, reach8_of_names, reach8_iff, reach8_iff_r, result8_iff_A, result8_iff_B, results_pair, s_is_a_result, reach8_symm, reach8_back_A, reach8_total, merged_never_apart8, remove_addAssertion, cycle2_8, Reach8.cycles, Reach8.unbounded, no_return_fails8, antisymm_fails8, length_not_unique8 | yes |
| lean4/Eighth/Rename.lean | 20 | absent | — | — | — | yes |
| lean4/Eighth/State.lean | 52 | absent | — | — | — | yes |
| lean4/Eighth/Step.lean | 17 | absent | — | — | — | yes |
| lean4/Eleventh.lean | 0 | reference-only | — | — | — | no |
| lean4/Eleventh/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Eleventh/Compare.lean | 9 | absent | — | — | — | yes |
| lean4/Eleventh/Rename.lean | 3 | absent | — | — | — | yes |
| lean4/Eleventh/State.lean | 16 | partial | — (ledger cites the path; Descent.lean does not) | TFQ-0593 | Writing, injOn, determinesRel, determines, coarser, Labeled, size, start, collide, apart, twoBetween, twoBetween_wf, mem_twoBetween_T, twoBetween_M_r_01, twoBetween_M_r_00, twoBetween_M_s | yes |
| lean4/Eleventh/Step.lean | 15 | partial | — (ledger cites the path; Descent.lean does not) | TFQ-0593 | Step11, Reach11, Step9.toStep11, Step11.toStep9, inj_determines, coarser_of_not_determines, writing_not_assertion, twoBetween_not_determines_r, twoBetween_determines_s, r_collision_not_s, apart_injOn_twoBetween, apart_determines_twoBetween, collide_keeps_terms, identify_drops_a_term, first_change_adds_term11 | yes |
| lean4/Fifteenth.lean | 0 | reference-only | — | — | — | no |
| lean4/Fifteenth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Fifteenth/Compare.lean | 14 | partial | — (cited only in the ledger) | — | fewest_changes15, reach15_iff, results_pair15, no_third_rel, r_admission_is_s_result, no_cross_constraint, toNDSt, StepTagged, ReachTagged, every_reached_can_be_admitted, step_reaches_not_admitted, tagged_one_nothing, tagged_extra, tagged_cost_fails | yes |
| lean4/Fifteenth/Rename.lean | 3 | absent | — | — | — | yes |
| lean4/Fifteenth/State.lean | 8 | absent | — | — | — | yes |
| lean4/Fifteenth/Step.lean | 17 | absent | — | — | — | yes |
| lean4/Fifth.lean | 0 | reference-only | — | — | — | no |
| lean4/Fifth/Answers.lean | 14 | absent | — | — | — | yes |
| lean4/Fifth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Fifth/Compare.lean | 6 | absent | — | — | — | yes |
| lean4/Fifth/Cost.lean | 69 | absent | — | — | — | yes |
| lean4/Fifth/Reach.lean | 28 | absent | — | — | — | yes |
| lean4/Fifth/Rename.lean | 12 | absent | — | — | — | yes |
| lean4/Fifth/State.lean | 18 | absent | — | — | — | yes |
| lean4/Fifth/Step.lean | 20 | absent | — | — | — | yes |
| lean4/Fourteenth.lean | 0 | reference-only | — | — | — | no |
| lean4/Fourteenth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Fourteenth/Compare.lean | 14 | partial | — (cited only in the ledger) | — | fewest_changes14, reach14_iff, results_pair14, no_third_rel, r_leftover_is_s, no_cross_constraint, toNDSt, StepTagged, ReachTagged, tagged_one_nothing, add_remove, tagged_extra, oneTerm9_add_M, tagged_cost_fails | yes |
| lean4/Fourteenth/Rename.lean | 3 | absent | — | — | — | yes |
| lean4/Fourteenth/State.lean | 8 | absent | — | — | — | yes |
| lean4/Fourteenth/Step.lean | 21 | absent | — | — | — | yes |
| lean4/Fourth.lean | 0 | reference-only | — | — | — | no |
| lean4/Fourth/Answers.lean | 13 | absent | — | — | — | yes |
| lean4/Fourth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Fourth/Compare.lean | 9 | partial | fm/lean/Math/WitnessedDifference/AdditiveReachContainment.lean | DER-149 | reach4_givenA_iff, reach4_givenB_iff, results_extend, results_extend_B, arb_twice_result, size_ofSt, antisymm_survives | yes |
| lean4/Fourth/Contain.lean | 27 | partial | fm/lean/Math/WitnessedDifference/AdditiveReachContainment.lean | DER-149 | Contains4.refl, Contains4.trans, Contains4.antisymm, Step4.contains, Reach4.contains, Contains4.toSt, _root_.Seed.Third.Contains.ofSt, contains4_of_toSt, Reach4.term_persists, Reach4.asserted_persists, Reach4.name_a, Reach4.name_b, Reach4.arb_persists, Reach4.arb_mult_le, Reach4.bra_persists, Reach4.names_apart, Reach4.two_terms, Reach4.card_T_le, Contains4.total_le, Reach4.total_le, Reach4.obstruction_persists, adding_xrx_always_obstructed4, Reach4.xrx_still_obstructed, Reach4.split_mono, arb_twice | yes |
| lean4/Fourth/Cost.lean | 28 | partial | fm/lean/Math/WitnessedDifference/AdditiveReachContainment.lean | DER-149 | Step4.size_eq, Reach4.size_eq, Reach4.no_return, fewest_changes4_lower_A, fewest_changes4_lower_B, reach4_addTerms, reach4_raise, total_widen, reach4_by_additions, reach4_of_contains, givenA4_contains, givenB4_contains, fewest_changes4_upper_A, fewest_changes4_upper_B, fewest_changes4_A, fewest_changes4_B, reach4_givenA_contains, reach4_givenB_contains, reach4_givenA_two_terms, reach4_givenB_two_terms, oneTerm4, oneTerm_unreachable4_A, oneTerm_unreachable4_B, givenA4_to_givenB4, givenB4_never_givenA4 | yes |
| lean4/Fourth/Rename.lean | 22 | absent | — | — | — | yes |
| lean4/Fourth/State.lean | 47 | absent | — | — | — | yes |
| lean4/Fourth/Step.lean | 21 | absent | — | — | — | yes |
| lean4/H3V7N5QF.lean | 0 | reference-only | — | — | — | no |
| lean4/H3V7N5QF/Answers.lean | 9 | partial | fm/lean/WitnessedDifference/ObstructionReadings.lean | DER-95 | remove_answer_one_way, remove_answer_two_way, build_answer, build_answer_reverse, image_merge_of_wf, build_gives_back, build_reverse_gives_back, build_needs_term_and_assertion | yes |
| lean4/H3V7N5QF/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/H3V7N5QF/Basic.lean | 16 | partial | fm/lean/Math/WitnessedDifference/IdentificationObstruction.lean | DER-87 | given_distinct, bra_not_refuted, bra_not_derived, two_states_on_given_terms, two_states_differ, passing_on_refutes_bra, merge_of_ne | yes |
| lean4/H3V7N5QF/Cost.lean | 51 | partial | fm/lean/WitnessedDifference/ObstructionReadings.lean | DER-95 | size_addTerm, size_addAssertion, miss_of_not_mem, lostA_of_eq, lostA_of_ne, lostB_of_eq, lostB_of_ne, lostA_le_two, lostB_le_three, lostA_addTerm, lostB_addTerm, miss_addAssertion, lostA_addAssertion, lostB_addAssertion, lostA_remove, lostB_remove, lostA_identify, lostB_identify, Reach, Reach.legal, Reach.wf, Reach.nonempty, Reach.names_stay_merged, Reach.costA_le, Reach.costB_le, givenA_legal, givenB_legal, givenA_wf, givenB_wf, costA_givenA, costB_givenB, givenA_to_givenB, givenB_to_givenA | yes |
| lean4/H3V7N5QF/Finite.lean | 22 | partial | fm/lean/WitnessedDifference/ObstructionReadings.lean | DER-95 | identify_legal_iff, addAssertion_legal_iff, adding_xrx_always_obstructed, remove_legal, addTerm_legal, Step, Step.legal, merge_mem_erase, Step.wf, Step.nonempty, Step.names_stay_merged, obstruction_persists | yes |
| lean4/H3V7N5QF/Paths.lean | 20 | partial | fm/lean/WitnessedDifference/ObstructionReadings.lean | DER-95 | Reach.trans, reach_addTerms, reach_addAssertions, reach_removes, reach_by_edits, edits_count, card_singleton_sdiff, card_pair_sdiff, lostA_eq_card, lostB_eq_card, given_terms_subset, givenB_to_oneTerm, fewest_changes_upper_A_apart, fewest_changes_upper_A_merged, fewest_changes_upper_B_apart, fewest_changes_upper_B_merged, fewest_changes_A, fewest_changes_B | yes |
| lean4/Nineteenth.lean | 0 | reference-only | — | — | — | no |
| lean4/Nineteenth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Nineteenth/Partial.lean | 17 | absent | — | — | — | yes |
| lean4/Ninth.lean | 0 | reference-only | — | — | — | no |
| lean4/Ninth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Ninth/Compare.lean | 18 | absent | — | — | — | yes |
| lean4/Ninth/Cost.lean | 24 | partial | fm/lean/WitnessedDifference/TwoRelationChangeCost.lean | DER-99 | Reach9.size_le, bare9, bare9_wf, bare9_empty, reach9_addTerms, reach9_raise, halfway9, halfway9_wf, cost_oneTerm9, Add9, AddReach9, Add9.toStep9, AddReach9.toReach9, Step9.lowers_or_adds | yes |
| lean4/Ninth/Reach.lean | 20 | partial | fm/lean/WitnessedDifference/TwoRelationChangeCost.lean | DER-99 | reach9_of_nonempty, reach9_iff, results_pair9, reach9_symm, reach9_total, empty9_never_returned, no_cycle_at_empty9, reach9_swap, result9_swap, cycle2_9, Reach9.cycles, Reach9.unbounded, twoTerms9, mem_twoTerms9_T, identify_twoTerms9, no_return_fails9, antisymm_fails9, length_not_unique9 | yes |
| lean4/Ninth/Rename.lean | 17 | absent | — | — | — | yes |
| lean4/Ninth/State.lean | 83 | partial | fm/lean/WitnessedDifference/TwoRelationChangeCost.lean | DER-99 | proj, WF, NothingIn, addTerm, addAssertion, remove, identify, name, swap, empty9, _root_.Seed.Eighth.DSt.forget, _root_.Seed.Seventh.NSt.ofR, ext_proj9, proj9_addTerm, proj9_addAssertion_self, proj9_addAssertion_other, proj9_remove_self, proj9_remove_other, proj9_identify, addAssertion9_T, remove9_T, identify9_T, addTerm9_T, wf_proj9, forget_name9, name9_names_one_term, proj_name9, proj_forget9, name9_addTerm, name9_addAssertion, name9_remove, name9_identify, forget9_addTerm, forget9_addAssertion, forget9_remove, forget9_identify, size_name9, size_forget9, name9_wf, wf_of_name9, wf_forget9, proj_ofR9_false, proj_ofR9_true, ofR9_T, ofR9_nothing_in_s, ofR9_wf, ofR9_addTerm, ofR9_addAssertion, ofR9_remove, identify_zero9, ofR9_identify, eq_ofR9_of_nothing_in_s, ofR9_empty, swap9_T, proj9_swap, swap9_swap, swap9_addTerm, swap9_addAssertion, swap9_remove, swap9_identify, swap9_empty, swap9_wf, swap9_M, empty9_proj, empty9_wf, empty9_size, empty9_not_nonempty, eq_empty9_of_wf, size9_swap, total_zero9, size_addTerm9, addTerm9_wf, size_addAssertion9, size_remove9, size_identify9, oneTerm9, size_oneTerm9, oneTerm9_wf, mem_oneTerm9_T, oneTerm9_proj | yes |
| lean4/Ninth/Step.lean | 22 | partial | fm/lean/WitnessedDifference/TwoRelationChangeCost.lean | DER-99 | _root_.Seed.Eighth.Step8.forget, Step9.name, _root_.Seed.Seventh.Step7.ofR, Step9.proj, Step9.swap, Step9.wf, Step9.nonempty_out, Step9.nonempty, first_change_adds_term9, Reach9.trans, Reach9.single, Reach9.eq_of_zero, Reach9.wf, Reach9.nonempty, _root_.Seed.Eighth.Reach8.forget, Reach9.name, _root_.Seed.Seventh.Reach7.ofR, Reach9.proj, Reach9.swap, reach9_empty_iff | yes |
| lean4/Second.lean | 0 | reference-only | — | — | — | no |
| lean4/Second/Answers.lean | 3 | partial | fm/lean/WitnessedDifference/CarryingMapObstruction.lean | DER-147 | build_answer3, build_answer3_reverse | yes |
| lean4/Second/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Second/Carry.lean | 17 | partial | fm/lean/WitnessedDifference/CarryingMapObstruction.lean | DER-147, OWE-38 | Carries.arb_persists, Carries.bra_persists, Carries.names_apart, Reach3.arb_persists, Reach3.bra_persists, Reach3.names_apart, Reach3.two_terms | yes |
| lean4/Second/Cost.lean | 31 | absent | — | — | — | yes |
| lean4/Second/Rename.lean | 25 | absent | — | — | — | yes |
| lean4/Second/Step.lean | 15 | partial | fm/lean/WitnessedDifference/CarryingMapObstruction.lean | DER-147 | Step3.toStep, Step.remove_or_step3, Step3.wf, Step3.nonempty, Reach3.toReach, Reach3.trans, Reach3.legal, Reach3.wf, Reach3.nonempty, Reach3.costA_le_inherited, Reach3.costB_le_inherited | yes |
| lean4/Seventeenth.lean | 0 | reference-only | — | — | — | no |
| lean4/Seventeenth/Answers.lean | 5 | carried | fm/lean/WitnessedDifference/ObstructionReadings.lean | DER-95 | — | no |
| lean4/Seventeenth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Seventeenth/Embed.lean | 9 | partial | fm/lean/WitnessedDifference/ObstructionReadings.lean | DER-95, OWE-41 | Step.toStep17, Step.unobstructed17, Step17.toStep, Reach.toReach17, Reach17.toReach, fewest_changes17_A, fewest_changes17_B | yes |
| lean4/Seventeenth/Perform.lean | 23 | partial | fm/lean/WitnessedDifference/ObstructionReadings.lean | DER-95 | identify_givenA_step, identify_givenB_step, identify_givenA_reach, identify_givenB_reach, oneLoop_hasXrx, mergedB_hasXrx, oneLoop_names, costA_oneLoop, costB_oneLoop, costA_mergedA, costB_mergedB, add_ara_step | yes |
| lean4/Seventeenth/Rename.lean | 12 | carried | fm/lean/WitnessedDifference/ObstructionReadings.lean | DER-95 | — | no |
| lean4/Seventeenth/State.lean | 7 | partial | fm/lean/WitnessedDifference/ObstructionReadings.lean | DER-95 | loopyWitness_not_loopFree | yes |
| lean4/Seventeenth/Step.lean | 23 | partial | fm/lean/WitnessedDifference/ObstructionReadings.lean | DER-95 | adding_xrx_step_obstructed, Reach17.wf, Reach17.nonempty, Reach17.names_stay_merged | yes |
| lean4/Seventh.lean | 0 | reference-only | — | — | — | no |
| lean4/Seventh/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Seventh/Compare.lean | 10 | absent | — | — | — | yes |
| lean4/Seventh/Cost.lean | 17 | absent | — | — | — | yes |
| lean4/Seventh/Reach.lean | 20 | absent | — | — | — | yes |
| lean4/Seventh/Rename.lean | 15 | absent | — | — | — | yes |
| lean4/Seventh/State.lean | 39 | absent | — | — | — | yes |
| lean4/Seventh/Step.lean | 16 | absent | — | — | — | yes |
| lean4/Sixteenth.lean | 0 | reference-only | — | — | — | no |
| lean4/Sixteenth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Sixteenth/Compare.lean | 9 | partial | fm/lean/WitnessedDifference/FeedbackRecordCost.lean | DER-144 | ninth_round_survives, leftOne_is_new, record_names_no_relation, twoBoth16, r_leftover_admitted_into_s, clearing_is_a_kind16, admitted_leftover_is_the_assertion, record_moved_only_by_removal_and_admission | yes |
| lean4/Sixteenth/Cost.lean | 37 | partial | fm/lean/WitnessedDifference/FeedbackRecordCost.lean | DER-144, OWE-35 | Step16.potential_le, Rise16.toStep16, Fall16.toStep16, ReachD.toReach16, Reach16.toReachD, eq_ofRSt_of_total_zero, lowered, lowered_rec, lowered_wf, lowered_total, add_remove_lowered, leftOne_rec_total | yes |
| lean4/Sixteenth/Reach.lean | 22 | partial | fm/lean/WitnessedDifference/FeedbackRecordReach.lean | DER-144, DER-145, OWE-26 | oneTerm16_wf, wf_of_ofRSt, RecordOn, admit_lowered, reach16_admit_all, reach16_swap, result16_swap | yes |
| lean4/Sixteenth/State.lean | 81 | partial | fm/lean/WitnessedDifference/FeedbackRecordCost.lean | DER-144, DER-145 | T, record, toNDSt, _root_.Seed.Ninth.NDSt.ofRSt, st_addTerm, st_addAssertion, st_remove, st_admit, st_identify, record_addTerm, record_addAssertion, record_remove, record_admit, record_identify, L_addTerm, L_addAssertion, toNDSt_ofRSt, ofRSt_rec, ofRSt_rec_total, ofRSt_wf, empty16_wf, potential_ofRSt, mass_ofRSt, wf_st, wf_rec, mem_of_L, mem_of_M, potential_addTerm, potential_addAssertion, record_total_remove, potential_remove, record_total_admit, potential_admit, record_total_identify, potential_identify, mass_addTerm, total_proj_addAssertion_self, total_proj_remove_self, mass_addAssertion, mass_remove, mass_admit, mass_identify, remove_add9, L_remove_self, L_admit_self, M_addAssertion_self, M_addAssertion_other, M_remove_other, remove_admit_other_st, add_remove_st, record_not_raised_by_addition, _root_.Seed.Seventh.NSt.identify_addTerm, identify_addTerm9, swap16_st, swap16_L, swap16_rec, swap16_swap, swap16_remove, swap16_admit, swap16_addAssertion, swap16_addTerm, swap16_identify, swap16_wf | yes |
| lean4/Sixteenth/Step.lean | 22 | partial | fm/lean/WitnessedDifference/FeedbackRecordCost.lean | DER-144, OWE-35 | ofRSt_addTerm, ofRSt_addAssertion, ofRSt_identify, _root_.Seed.Ninth.Add9.embed, Step9.embed_identify, Step16.nonempty_out, Step16.nonempty, first_change_adds_term16, Step16.swap, _root_.Seed.Ninth.AddReach9.embed, Reach16.nonempty, Reach16.swap, reach16_empty_iff | yes |
| lean4/Sixth.lean | 0 | reference-only | — | — | — | no |
| lean4/Sixth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Sixth/Compare.lean | 13 | absent | — | — | — | yes |
| lean4/Sixth/Cost.lean | 59 | absent | — | — | — | yes |
| lean4/Sixth/Reach.lean | 20 | absent | — | — | — | yes |
| lean4/Sixth/Rename.lean | 8 | absent | — | — | — | yes |
| lean4/Sixth/State.lean | 13 | absent | — | — | — | yes |
| lean4/Sixth/Step.lean | 23 | absent | — | — | — | yes |
| lean4/Tenth.lean | 0 | reference-only | — | — | — | no |
| lean4/Tenth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Tenth/Compare.lean | 16 | partial | — (cited only in the ledger) | — | fewest_changes10, reach10_iff, results_pair10, no_third_rel, split_kinds, split_additions, split_removals, other_rel_not_clear, StepTagged, ReachTagged, oneTerm9_eq_add, tagged_one_nothing, twoEmpty_eq_add, identify_twoEmpty_eq_one, tagged_cost_fails, tagged_extra | yes |
| lean4/Tenth/Rename.lean | 2 | absent | — | — | — | yes |
| lean4/Tenth/State.lean | 12 | partial | fm/lean/WitnessedDifference/IdentificationUndo.lean | DER-146 | LeftOver, Tagged, size, start, twoEmpty, twoEmpty_M, twoEmpty_T, identify_twoEmpty, identify_twoEmpty_M, twoBetween | yes |
| lean4/Tenth/Step.lean | 14 | partial | fm/lean/WitnessedDifference/IdentificationUndo.lean | DER-146, OWE-36 | rename9_refl, Step10, Reach10, Step9.toStep10, Step10.toStep9, leftover_not_assertion, first_change_leftover | yes |
| lean4/Third.lean | 0 | reference-only | — | — | — | no |
| lean4/Third/Answers.lean | 11 | absent | — | — | — | yes |
| lean4/Third/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Third/Contain.lean | 20 | absent | — | — | — | yes |
| lean4/Third/Cost.lean | 28 | partial | fm/lean/Math/WitnessedDifference/AdditiveReachContainment.lean | DER-149 | Reach2.size_eq, fewest_changes2_lower_A, fewest_changes2_lower_B, reach2_addTerms, reach2_addAssertions, reach2_by_additions, reach2_of_contains, fewest_changes2_upper_A, fewest_changes2_upper_B, fewest_changes2_A, fewest_changes2_B, reach2_givenA_contains, reach2_givenB_contains, reach2_givenA_two_terms, reach2_givenB_two_terms, oneTerm_unreachable2_A, oneTerm_unreachable2_B, givenA_to_givenB2, givenB_never_givenA2, lostA_eq_zero_of_reach2, lostB_eq_zero_of_reach2, costA_eq_size_of_reach2, costB_eq_size_of_reach2 | yes |
| lean4/Third/Rename.lean | 8 | partial | fm/lean/Math/WitnessedDifference/AdditiveReachContainment.lean | DER-149 | Step2.rename, Reach2.rename, reach2_antisymm_writing, result2_iff_A, result2_iff_B, fewest_changes2_every_writing_A, fewest_changes2_every_writing_B, reach2_iff_some_writing | yes |
| lean4/Third/Step.lean | 20 | absent | — | — | — | yes |
| lean4/Thirteenth.lean | 0 | reference-only | — | — | — | no |
| lean4/Thirteenth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Thirteenth/Compare.lean | 9 | absent | — | — | — | yes |
| lean4/Thirteenth/Rename.lean | 2 | absent | — | — | — | yes |
| lean4/Thirteenth/State.lean | 13 | absent | — | — | — | yes |
| lean4/Thirteenth/Step.lean | 7 | absent | — | — | — | yes |
| lean4/Twelfth.lean | 0 | reference-only | — | — | — | no |
| lean4/Twelfth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Twelfth/Compare.lean | 8 | partial | — (cited only in the ledger) | — | fewest_changes12, reach12_iff, results_pair12, no_third_rel, no_cross_constraint, recorded_extra, recorded_cost_is_size, toNDSt | yes |
| lean4/Twelfth/Rename.lean | 3 | absent | — | — | — | yes |
| lean4/Twelfth/State.lean | 15 | absent | — | — | — | yes |
| lean4/Twelfth/Step.lean | 15 | partial | fm/lean/WitnessedDifference/IdentificationUndo.lean | DER-146 | Step12, Reach12, Step9.toStep12, Step12.toStep9, first_change_adds_term12, identify_drops_a_term, identify_twoBetween_T, identify_twoBetween_card, twoBetween_card, twoBetween_M00, identify_twoBetween_M00, step9_card, step9_M_of_card_succ | yes |
| lean4/Twentieth.lean | 0 | reference-only | — | — | — | no |
| lean4/Twentieth/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Twentieth/Order.lean | 8 | partial | fm/lean/WitnessedDifference/ObstructionReadings.lean | DER-95 | remove_eq_cleared, cleared_step | yes |
| lean4/Twentyfirst.lean | 0 | reference-only | — | — | — | no |
| lean4/Twentyfirst/Axioms.lean | 0 | do-not-import | — | — | — | no |
| lean4/Twentyfirst/Refusal.lean | 5 | absent | — | — | — | yes |

Claimed as carried, and therefore not listed as omitted: the names in the opened module header, same-name declarations in that module, and source theorems the header says are conjuncts of a carried theorem. `fewest_changes17_lower_A` and `fewest_changes17_lower_B` are carried as `cost_lower_bound_A` and `cost_lower_bound_B`. `givenA_to_oneTerm` is carried as `reach_oneTerm`. `Reach4.mult_le` and `Contains4` are the Contain names counted as carried. `AdditiveReachContainment` also states `reach_size`, `step4_size`, `reach4_size`, and `reach4_no_return`; the source-path citation does not name `Reach2.size_eq`, `Step4.size_eq`, `Reach4.size_eq`, or `Reach4.no_return`, so those four stay omitted. `IdentificationUndo.twoEmpty` is that module's fixture and is not a claim on `Tenth/State.lean`'s `twoEmpty`, which stays omitted. `NDSt`, `size`, and `size9_eq` are the Ninth state names counted as carried. Eighth `costA8_eq` and `reach8_iff_r` are cited as the shape of additivity and are explicitly not carried (`OWE-42`), so every declaration of those two files is omitted.

## Absent files

- lean4/Eighth/Compare.lean
- lean4/Eighth/Rename.lean
- lean4/Eighth/State.lean
- lean4/Eighth/Step.lean
- lean4/Eleventh/Compare.lean
- lean4/Eleventh/Rename.lean
- lean4/Fifteenth/Rename.lean
- lean4/Fifteenth/State.lean
- lean4/Fifteenth/Step.lean
- lean4/Fifth/Answers.lean
- lean4/Fifth/Compare.lean
- lean4/Fifth/Cost.lean
- lean4/Fifth/Reach.lean
- lean4/Fifth/Rename.lean
- lean4/Fifth/State.lean
- lean4/Fifth/Step.lean
- lean4/Fourteenth/Rename.lean
- lean4/Fourteenth/State.lean
- lean4/Fourteenth/Step.lean
- lean4/Fourth/Answers.lean
- lean4/Fourth/Rename.lean
- lean4/Fourth/State.lean
- lean4/Fourth/Step.lean
- lean4/Nineteenth/Partial.lean
- lean4/Ninth/Compare.lean
- lean4/Ninth/Rename.lean
- lean4/Second/Cost.lean
- lean4/Second/Rename.lean
- lean4/Seventh/Compare.lean
- lean4/Seventh/Cost.lean
- lean4/Seventh/Reach.lean
- lean4/Seventh/Rename.lean
- lean4/Seventh/State.lean
- lean4/Seventh/Step.lean
- lean4/Sixth/Compare.lean
- lean4/Sixth/Cost.lean
- lean4/Sixth/Reach.lean
- lean4/Sixth/Rename.lean
- lean4/Sixth/State.lean
- lean4/Sixth/Step.lean
- lean4/Tenth/Rename.lean
- lean4/Third/Answers.lean
- lean4/Third/Contain.lean
- lean4/Third/Step.lean
- lean4/Thirteenth/Compare.lean
- lean4/Thirteenth/Rename.lean
- lean4/Thirteenth/State.lean
- lean4/Thirteenth/Step.lean
- lean4/Twelfth/Rename.lean
- lean4/Twelfth/State.lean
- lean4/Twentyfirst/Refusal.lean

Whole packages with no reconstruction citation: Fifth, Sixth, Seventh, Thirteenth, Nineteenth, and Twentyfirst, apart from their import-only roots and axiom printers. `lean4_core/` was not in this map.

## Toolchain comparison

The legacy Lake package is named `H3V7N5QF` (`lean4/lakefile.toml`), with default targets `H3V7N5QF` and `Second` through `Twentyfirst`, and a direct require of mathlib at rev `0df444a360eaa60ab8c11dca51a86af692955474` (`lean4/lake-manifest.json` records that rev and the inherited mathlib dependencies). The legacy toolchain pin is `leanprover/lean4:v4.33.1`. Omega's root package is named `omega_codex`, its toolchain pin is `leanprover/lean4:v4.33.0`, and its `lakefile.toml` has no Mathlib require; the WitnessedDifference reconstructions opened here are core-only. The pins differ, so the legacy lakefile and toolchain are archive-bytes, not an import into `omega_codex`. Do not import this Mathlib package wholesale. The atlas tree `atlas/archive/000_genesis/004_genesis_ongoing/lean4/` also names package `H3V7N5QF` and requires mathlib, but its toolchain file is `leanprover/lean4:v4.35.0`, so it is not this pin's bytes and was not scored as a reconstruction.

## Assumptions, files not opened, unresolved questions

Assumptions. A path counts only when `lean4/WitnessedDifference` or `dag/derivations` names it. Education notes and the atlas copy do not make a file carried. Brace citations were expanded: `Ninth/{State,Step,Cost,Reach}.lean`, `Eighth/{Cost,Reach}.lean`, `Sixteenth/{State,Step,Cost,Reach,Compare}.lean`, and `Tenth/{Step,State}.lean`. A source declaration is omitted when the opened module does not claim it, including names the header marks "not carried", "not restated", or "not stated separately". A header claim that a source theorem is a conjunct of a carried theorem was counted as carried. Same-name declarations in the opened module were counted as carried. Ids are only ones present in the opened Lean file or the opened derivation note that names that path. Neighbour ids that appear in the same note but are not the reconstruction or the stated gap for that file were left out. Ledger rows that say the statement is not ported still make the named file partial, with every declaration omitted, because the path is cited and the theorems are not reconstructed. `Descent.lean` states `function_descends_iff_fiber_constant` and does not name `lean4/Eleventh/`.

Files not opened in full. Proof bodies were not read and were not copied. Declaration names come from a multiline search, not from elaborating Lean. Root re-exports other than `H3V7N5QF.lean`, `Second.lean`, and `Fifth.lean` were checked by the import-line scan and the zero declaration count, not by reading each file to the end. `Axioms.lean` was read for `H3V7N5QF` and `Eighteenth`; the others match that `#print axioms` shape on the import scan. Absent content files were not opened beyond the declaration search. `lake-manifest.json` was read through the mathlib entry and the start of the inherited packages, not every later package record.

Unresolved. Whether `Reach17.wf`, `Reach17.nonempty`, and `Reach17.names_stay_merged` should count as carried because the header says they follow from the `ReachAll` invariants and are not restated. Whether `NDSt` is carried only by reuse of `PairExcessCost.St`, which is a different seed's carrier. Whether a ledger NONCLAIM citation should be absent instead of partial; this report uses partial, and the deletion blocker is yes either way. No check was run (`lake` and `cargo` were not run), so no axiom census of the Omega modules was regenerated.
