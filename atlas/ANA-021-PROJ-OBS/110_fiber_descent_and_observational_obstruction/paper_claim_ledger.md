<!-- markdownlint-disable MD013 -->

# Claim ledger

AuthorityEffect: None. GenesisEffect: None.

Statuses used here: PROVED, KERNEL_CHECKED, EXECUTABLE_EXACT, FINITE_EXHAUSTIVE, HISTORICAL, CONDITIONAL, EXTERNAL, OPEN, REFUTED.

KERNEL_CHECKED means the named declaration was read and an application in `lean4/FiberDescentExamples.lean` compiled against the existing oleans. It does not mean this note recompiled `fm/lean`. Axiom footprints are those printed for the example theorems. PROVED means the argument is written in `paper.md` and does not depend on an unreplayed receipt.

| ID | Claim | Status | Owner actually read |
| --- | --- | --- | --- |
| C01 | \(O\) is equal report and unequal demand, and one pair blocks `Factors` | KERNEL_CHECKED | `Aleph.Obstruction.O`, `O_blocks_factors`. Footprint of `hiddenLeak_no_descent` and `stopBit_blocked`: none |
| C02 | A witnessed irreflexive relation need not be an \(O\) relation | CONDITIONAL | `directed_not_obstruction_relation` was read in `0.0.0.0.3.Obstruction.lean`. The module is on the compiled import path. This theorem was not applied in the example file, so it is not marked kernel-checked |
| C03 | Realized-fiber decode is fiber constancy | CONDITIONAL | `realized_fiber_decode_iff` was read. Not applied by name in the example file |
| C04 | Total descended map exists iff the fiber law | KERNEL_CHECKED | `exists_descent_iff_fiber_law`, replayed as `hiddenToggle_descent_iff`. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| C05 | Hidden toggle has an explicit descended map | KERNEL_CHECKED | `hiddenToggle_descends_explicit`. Axioms: none. This instance does not use the classical branch of C04 |
| C06 | Quotient endomorphism exists iff the fiber law | CONDITIONAL | `adequate_iff_quotient` and `quotientStep_unique` were read in `0.2.3.1.1.TransformationDescent.lean`. Not applied by name in the example file |
| C07 | A fiber-law transformation has the same selected map at every section, and `projected_comp` gives selected composition | KERNEL_CHECKED | `selected_independent_of_adequate`, `visibleToggle_selected_composes`. Axioms: none. `WitnessedDifference.Descent.section_factorization_iff` and `section_factorization_all_sections` were read and not applied; those two stay CONDITIONAL on the read text. `function_descends_iff_fiber_constant` assumes a section |
| C08 | Fiber law of the outer map implies selected composition for every inner map | KERNEL_CHECKED | `projected_comp`, replayed as `visibleToggle_selected_composes`. Axioms: none |
| C09 | Selected composition for every inner map implies the fiber law | PROVED | Proved in section 3. `composition_all_inner_implies_adequate`. Axioms: none. Not found in the owners read |
| C10 | One inner map is not enough for that converse | REFUTED | \(T_2\) fails the fiber law and satisfies \(S_{T_2^2}=S_{T_2}\circ S_{T_2}\). `hiddenLeak_square_agrees_on_standard_section`. Axioms: none |
| C11 | Uniqueness on all of \(M\) iff surjectivity, with no further hypothesis | REFUTED | `descent_unique_empty_unit`. The old paper 110 sentence is false |
| C12 | Under the fiber law, unique total descent iff surjective or subsingleton codomain | CONDITIONAL | `descent_unique_iff` was read in `0.2.3.1.3.FiberDescent.lean` and was not re-applied as a single invocation. The two boundaries that refute bare surjectivity were replayed: `empty_source_singleton_unique` (axioms: `Quot.sound`) and `unrealized_mark_not_unique` (axioms: none) |
| C13 | Unique implies surjective only with the fiber law and a non-subsingleton codomain | CONDITIONAL | Read off `descent_unique_iff` together with the checked counterexample C11. The positive repair is the subsingleton disjunct of that unread-as-applied biconditional |
| C14 | Image uniqueness does not need surjectivity | CONDITIONAL | `induced_unique_on_image` was read in `0.2.3.1.2.ObservationalAdequacy.lean`. Not applied by name in the example file |
| C15 | Four truth tables and the six readings on the standard section | FINITE_EXHAUSTIVE | `test_truth_tables_and_quarter_turn_composition`, `test_six_predicate_profiles` |
| C16 | \(S_{T_4}=0\), \(S_{T_4^2}(a)=\neg a\), and the selected square is not the square of the selected map | KERNEL_CHECKED | `quarterTurn_selected_constant`, `quarterTurn_square_selected`, `quarterTurn_selected_not_compose`. Axioms: none |
| C17 | Observational zero of the section residual is not literal equality | PROVED | Section 4. \(T_1\) is the witness. The 256-map run also found the residual zero for every map and every section |
| C18 | Escape-somewhere and whole-image invariance are complementary on this section; the six readings are not claimed independent in all 64 combinations | PROVED | Section 4. The independence claim is not made |
| C19 | All 256 self-maps and all 4 sections: fiber law iff a descended Boolean map; sections agree on descent; selected composition for every inner map iff the fiber law. Descent count 64 | FINITE_EXHAUSTIVE | `exhaust_transformations`, executed by `test_enumerate_256_maps_and_four_sections` |
| C20 | Empty source, singleton codomain: unique total descent, report not surjective. Empty source with two marks: four descended maps. Missed Boolean mark: two descended maps. Surjective negation: one | FINITE_EXHAUSTIVE | `uniqueness_controls` |
| C21 | Population of \((3,\pm 4)/5\) agrees and the rotated populations do not | EXECUTABLE_EXACT | `population_descent`. Rotated vectors are \((-7/25,24/25)\) and \((1,0)\). Provenance retained. No quantum hypothesis |
| C22 | \(B((x,y),(1,1))=x-y\), so the null line equals its orthogonal and does not split the rational plane. \(i_0\) recovers \(p_0\). No orthogonal section recovers a nonzero coordinate. The non-null line does split | PROVED | Section 5, by expansion. Integer specialization: `null_form_eq_report`, `no_orthogonal_null_section`, `null_sum_misses_axis`, `axis_splits`, `axis_intersection`. Those example theorems use `propext` |
| C23 | The integer box and the rational box \(-8..8\) match the identities | FINITE_EXHAUSTIVE | `metric_controls(8)`, \(17^2\) vectors. Not a proof for every rational vector; C22 is that proof |
| C24 | DeWitt superspace, gravitational gauge fixing, or physical spacetime follows from C22 | OPEN | Not established. The Regge script is absent |
| C25 | `code/regge_gauge_quotient.py` is absent from the pinned source folder, and paper 090's cosine-law row is a different calculation | HISTORICAL | Disclosure carried from paper 120. The script was not rerun or reconstructed |
| C26 | The four machines realize both stop-bit collisions through depth 64, with the stated traces, cycle witness, and tape bound | EXECUTABLE_EXACT | `test_stop_bit_machines.py`, including the original validation and mutation checks |
| C27 | The stop bit does not factor the four dispositions | KERNEL_CHECKED | Concrete runs: C26. Abstract pair: `stopBit_blocked` via `O_blocks_factors`. The inductive `Disposition` type does not mechanize the machines. No separate computation theorem was added |
| C28 | A sufficient report need not be constant on answer classes | REFUTED | The old paper 130 sentence is the wrong direction. `sufficient_not_constant_within_answer_classes`, replayed as `overrefined_not_kernel` (axioms: `propext`). Python: `sufficient_need_not_match_answer_kernel` and the five-machine identity report |
| C29 | Sufficiency is refinement; minimal sufficiency is kernel equality | CONDITIONAL | `sufficient_iff_refines` and `minimally_sufficient_iff_kernel_eq` were read. They are definitional (`Iff.rfl` and the two inclusions). The compiled direction check is C28 |
| C30 | Every sufficient report of the four-machine fixture has at least four values, hence at least two binary bits | FINITE_EXHAUSTIVE | The \(1+16+81\) enumeration in the retained test. `four_values_need_more_than_three` applies `stop_bit_obstruction` (axioms: `propext`) |
| C31 | The two-bit tag and the identity report are sufficient on the four machines; the two-bit tag has the demand kernel there | EXECUTABLE_EXACT | `test_cross_paper_reports_horizon_and_overrefinement` |
| C32 | The tag is not a discovery algorithm | OPEN | No search procedure is constructed. Capacity, existence, discoverability, acquisition, and verification stay separate |
| C33 | \(h_n\) is horizon-relative. \(h_2(b_{\mathrm{delayed}})=0\) and \(h_4=1\) | EXECUTABLE_EXACT | `horizon_stop_bit`. Lean stage record: `delayed_not_halted_at_two`, `delayed_halted_at_four` (axioms: `propext`) |
| C34 | Productive invariant: state \(q\) and tape length \(n\) at every stage | PROVED | Section 8, induction on the declared transition. `productive_invariant` (axioms: `propext` from `simp`). Depth 64 illustrates it |
| C35 | The silent cycle matches the productive state trace and not the tape growth. A state-trace report fails on that pair | PROVED | Section 8. `silent_invariant`, `silent_tape_differs` (axioms: `propext`). Python: `state_trace_report_fails` at depth 64 |
| C36 | J011 receipt, including `mini_unique_tbar_iff` and footprint `{propext, Quot.sound}` | HISTORICAL | Not re-run. Not an origin/main close. Uniqueness wording not adopted |
| C37 | PO-023 undecidability transport: embedding, transition and predicate preservation, encoding effectivity, horizon representation | OPEN | Not established |
| C38 | A theorem that every productivity definition has non-enumerable non-halting | OPEN | Not stated. C34 and C35 are the declared machines only |
| C39 | `Aleph.QuotientDescent`, `JointReportStopping`, and `StoppingDisclosure` are the fiber, geometry, or stop-bit theorems of this note | REFUTED | The files were read. Their statements are different. `JointReportStopping` had no olean in `.lake/build/lib/lean` and was not imported |
| C40 | An allowed inverse on attained codes need not extend to an allowed total decoder | FINITE_EXHAUSTIVE | Section 3.1. All eight total maps, `test_inverse_is_allowed_on_attained_codes_and_does_not_extend`. Two decoders exist without the allowed class. No Lean declaration |
| C41 | A one-step kernel depends on the preparation, and a time-constant kernel does not give a Markov reported process | PROVED | Section 3.2, \(T_2\) with an independent hidden bit. Exact replay at sampled weights: `test_hidden_leak_kernel_is_the_preparation_and_does_not_compose`. No Lean declaration |
| C42 | A deterministic kernel implies the fiber law | REFUTED | Section 3.2, \(T_2\) with hidden weight \(0\) or \(1\). `test_dirac_kernel_does_not_give_the_fiber_law` |
| C43 | The fiber law gives a deterministic kernel that is independent of the preparation and composes | PROVED | Section 3.2, item 3. Replayed for \(T_1\) and \(T_3\) |

The classical choice in C04 is the off-image and preimage construction inside `exists_descent_iff_fiber_law`. It is not an axiom of the explicit Boolean witness in C05.
