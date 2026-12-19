# Canonical Aleph references — 110_fiber_descent_and_observational_obstruction (Slice C, audited PR #1531 head `a209d5c4`; base main `3deaf5d7118b78a2363fbbbf427c6af3741238d1`)

AuthorityEffect: None. GenesisEffect: None. Append-ready snippet for `paper_claim_ledger.md`; manuscript/ledger not overwritten. Full rows: `fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv` (1175 rows).

**Promotion policy (authoritative):** PROMOTED=26 crosswalk rows total (not 0, not 28; see `fm/lean/Aleph/Discovery/ProjectionObstruction/PROMOTION_POLICY.md`); PROMOTED rows in this snippet: 4.

**Correspondence kinds.** `exact`: verified Lean/check ref states the paper claim as stated (no missing hypotheses, not CONDITIONAL). `specialization`: verified ref proves a finite/restricted/diagonal/scalar fragment or the claim under extra hypotheses — the broader paper statement is NOT thereby proved. `conditional`: ASSUMED paper claim with a candidate ref; correspondence holds only modulo the listed missing hypotheses/Terms — candidate is NOT a verified ref. `thematic`: CONJECTURE/BLOCKED/REFUTED-without-countermodel or no candidate; any candidate shown is thematic only. A verified ref is integrated **only** in the `verified_ref` column of exact/specialization rows (incl. REFUTED rows with a kernel-checked countermodel). Status words: PROVED = kernel-checked Lean statement as scoped; CHECKED = finite/executable exact check; ASSUMED = imported/analytic Term, not Lean-proved; CONJECTURE = open, no proof claimed; REFUTED = countermodel/withdrawn as stated; BLOCKED = verification could not be completed (fence/fetch/aggregate), not a mathematical verdict.

Counts (39 paper claims): correspondence exact 14, specialization 12, conditional 0, thematic 13; verified_status PROVED 22, CHECKED 1, CONJECTURE 4, REFUTED 4, BLOCKED 8. (Repair A: C25 downgraded to the crosswalk TSV — historical provenance not re-derived.)

| claim_id | claim (ledger summary, verbatim) | verified | disposition | correspondence | verified_ref (module :: declaration) | candidate_ref_NOT_verified | missing_hypotheses | remaining_obligation |
|---|---|---|---|---|---|---|---|---|
| C01 | O is equal report unequal demand; one pair blocks Factors | PROVED | EXISTING_OWNER | exact | fm/lean/Aleph/0.0.0.0.3.Obstruction.lean :: Aleph.Obstruction.O_blocks_factors [canonical Lean] |  |  |  |
| C02 | Witnessed irreflexive relation need not be O relation | PROVED | DISCHARGED | exact | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.directed_not_obstruction_applied [canonical Lean] |  |  |  |
| C03 | Realized-fiber decode iff fiber constancy | PROVED | DISCHARGED | exact | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.kernelLe_iff_realized_decode [canonical Lean] |  |  |  |
| C04 | Total descended map exists iff fiber law | PROVED | EXISTING_OWNER | exact | fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean :: Aleph.Discovery.FiberDescent.exists_descent_iff_fiber_law [canonical Lean] |  |  | classical choice in construction; quotient/section forms choice-free |
| C05 | Hidden toggle explicit descended map | PROVED | EXISTING_OWNER | exact | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean :: FiberDescentExamples.hiddenToggle_descends_explicit [paper-local Lean (not canonical)] |  |  | paper-local example retained |
| C06 | Quotient endomorphism exists iff fiber law; unique | PROVED | DISCHARGED | exact | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.quotient_descent_iff_and_unique [canonical Lean] |  |  |  |
| C07 | Fiber-law selected map section-independent; projected_comp | PROVED | EXISTING_OWNER | specialization | fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean :: Aleph.Discovery.TransformationDescent.projected_comp [canonical Lean] |  |  | WitnessedDifference section_factorization (Math side) not in Aleph closure; remains read-only |
| C08 | Outer fiber law implies selected composition every inner | PROVED | EXISTING_OWNER | specialization | fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean :: Aleph.Discovery.TransformationDescent.projected_comp [canonical Lean] |  | section law p(i r)=r |  |
| C09 | Selected composition every inner implies fiber law | PROVED | PROMOTED | specialization | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.fiber_law_of_selected_comp_all_inner [canonical Lean] |  | none: no section law/surjectivity/inhabitedness | AbsorbResidue copy becomes duplicate after landing |
| C10 | One inner map insufficient for converse | REFUTED | COUNTERMODEL | exact | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.selected_comp_single_inner_not_enough_T2 [canonical Lean] |  |  |  |
| C11 | Unique on all M iff surjective bare | REFUTED | COUNTERMODEL | specialization | fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean :: Aleph.Discovery.FiberDescent.descent_unique_empty_unit [canonical Lean] |  | fiber law + non-subsingleton codomain |  |
| C12 | Under fiber law unique total descent iff surjective or subsingleton | PROVED | DISCHARGED | specialization | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.descent_unique_applied [canonical Lean] |  | fiber law |  |
| C13 | Unique implies surjective only with fiber law + non-subsingleton | PROVED | DISCHARGED | specialization | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.surjective_of_unique_descent [canonical Lean] |  | fiber law; not Subsingleton M |  |
| C14 | Image uniqueness needs no surjectivity | PROVED | DISCHARGED | exact | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.induced_unique_on_image_applied [canonical Lean] |  |  |  |
| C15 | Four truth tables and six readings standard section | BLOCKED | BLOCKED | thematic |  |  |  | rerun code/test_fiber_descent.py in equipped env |
| C16 | Quarter-turn selected constant/square/not compose | PROVED | EXISTING_OWNER | exact | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean :: FiberDescentExamples.quarterTurn_selected_not_compose [paper-local Lean (not canonical)] |  |  |  |
| C17 | Observational zero not literal equality | PROVED | EXISTING_OWNER | specialization | fm/lean/Aleph/0.2.3.1.4.SixPredicates.lean :: Aleph.Discovery.SixPredicates.observationalZero_of_total [canonical Lean] |  | supplied zero relation Z |  |
| C18 | Escape vs whole-image invariance complementary; no 64-independence | PROVED | EXISTING_OWNER | exact | fm/lean/Aleph/0.2.3.1.4.SixPredicates.lean :: Aleph.Discovery.SixPredicates.literalInvariance_iff_not_escape [canonical Lean] |  |  | independence not claimed |
| C19 | 256 maps 4 sections: fiber law iff descent; all-inner iff fiber law; count 64 | CHECKED | EXISTING_OWNER | exact | :: check_fiber_classifier.py (work_w01) [executable-check (not Lean)] |  |  | 4-section agreement not separately enumerated in w01 checker |
| C20 | Uniqueness controls empty/singleton/missed/surjective counts | BLOCKED | BLOCKED | thematic |  | fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean :: Aleph.Discovery.FiberDescent.descent_unique_empty_unit [canonical Lean] |  | exact map counts (4/2/1) fixture not rerun |
| C21 | Population (3,+-4)/5 descent; rotated populations differ | BLOCKED | BLOCKED | thematic |  |  |  | rerun population_descent |
| C22 | Null line self-orthogonal, no split, no orthogonal section; non-null splits | PROVED | CONDITIONAL | specialization | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean :: FiberDescentExamples.no_orthogonal_null_section [paper-local Lean (not canonical)] |  | Lean form is Int specialization; rational form paper-only | rational-carrier Lean form not built; Wave4 geometry |
| C23 | Integer/rational box -8..8 identities | BLOCKED | BLOCKED | thematic |  |  |  | rerun metric_controls(8) |
| C24 | DeWitt/superspace/gauge-fixing follows | CONJECTURE | OPEN | thematic |  |  | geometric/analytic Terms | open; no claim |
| C25 | regge script absent; 090 cosine row different | BLOCKED | BLOCKED | thematic |  |  |  | historical provenance not re-derived |
| C26 | Four machines stop-bit collisions depth 64 traces | BLOCKED | BLOCKED | thematic |  |  |  | rerun test_stop_bit_machines.py |
| C27 | Stop bit does not factor four dispositions | PROVED | EXISTING_OWNER | specialization | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean :: FiberDescentExamples.stopBit_blocked [paper-local Lean (not canonical)] |  |  | machine dynamics themselves Python-only (C26) |
| C28 | Sufficient report constant on answer classes (old sentence) | REFUTED | COUNTERMODEL | exact | fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean :: Aleph.Discovery.FiberDescent.sufficient_not_constant_within_answer_classes [canonical Lean] |  |  |  |
| C29 | Sufficiency is refinement; minimal sufficiency kernel equality | PROVED | DISCHARGED | specialization | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.kernelLe_iff_refines [canonical Lean] |  |  | minimally_sufficient_iff_kernel_eq owner in FiberDescent |
| C30 | Sufficient report four-machine fixture at least 4 values / 2 bits | PROVED | EXISTING_OWNER | exact | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean :: FiberDescentExamples.four_values_need_more_than_three [paper-local Lean (not canonical)] |  |  | 98-map enumeration fixture not rerun |
| C31 | Two-bit tag and identity sufficient; tag kernel = demand | BLOCKED | BLOCKED | thematic |  | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean :: FiberDescentExamples.encode_factors [paper-local Lean (not canonical)] |  | Python fixture not rerun |
| C32 | Tag is discovery algorithm | CONJECTURE | OPEN | thematic |  |  | search procedure | open; capacity/existence/discoverability separate |
| C33 | Horizon-relative h_n; delayed h2=0 h4=1 | PROVED | CONDITIONAL | specialization | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean :: FiberDescentExamples.delayed_halted_at_four [paper-local Lean (not canonical)] |  |  | Python horizon_stop_bit not rerun |
| C34 | Productive invariant state q tape length n | PROVED | EXISTING_OWNER | exact | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean :: FiberDescentExamples.productive_invariant [paper-local Lean (not canonical)] |  |  | stage record, not Python object |
| C35 | Silent cycle state trace matches, tape differs; state report fails | PROVED | EXISTING_OWNER | specialization | atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/lean4/FiberDescentExamples.lean :: FiberDescentExamples.silent_tape_differs [paper-local Lean (not canonical)] |  | n<>0 |  |
| C36 | J011 receipt mini_unique_tbar_iff footprint | BLOCKED | BLOCKED | thematic |  |  |  | historical only |
| C37 | PO-023 undecidability transport | CONJECTURE | OPEN | thematic |  |  | embedding/preservation/effectivity/horizon | open |
| C38 | Every productivity definition non-enumerable non-halting | CONJECTURE | OPEN | thematic |  |  | not stated | open |
| C39 | QuotientDescent/JointReportStopping/StoppingDisclosure are these theorems | REFUTED | INVALID | thematic |  |  |  |  |

## Owner / genuinely-new theorem rows (not paper claims; preserved from base snippet, not counted above)

| row_id | summary | verified | disposition | correspondence | verified_ref | remaining_obligation |
|---|---|---|---|---|---|---|
| W1-01 | KernelLe iff realized/subtype/recoverable; ambient exact boundary; obstruction iff not KernelLe | PROVED | PROMOTED | exact (new theorem) | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.descent_classifier |  |
| W1-02 | Computable findObstruction extraction sound/complete; iff obstructionIn; cover+none => KernelLe | PROVED | PROMOTED | exact (new theorem) | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.findObstruction_some |  |
| W1-03 | Coarsest admissible refinement of p for d is Joint p d; admissible iff refines Joint | PROVED | PROMOTED | exact (new theorem) | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.admissible_iff_refines_joint |  |
| W1-04 | WitnessExtraction Mistake iff O at sheet report | PROVED | EXISTING_OWNER | exact (new theorem) | fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean :: Aleph.Discovery.FiberDescent.mistake_iff_O (Repair A: declaration lives in the classifier, not WitnessExtraction) |  |

## Unresolved obligations — top list, exact statements (25 non-exact rows, priority order)

Statement = ledger claim summary verbatim; a specialization row is unresolved only for the broader paper statement, its finite fragment is proved/checked as scoped above.

1. **C15** [BLOCKED/BLOCKED/thematic] Four truth tables and six readings standard section Owed: rerun code/test_fiber_descent.py in equipped env.
2. **C20** [BLOCKED/BLOCKED/thematic] Uniqueness controls empty/singleton/missed/surjective counts Owed: exact map counts (4/2/1) fixture not rerun. Countermodel: empty/unit + unrealized Bool boundaries proved.
3. **C21** [BLOCKED/BLOCKED/thematic] Population (3,+-4)/5 descent; rotated populations differ Owed: rerun population_descent.
4. **C23** [BLOCKED/BLOCKED/thematic] Integer/rational box -8..8 identities Owed: rerun metric_controls(8).
5. **C24** [CONJECTURE/OPEN/thematic] DeWitt/superspace/gauge-fixing follows Missing: geometric/analytic Terms. Owed: open; no claim.
6. **C26** [BLOCKED/BLOCKED/thematic] Four machines stop-bit collisions depth 64 traces Owed: rerun test_stop_bit_machines.py.
7. **C31** [BLOCKED/BLOCKED/thematic] Two-bit tag and identity sufficient; tag kernel = demand Owed: Python fixture not rerun. Countermodel: encode/decode roundtrip proved.
8. **C32** [CONJECTURE/OPEN/thematic] Tag is discovery algorithm Missing: search procedure. Owed: open; capacity/existence/discoverability separate.
9. **C36** [BLOCKED/BLOCKED/thematic] J011 receipt mini_unique_tbar_iff footprint Owed: historical only.
10. **C37** [CONJECTURE/OPEN/thematic] PO-023 undecidability transport Missing: embedding/preservation/effectivity/horizon. Owed: open.
11. **C38** [CONJECTURE/OPEN/thematic] Every productivity definition non-enumerable non-halting Missing: not stated. Owed: open.
12. **C07** [PROVED/EXISTING_OWNER/specialization] Fiber-law selected map section-independent; projected_comp Owed: WitnessedDifference section_factorization (Math side) not in Aleph closure; remains read-only.
13. **C08** [PROVED/EXISTING_OWNER/specialization] Outer fiber law implies selected composition every inner Missing: section law p(i r)=r.
14. **C09** [PROVED/PROMOTED/specialization] Selected composition every inner implies fiber law Missing: none: no section law/surjectivity/inhabitedness. Owed: AbsorbResidue copy becomes duplicate after landing.
15. **C11** [REFUTED/COUNTERMODEL/specialization] Unique on all M iff surjective bare Missing: fiber law + non-subsingleton codomain. Countermodel: Empty source Unit codomain.
16. **C12** [PROVED/DISCHARGED/specialization] Under fiber law unique total descent iff surjective or subsingleton Missing: fiber law.
17. **C13** [PROVED/DISCHARGED/specialization] Unique implies surjective only with fiber law + non-subsingleton Missing: fiber law; not Subsingleton M. Countermodel: descent_unique_empty_unit without hypotheses.
18. **C17** [PROVED/EXISTING_OWNER/specialization] Observational zero not literal equality Missing: supplied zero relation Z. Countermodel: toggle model T1.
19. **C22** [PROVED/CONDITIONAL/specialization] Null line self-orthogonal, no split, no orthogonal section; non-null splits Missing: Lean form is Int specialization; rational form paper-only. Owed: rational-carrier Lean form not built; Wave4 geometry.
20. **C27** [PROVED/EXISTING_OWNER/specialization] Stop bit does not factor four dispositions Owed: machine dynamics themselves Python-only (C26). Countermodel: completed/refused + cyclic/productive pairs.
21. **C29** [PROVED/DISCHARGED/specialization] Sufficiency is refinement; minimal sufficiency kernel equality Owed: minimally_sufficient_iff_kernel_eq owner in FiberDescent.
22. **C33** [PROVED/CONDITIONAL/specialization] Horizon-relative h_n; delayed h2=0 h4=1 Owed: Python horizon_stop_bit not rerun.
23. **C35** [PROVED/EXISTING_OWNER/specialization] Silent cycle state trace matches, tape differs; state report fails Missing: n<>0.
24. **C25** [BLOCKED/BLOCKED/thematic] regge script absent; 090 cosine row different Owed: historical provenance not re-derived.
25. **C39** [REFUTED/INVALID/thematic] QuotientDescent/JointReportStopping/StoppingDisclosure are these theorems Countermodel: statement mismatch read in ledger/paper.
