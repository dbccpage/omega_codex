# ANA-666-ONE Claim Ledger

**AuthorityEffect:** None.

The working claims are ONE-SAY-01 through ONE-GRM-09 in [paper.md](paper.md). Status `HOST_CHECKED` means the named Lean theorem elaborated under `leanprover/lean4:v4.33.0` with `-DwarningAsError=true` and an empty axiom list, and the named Rust test passed under `cargo test --offline`. It does not mean the saying has a denotation.

| Claim ID | Statement | Status | Evidence | Unresolved |
| --- | --- | --- | --- | --- |
| `ONE-SAY-01` | `Consequence` has no constructor. An element would yield `False`. | `HOST_CHECKED` | `nothing_follows`; Rust `nothing_follows` | The theorem records the decision. It does not generate it. |
| `ONE-ENC-02` | In the twelve-reading class, each exposed list has length at least 2. Numeral and totality attain 2. | `HOST_CHECKED` | `exposure_at_least`, `exposure_attained`; Rust `exposed` | The two language tables are not diffed against each other. Outside the class the bound is silent. |
| `ONE-FLD-03` | Fieldless inhabitants are equal. The structure transports along `Unit`. | `HOST_CHECKED` | `fieldless_unique`, `fieldless_roundtrip`, `unit_roundtrip` | Uniqueness uses host equality, which the terms refuse as a reading of the saying. |
| `ONE-NUM-04` | Maps to `Nat` are constant, and the constants 0 and 1 differ. | `HOST_CHECKED` | `numerals_not_fixed`; Rust `const_zero`, `const_one` | None inside the host statement. |
| `ONE-IRR-05` | The two constant reports differ. An irreflexive relation has no related pair. | `HOST_CHECKED` | `reports_not_fixed`, `fieldless_no_irrefl_witness` | Does not re-elaborate `mark_no_witnessed`. |
| `ONE-EMP-06` | The fieldless structure is not `Empty`. | `HOST_CHECKED` | `fieldless_not_empty`, `HostMark.presentation_not_empty` | None inside the host statement. |
| `ONE-NXT-07` | Staying and continuing differ as maps. The ledger does not select either. | `HOST_CHECKED` | `continuation_not_fixed`, `fieldless_ledger_still_selects_neither` | The ledger can be edited by hand. |
| `ONE-MRK-08` | Local `Unit` presentation: unique token, no two cases, not `Empty`. | `HOST_CHECKED` | `HostMark.token_unique`, `HostMark.no_two_cases` | Does not import or rebuild Aleph. |
| `ONE-GRM-09` | The grammar list is two words. It is not the numeral reading. | `HOST_CHECKED` | `saying_uses_grammar`; Rust `saying_grammar` | None inside the host statement. |

## Carried external statements

Status `UNCOMPILED_EXTERNAL` means the statement was copied from the Lift. Forget. notes into [paper.md](paper.md), section Carried external statements, and was not elaborated in `lean4/One.lean` or `code/one`. It is not a consequence of the saying. The notes were removed after the copy. Status `FINITE_HOST` means the statement was elaborated for a supplied finite code. The elaboration is not a consequence of the saying, and it is not one of the twelve host readings. Neither note used the keyword `lemma`. Every Lean declaration used the keyword `theorem`. `lemma-shaped` names the equivalence, stability, and factorization steps.

| Claim ID | Statement | Status | Evidence | Unresolved |
| --- | --- | --- | --- | --- |
| `ONE-EXT-00` | The index is the full list. None of it follows from the saying. None of it was elaborated here. | `UNCOMPILED_EXTERNAL` | `paper.md`, ONE-EXT-00 | The sketches may be wrong. This row does not check them. |
| `ONE-EXT-RES` | The model reply states that each of the seven shapes leaves `EMPTY`, that none of those remainders follows from the saying, and that the common remainder is `EMPTY`. | `MODEL_REPLY` | `docs/fugu_one_residue_reply.md`, `finish=stop`, 656 characters | Not a host theorem. The item lists are the model's, not a census. |
| `ONE-EXT-RING` | The prompt's seven obstruction shapes, the review's three formulations and six open problems, the Muse failure table, the four-way split of representation, derivation, prediction, and law, and the five evidence conditions. | `UNCOMPILED_EXTERNAL` | `paper.md`, ONE-EXT-RING; [full original transcript](docs/one_ring_to_rule_them_all.md) | Not a host theorem. Five model responses and the review are retained verbatim as external evidence, not independently checked. The review's empty-Gemini sentence is rejected. No new declaration or authority is admitted. |
| `ONE-EXT-LATER` | On a supplied finite code, every binary demand factors through the code on realized codes if and only if the code is injective. A merge has the indicator of one merged point as a separating demand. Admitting that demand is a further commitment. | `FINITE_HOST` | [`lean4/LaterDemand.lean`](lean4/LaterDemand.lean) `every_binary_demand_factors_iff_injective`. Axioms: `propext`, `Quot.sound`. Counts \((1,0,0,1)\) and \((2,0,0,2)\) share a kernel and differ as values. | Not a consequence of the saying. Not in the twelve-reading census. The saying supplies neither the source nor the demands. |
| `ONE-C01` | An obstruction does not pick a unique repair. `Good`, and a direction of comparison, are extra inputs. Sentence I. | `UNCOMPILED_EXTERNAL` | Sentence I; `initial_*`; `commitment_determines_resolution`; Fugu §5.1 | Not a consequence of the saying. |
| `ONE-C02` | An initial repair for every object is stated to be a left adjoint of the forgetful functor. Sentence A. Distinct from the free-algebra sentence and from the Kan sentence. | `UNCOMPILED_EXTERNAL` | Fugu §3.1 | Not elaborated. |
| `ONE-C03` | Effective-epimorphism descent is the prose biconditional on the kernel pair. The Lean declarations are the collision obstruction and the section sufficiency, which are not that biconditional. Sentence D. | `UNCOMPILED_EXTERNAL` | Fugu §3.2; Gemini Theorem 3 | The three formulations disagree on the codomain. |
| `ONE-C04` | The stable observational relation is stated to be the largest invariant equivalence inside the report kernel. Sentence S. | `UNCOMPILED_EXTERNAL` | Sentence S | Not elaborated. |
| `ONE-C05` | The inclusion of nonempty sets into sets is stated to have no left adjoint. Sentence N. Distinct from the field-to-sets sentence. | `UNCOMPILED_EXTERNAL` | Fugu §5.2 | Not elaborated. |

### Name index

| Name | Shape | Sentence | Status |
| --- | --- | --- | --- |
| `stableCore_sub` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `stableCore_stable` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `stableCore_equiv` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `stableCore_largest` | theorem-shaped | S | `UNCOMPILED_EXTERNAL` |
| `ref_refl` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `ref_symm` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `ref_trans` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `ref_reports` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `ref_stable` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `ref_finer` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `ref_coarsest` | theorem-shaped | S | `UNCOMPILED_EXTERNAL` |
| `stableEq_refl` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `stableEq_symm` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `stableEq_trans` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `stableEq_id` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `stableEq_act` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `stableEq_maximal` | theorem-shaped | S | `UNCOMPILED_EXTERNAL` |
| `refineReport_eq_iff` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `refineReport_act` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `obsEq_congr` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `obsEq_universal` | theorem-shaped | S | `UNCOMPILED_EXTERNAL` |
| `beh_refl` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `beh_symm` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `beh_trans` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `beh_report` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `beh_step` | lemma-shaped | S | `UNCOMPILED_EXTERNAL` |
| `beh_largest` | theorem-shaped | S | `UNCOMPILED_EXTERNAL` |
| `obstruction_refines` | theorem-shaped | D | `UNCOMPILED_EXTERNAL` |
| `no_descent_of_collision` | theorem-shaped | D | `UNCOMPILED_EXTERNAL` |
| `collision_blocks_descent` | theorem-shaped | D | `UNCOMPILED_EXTERNAL` |
| `collision_no_descend` | theorem-shaped | D | `UNCOMPILED_EXTERNAL` |
| `descends_stable` | lemma-shaped | D | `UNCOMPILED_EXTERNAL` |
| `descendBySection_spec` | lemma-shaped | D | `UNCOMPILED_EXTERNAL` |
| `stable_descends_of_section` | theorem-shaped | D | `UNCOMPILED_EXTERNAL` |
| `initial_unique` | theorem-shaped | I | `UNCOMPILED_EXTERNAL` |
| `initial_equal` | theorem-shaped | I | `UNCOMPILED_EXTERNAL` |
| `no_initial_of_empty` | theorem-shaped | I | `UNCOMPILED_EXTERNAL` |
| `vacuous_has_no_canonical` | theorem-shaped | I | `UNCOMPILED_EXTERNAL` |
| `commitment_determines_resolution` | theorem-shaped | I | `UNCOMPILED_EXTERNAL` |
| `galois_lift_forget` | theorem-shaped | G | `UNCOMPILED_EXTERNAL` |
| `report_factors` | lemma-shaped | Q | `UNCOMPILED_EXTERNAL` |
| `op_factors` | lemma-shaped | Q | `UNCOMPILED_EXTERNAL` |
| `factorThrough_unique` | theorem-shaped | Q | `UNCOMPILED_EXTERNAL` |
| `obsQuot_idempotent` | theorem-shaped | Q | `UNCOMPILED_EXTERNAL` |
| `no_universal_evaluator` | theorem-shaped | N | `UNCOMPILED_EXTERNAL` |
| `lawvere_diagonal_obstruction` | theorem-shaped | N | `UNCOMPILED_EXTERNAL` |
| `graph_factorization` | theorem-shaped | N | `UNCOMPILED_EXTERNAL` |
| `no_z2_equivariant_section` | theorem-shaped | N | `UNCOMPILED_EXTERNAL` |
| `rawLift_is_section` | lemma-shaped | N | `UNCOMPILED_EXTERNAL` |
| `no_homomorphic_section_z4_z2` | theorem-shaped | N | `UNCOMPILED_EXTERNAL` |
| `k3_locally_satisfiable` | theorem-shaped | N | `UNCOMPILED_EXTERNAL` |
| `k3_globally_obstructed` | theorem-shaped | N | `UNCOMPILED_EXTERNAL` |
| DeepSeek Theorem A | prose | S | `UNCOMPILED_EXTERNAL` |
| DeepSeek Theorem B | prose | S | `UNCOMPILED_EXTERNAL` |
| DeepSeek Theorem C | prose | A | `UNCOMPILED_EXTERNAL` |
| DeepSeek Theorem D | prose | N | `UNCOMPILED_EXTERNAL` |
| Muse §1.1 | prose | S | `UNCOMPILED_EXTERNAL` |
| Muse §1.2 | prose | S | `UNCOMPILED_EXTERNAL` |
| Muse T1 | prose | D | `UNCOMPILED_EXTERNAL` |
| Muse T2 | prose | S | `UNCOMPILED_EXTERNAL` |
| Muse T3 | prose | Q | `UNCOMPILED_EXTERNAL` |
| Muse T4 | prose | Q | `UNCOMPILED_EXTERNAL` |
| Muse T5 | prose | N | `UNCOMPILED_EXTERNAL` |
| Muse T6 | prose | N | `UNCOMPILED_EXTERNAL` |
| Gemini Theorem 1 | prose | G | `UNCOMPILED_EXTERNAL` |
| Gemini Theorem 2 | prose | Q | `UNCOMPILED_EXTERNAL` |
| Gemini Theorem 3 | prose | D | `UNCOMPILED_EXTERNAL` |
| Gemini Theorem 4 | prose | Q | `UNCOMPILED_EXTERNAL` |
| Gemini counterexample 1 | prose | N | `UNCOMPILED_EXTERNAL` |
| Gemini counterexample 2 | prose | N | `UNCOMPILED_EXTERNAL` |
| Gemini counterexample 3 | prose | N | `UNCOMPILED_EXTERNAL` |
| Gemini counterexample 4 | prose | N | `UNCOMPILED_EXTERNAL` |
| Gemini counterexample 5 | prose | N | `UNCOMPILED_EXTERNAL` |
| Fugu §3.1 | prose | A | `UNCOMPILED_EXTERNAL` |
| Fugu §3.2 | prose | D | `UNCOMPILED_EXTERNAL` |
| Fugu §3.3 | prose | S | `UNCOMPILED_EXTERNAL` |
| Fugu §3.4 | prose | Q | `UNCOMPILED_EXTERNAL` |
| Fugu §3.5 | prose | N | `UNCOMPILED_EXTERNAL` |
| Fugu §5.1 | prose | I | `UNCOMPILED_EXTERNAL` |
| Fugu §5.2 | prose | N | `UNCOMPILED_EXTERNAL` |
| Zorn's Lemma | citation | N | `UNCOMPILED_EXTERNAL` |
| Lambek's lemma | citation | N | `UNCOMPILED_EXTERNAL` |
