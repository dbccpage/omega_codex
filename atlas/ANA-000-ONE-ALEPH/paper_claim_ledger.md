# ANA-666 — Unified claim ledger

**AuthorityEffect: None.**

The integrated component ledgers (Parts I–III and Parts VI–IX) retain their original claim IDs, status vocabulary, evidence, and unresolved obligations. No historical status is promoted by consolidation.

## Part I: One

Historical source: `paper_claim_ledger.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

### ANA-666-ONE Claim Ledger

**AuthorityEffect:** None.

The working claims are ONE-SAY-01 through ONE-GRM-09 in [paper.md](paper.md). Status `HOST_CHECKED` means the named Lean theorem elaborated under `leanprover/lean4:v4.33.0` with `-DwarningAsError=true` and an empty axiom list, and the named Rust test passed under `cargo test --offline`. Custody downgrade (2026-12-17): the Rust crate `code/one` is not in the current tree (main `a66b2e00`), so every Rust name below is a historical receipt only, not current in-tree evidence; the Lean half is the surviving evidence. It does not mean the saying has a denotation.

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

#### Carried external statements

Status `UNCOMPILED_EXTERNAL` means the statement was copied from the Lift. Forget. notes into [paper.md](paper.md), section Carried external statements, and was not elaborated in `lean4/One.lean` or `code/one`. It is not a consequence of the saying. The notes were removed after the copy. Status `FINITE_HOST` means the statement was elaborated for a supplied finite code. The elaboration is not a consequence of the saying, and it is not one of the twelve host readings. Neither note used the keyword `lemma`. Every Lean declaration used the keyword `theorem`. `lemma-shaped` names the equivalence, stability, and factorization steps.

| Claim ID | Statement | Status | Evidence | Unresolved |
| --- | --- | --- | --- | --- |
| `ONE-EXT-00` | The index is the full list. None of it follows from the saying. None of it was elaborated here. | `UNCOMPILED_EXTERNAL` | `paper.md`, ONE-EXT-00 | The sketches may be wrong. This row does not check them. |
| `ONE-EXT-RES` | The model reply states that each of the seven shapes leaves `EMPTY`, that none of those remainders follows from the saying, and that the common remainder is `EMPTY`. | `MODEL_REPLY` | `docs/fugu_one_residue_reply.md` (historical, not in current tree), `finish=stop`, 656 characters | Not a host theorem. The item lists are the model's, not a census. |
| `ONE-EXT-RING` | The prompt's seven obstruction shapes, the review's three formulations and six open problems, the Muse failure table, the four-way split of representation, derivation, prediction, and law, and the five evidence conditions. | `UNCOMPILED_EXTERNAL` | `paper.md`, ONE-EXT-RING; full original transcript (historical `docs/one_ring_to_rule_them_all.md`, blob `2771226359b478b04dde948fd21dc12a8d2578f6`; not in current tree) | Not a host theorem. Five model responses and the review are retained verbatim as external evidence, not independently checked. The review's empty-Gemini sentence is rejected. No new declaration or authority is admitted. |
| `ONE-EXT-LATER` | On a supplied finite code, every binary demand factors through the code on realized codes if and only if the code is injective. A merge has the indicator of one merged point as a separating demand. Admitting that demand is a further commitment. | `FINITE_HOST` | ``lean4/One/Core.lean`` (historical path `lean4/One/Core.lean`, absent at `HEAD`) `One.Kernel.every_binary_demand_factors_iff_injective` (absorbed from the former standalone `lean4/LaterDemand.lean`; bridge `AlephIR.later_demand_absorbed`). Historical standalone axioms: `propext`, `Quot.sound`. Counts \((1,0,0,1)\) and \((2,0,0,2)\) share a kernel and differ as values. | Not a consequence of the saying. Not in the twelve-reading census. The saying supplies neither the source nor the demands. |
| `ONE-C01` | An obstruction does not pick a unique repair. `Good`, and a direction of comparison, are extra inputs. Sentence I. | `UNCOMPILED_EXTERNAL` | Sentence I; `initial_*`; `commitment_determines_resolution`; Fugu §5.1 | Not a consequence of the saying. |
| `ONE-C02` | An initial repair for every object is stated to be a left adjoint of the forgetful functor. Sentence A. Distinct from the free-algebra sentence and from the Kan sentence. | `UNCOMPILED_EXTERNAL` | Fugu §3.1 | Not elaborated. |
| `ONE-C03` | Effective-epimorphism descent is the prose biconditional on the kernel pair. The Lean declarations are the collision obstruction and the section sufficiency, which are not that biconditional. Sentence D. | `UNCOMPILED_EXTERNAL` | Fugu §3.2; Gemini Theorem 3 | The three formulations disagree on the codomain. |
| `ONE-C04` | The stable observational relation is stated to be the largest invariant equivalence inside the report kernel. Sentence S. | `UNCOMPILED_EXTERNAL` | Sentence S | Not elaborated. |
| `ONE-C05` | The inclusion of nonempty sets into sets is stated to have no left adjoint. Sentence N. Distinct from the field-to-sets sentence. | `UNCOMPILED_EXTERNAL` | Fugu §5.2 | Not elaborated. |

##### Name index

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

## Part II: Aleph

Historical source: `paper_aleph_claim_ledger.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

### ANA-668-ALEPH Claim Ledger

**AuthorityEffect:** None.  
**Scope:** Claims in `paper.md` `v0.0.0.6`. Parent `a8a887c41cb19c5aa84b4ee763b4c85d0dbfa831`. No `lake build` of the library. `OPENED` means the declaration text was read. `PAPER_READING` means a consequence read off a definition in the manuscript. `LOWER_LAYER` means a seat under the Aleph aggregate. `NOTE` means the moved development record. `OPEN` means the alignment register already leaves the row open. `ELABORATED` means the pinned `lean` binary accepted the declaration. `CHECKED` means the finite witness in this pass was executed. It is not a declaration in `fm/lean/Aleph`. Acceptance item 14.3 is not complete.

| Claim ID | Statement | Status | Evidence / Witness | Unresolved Obligation |
| --- | --- | --- | --- | --- |
| `ALEPH-C01` | The Lean layer is `fm/lean/Aleph` with aggregate `fm/lean/Aleph.lean`. Normal forms and IR already have first seats under it, and further layers of both remain to be built. | `OPENED` | Directory census; `Aleph.lean` has no `NormalForms` import; `NormalFormsCore.lean` imports `Aleph.«0.0.0.0.4.Refinement»`; ANA-667, `omega_engine_one_aleph_ir`, `src/alephir` | Lake and Cargo receipts for those seats; the further layers |
| `ALEPH-C02` | Mark presentation is `Unit`; the empty carrier is `Empty`; `presentation_not_empty_carrier`; `no_two_cases`. | `OPENED` | `fm/lean/Aleph/0.0.0.0.0.Mark.lean` | Lake replay and axiom footprint |
| `ALEPH-C03` | `O` is equal report and unequal demand. `O_blocks_factors` rules out `Factors` for that pair. | `OPENED` | `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` | Lake replay. Absence of an `O` pair is not a decoder |
| `ALEPH-C04` | Fiber constancy is equivalent to a decoder on the realized-report quotient. `Factors` asks for a map on all of `R`. | `OPENED` | `realized_fiber_decode_iff` and `demand_descends_to_realized_fibers` for the realized-fiber decoder. `adequate_iff_quotient` is an endomorphism of `Image p`. `factors_empty_report_empty_demand` is the case where a total decoder exists (`Factors` on `Empty → Empty` and `¬ Nonempty Empty`). The separation is `fiberConstant_not_factors_empty_demand`. The FiberWidth boundary is `factors_iff_recoverable_and_nonempty_of_nonempty_report` | The double-negation reading of `¬ O` is `PAPER_READING`, not a named theorem |
| `ALEPH-C05` | `Joint` retains both coordinates. `joint_least` is separation on the source under the two decoder equations. | `OPENED` | `fm/lean/Aleph/0.0.0.0.4.Refinement.lean`; `joint_has_no_own_obstruction` | The file defines no preorder |
| `ALEPH-C06` | Minimum report width is 2 for one edge between distinct endpoints and 3 for the five-cycle. Task, class, and cost are the edge relation, maps into `Fin k`, and `k`. | `OPENED` | `fm/lean/Aleph/0.2.1.3.0.FiniteReportWidth.lean` | Lake replay. Width is a label count |
| `ALEPH-C07` | A map commuting with report and demand transports `O` on its image. A `Bool`/`Unit` fixture keeps an obstruction off that image. | `OPENED` | `fm/lean/Aleph/0.2.3.3.0.RestrictionTransport.lean` | Not a sheaf |
| `ALEPH-C08` | Through depth `d ≤ T`, the unit-action trajectory report blocks the first-bit demand. Depth `T + 1` has a separating strategy in Ch04. | `OPENED` | `fm/lean/Aleph/0.3.6.0.0.HorizonCertificates.lean`, importing `GenesisAtlas.Ch04_HorizonAndEndogenous` | Ch04 was not rebuilt |
| `ALEPH-C09` | On the three-edge integer cycle, `IsExact g ↔ period g = 0`. | `OPENED` | `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean` | The file states no H¹ class. Exactness for longer cycles stays open in the note |
| `ALEPH-C10` | `[10, 9]` and `[10, 2]` are an `O` witness for `maxL` and one deletion. The two-deletion pair is a different pair. | `LOWER_LAYER` | `fm/lean/NormalForms/NormalFormsCore.lean` | Outside the Aleph aggregate. No Lake replay. Other normal-form theorems in that file were not reviewed |
| `ALEPH-C11` | K1 with K7, as written, is list equality. K7 is `x = y` as host lists. Symmetry, transitivity, and distinctiveness have separate countermodels. | `NOTE` | `docs/aleph_developed.md` §2; archived witness `docs/archive/archive_aleph/src-20261213-015-wit-aleph-canonical.lean` | Not in `fm/lean/Aleph`. Witness not typechecked here |
| `ALEPH-C12` | `OWE-05`, `Q-01`–`Q-07`, MSS-N depth `D = 0`, and `GCA-C8-06` stay open. The register's refuted and `NOT_PORTED` rows stay as registered. | `OPEN` | `CANONICAL_ALEPH_ALIGNMENT.md` | Alignment gate not run. No row promoted |
| `ALEPH-C13` | One-step `Adequate` is definitionally `FiberConstant` of `p ∘ t`. The loop sum of `twistedOneCochain` is the integer 1, and that cochain is not exact. | `ELABORATED` | `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean` `adequate_iff_fiberConstant`; `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean` `twisted_period_is_one` | The integer is not shown to be, or not to be, an `H¹` class. `Stable`, total `Factors`, the six predicates, and ANA-110 `H¹` stay separate |
| `ALEPH-C14` | Observational equivalence of finite families agrees with equality of constructive closures for every pair if and only if \(\mathrm{cl}_\Omega(A)=\{r:r\preceq_D A\}\) for every finite \(A\). On \(\mathbb N_0^3\), with constructors \(0,1,+,\odot\), \(U=\{100,010,001\}\) and \(V=\{200,020,002\}\) share both readout kernels, while \(010\in S(U)\) and \(010\notin S(V)\). From \(\{110,101\}\), multiplication builds \(100\), which those two tests do not recover. | `CHECKED` | [docs/observation_construction.py](code/observation_construction.py) with tests split into [docs/test_observation_construction.py](code/tests/test_observation_construction.py) (final repair 2026-12-17: the six `test_*` functions were concatenated into the module with a mid-file `__future__` import and self-import, so it did not parse as committed; implementation/tests now separate, misplaced imports removed, three degenerate tests added; `py_compile` exit 0, 9/9 pass run directly, pytest not installed in the checking environment). Capped certificate for \(010\notin S(V)\): 9 triples in a 12-state box. Box counts \(55,125,35\) for \(W,U,V\). | Not a declaration in `fm/lean/Aleph`. No `lake build`. The general biconditional is the comparison of \(A\) with \(A\cup\{r\}\) in the manuscript. The \(128\)-family regression does not quantify over every input in \(\mathbb N_0^3\). `factors_iff_recoverable_and_nonempty_of_nonempty_report` is not restated. No characteristic-wide canonicality dichotomy. Subtraction is outside the cap. |

#### Related research (no claim promotion)

The [joint ONE / Aleph / two-rule experiment](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/RESEARCH_CONTRACT.md) reuses C03–C05 and C14 to distinguish information loss, recovery, and constructive repair. The existence and licensing of a successful extension remain open; no new theorem or check receipt is entered here.

## Part III: Aleph IR

Historical source: `paper_aleph_ir_claim_ledger.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

### ANA-667-ALEPH-IR Claim Ledger

**AuthorityEffect:** None.  
**Disposition:** SLICE 0.  
**Scope:** Claims aligned to [paper.md](paper.md#part-iii-aleph-ir) (*When must Aleph remember a distinction? — Aleph IR research plan and decisions B1–B6*) and supporting files in `docs/`.

| Claim ID | Statement | Status | Evidence / Witness | Unresolved Obligation |
| --- | --- | --- | --- | --- |
| `AIR-C01` | Five-state module-path boundary witness: `[A, "B.C"]` and `[A, B, C]` flatten to `A.B.C` yet yield distinct `parent` outputs (`A` vs `A.B`); agreement of `flatten` through three parents is equality on these five paths. | `FINITELY CHECKED` | [lean4/ComponentBoundary.lean](lean4/One/1.3.ComponentBoundary.lean) on Lean 4.33.0; `src/alephir` crate `aleph-ir` (`cargo test --offline`, 3 passed); `omega_engine_one_aleph_ir/tests/test_component_boundary.py` (3 tests OK). `stableBit_iff_eq`, `sole_flatten_collision`, `flatten_collision`, `parent_separates`, `parent_displays`, and `display_hit` depend on no axioms. `flatten_lands` depends on `propext`. | A real Lean module resolver is still unchecked: quoted components in imports, package identity, search paths, and ambiguous imports. |
| `AIR-C02` | Fixed-terms coarsest stable quotient theorem: for carrier $X$, observation $O$, and total deterministic operations $G$, $x \sim y \iff \forall w \in G^*, O(w(x)) = O(w(y))$ is the unique coarsest stable equivalence preserving $O$, and finite splitting makes at most $\lvert X \rvert - \lvert X / \ker O \rvert$ strict block increases. | `PAPER_PROOF` + formalized by reference | [paper.md](paper.md#part-iii-aleph-ir); computable bound and decided relation owned by `fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean` (`finite_refinement_bound`) and ANA-051 `PFP016FutureFaithfulness.lean` (`sameFuture_joint`, `mergeable_iff`) — cross-referenced, not copied | State explicit partiality/frontier terms separately; do not duplicate the owners here. |
| `AIR-C03` | Architecture and wire contract decisions B1–B6 (refiner schema v1 with hash-linked unsigned `EpochReceipt`, prospective B3 threshold hypotheses, `omega_codex` root Lean 4.33.0 shard targets). Production Rust is `src/alephir`, package `aleph-ir`. The application remains `omega_engine_one_aleph_ir`. | `DESIGN_DECISION` | [paper.md](paper.md#part-iii-aleph-ir) | The separate `fm/aleph_refiner` proposal is not the location in use. Schema v1, the MDL scorer, and the six-target shard are not implemented. |
| `AIR-C04` | General Q16 integer MDL proxy scorer $L_\lambda$ at $\lambda = 0$ always minimizes at the coarsest stable quotient. | `CONJECTURED` | [paper.md](paper.md#part-iii-aleph-ir) | Unavailable as an implementation assumption; requires narrower hypotheses (no soft exceptions, fixed alphabet/aux cost, monotonicity proof). |
| `AIR-C05` | Historical pilot and baseline census counts (`docs/aleph_ir_notes.md#source-ir-0` (historical; not in current tree): 32 Aleph + 7 Math files, 2,415 declarations, 29 candidate pairs; supplied baseline: 654 systems and 7,425 assertions; reference tree count: 190,791 tracked Math paths). | `SOURCE_REPORTED` | [paper.md](paper.md#part-iii-aleph-ir), [paper.md](paper.md#part-iii-aleph-ir), `docs/aleph_ir_notes.md#source-ir-0` (historical; not in current tree) | Independently replay CP2–CP4, LLR, and exact node-to-shard manifest counts; tree counts do not supply training-node denominators. |
| `AIR-C06` | Lawful-selection counterexamples (Experiment D): `{p}, {p,q}, {q}` yields two incomparable coarsenings, and `{p,q}, {q,r}, {r,p}` is pairwise consistent with empty triple intersection, distinguishing lawful selection from deterministic continuation equivalence. | `PAPER_PROOF` | [paper.md](paper.md#part-iii-aleph-ir) | Formalize counterexample pair in `lean4/` / executable tests if Experiment D is executed. |
| `AIR-C07` | Repaired import parse and the Aleph source inventory at `079cb43ad88`: `import all Foo` stores `Foo` with modifier `all`; non-Lean origin lines leave the Lean graph; a line that begins as an import and does not finish as modules adds one anomaly and no target. Aleph, module root `fm/lean`: 920 files, 1108 resolved edges, 403 external, 17 non-Lean origin, 536 complete `dep-fp/v1` certificates. The six certificates added since the pre-repair count of 530 are the prose line `import wiring is not yet verified (see RECEIPT lake fence).` in `0.8.6.0.0.ProposalFidelityCore.lean` and its five importers. External text walk: 127 files, 218 `import all` lines, no bare target `all`. | `MEASURED` | [paper.md](paper.md#part-iii-aleph-ir) section `Source inventory at 079cb43`, AIR-C07. Uncommitted `omega_engine_one_aleph_ir/aleph_ir/inventory.py`. Inventory unit tests passed inside a 145-test run. | External union graph not rebuilt. Block comments are not skipped. Prose that begins with `import` can still raise an anomaly. The 99 `AlephExternal` files were not edited and their package identity is undecided. `compile_status` is `not_attempted`. |
| `AIR-C08` | Smallest complete source closures on the repaired parser. Rank by closure size, then direct edges, then path. Aleph minimum is `0.0.0.0.0.Mark.lean` (size 1, digest `100736afae05a6db5e5a4e7af7c5f6f4da1ceb2d0373f0a2e2e358c3510856d3`). Aleph minimum with an edge is `0.0.0.0.1.Relation.lean` importing that file (digest `f9f7789b7be482164de282f67e73c2a70a58d732d9aede41206d982bd31d5957`). bignum minimum is `Bignum/BitVec/Basic.lean` (digest `9d85d3a446171f42ccafdd3114860fcd8ebbb178a35fccdcb33901a1fe3b0c11`). bignum minimum with an edge is `Bignum/BitVec/Lemmas.lean` with `public import Bignum.BitVec.Basic` (digest `c8284472db051b059e258c34790bf9905fda7123db2068c861b2a3edb1dd69cd`). Recomputation from stored source hashes matched all four. bignum keeps 16 certificates and one outside edge, `Batteries.Data.Nat` from `Bignum/Memory/Lemmas.lean`. | `MEASURED` | [paper.md](paper.md#part-iii-aleph-ir) section `Source inventory at 079cb43`, AIR-C08. | Size 1 is not a dependency witness. Elaboration of the four files is `AIR-C09`. Detect and verify were not run. Not a compression of External or Math. The `Aleph.AlephExternal` filter removed 0 certificates and does not decide that package name. |
| `AIR-C09` | The four files of the two size-2 closures elaborate on Lean 4.33.0, commit `d8b18978322de05a8f3dba51ef03cf5461676c17`. Each `lean -o` exit code was 0. A second run loaded `Mark.olean` for Relation and `Basic.olean` for Lemmas, with the dependency source absent, and both exited 0. The seven theorems printed from `0.0.0.0.0.Mark.lean` and twenty-three Relation theorems depend on no axioms. `Aleph.Relation.finite_nested_attains_infCriterion` and four bignum theorems depend on `propext`, `Classical.choice`, and `Quot.sound`. No printed declaration uses an axiom outside that set. The four sources contain no `sorry`, `admit`, or `axiom`. | `FINITELY CHECKED` | [paper.md](paper.md#part-iii-aleph-ir) section `Source inventory at 079cb43`, AIR-C09. `.olean` SHA-256 values are in that section. Files were written outside the repository. | The other Aleph, bignum, External, and Math files were not elaborated. `aleph_ir.detect` and `aleph_ir.verify` were not run. The inventory `compile_status` column still says `not_attempted`. Not a compression. |

#### Related research (no claim promotion)

The [joint ONE / Aleph / two-rule experiment](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/RESEARCH_CONTRACT.md) reuses AIR-C01 as its continuation gate. This adds no resolver coverage, Lean receipt, or IR equivalence claim.

## Cross-system integration (2026-12-16)

| Claim ID | Statement | Status | Evidence | Unresolved |
| --- | --- | --- | --- | --- |
| SG-AIR-01 | A partial step that refuses on one state and succeeds on another separates their IR-3 futures. Equal current reports then give an IR-1 decoder obstruction. | ELABORATED (Lean 4.33.0, integrated build 2026-12-17; formerly 4.35.0 only) | `AlephIR.SymbolGame.refusal_blocks_merge`, `refusal_blocks_decoder`; axiom-free in `One.lean` census | — |
| SG-AIR-02 | Typed partial section descent refuses exactly outside the section image. | ELABORATED (Lean 4.33.0, integrated build 2026-12-17; formerly 4.35.0 only) | `AlephIR.SymbolGame.PartialSection.refuses_iff`; axiom-free in `One.lean` census | Bind concrete cross-package carriers |
| SG-AIR-03 | The Symbol Game's 182 original grammar examples retain their expected answers under an explicit bounded recognizer. | CHECKED (Lean 4.33.0 replay 2026-12-18, source sha256 8aed499b…061; also 4.35.0) | `SymbolGame.Grammar.cases`, `mismatches`, guards in `GrammarRewriting.lean` | Completeness and a sufficient fuel bound for all inputs |


## Part IV. Recovery and repair

**Question.** What survives the consolidation of the [source experiment](https://github.com/dbccpage/omega_codex/tree/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph)?

**Terms.** G1 separates capacity and permission, G2 separates answers and generation, and G3 protects future observations.

**Result.** [Part IV](paper.md#part-iv-recovery-construction-and-stable-use) retains the source claim identifiers. R02 refutes support membership alone. Q09 refutes transitivity of projected edges. Q10 refutes an implication from lawful levels to EK. T03 covers five paths only.

**Evidence.** The [entry point](lean4/One.lean) requests dependencies for all 74 source theorem counterparts. Independent arithmetic checks matched both extension sequences through eight and all 25 path pairs for three readouts.

**Limit.** The combined Lean build is verified on a local mirror (2026-12-17, DA-10); repo CI replay is separate. Q13, the T01 bound and T02 classification remain open. The archived model discussion supplies no empirical or general impossibility result.

| Claim ID | Statement (pointer only; proof/counterexample in paper Part IV) | Status | Evidence | Unresolved |
| --- | --- | --- | --- | --- |
| R02 | Support membership alone does not suffice for constructibility. | REFUTED (counterexample) | paper.md Part IV, R02 | — |
| Q09 | Projected edges need not be transitive; reachability, not one-step comparison, orders classes. | REFUTED (counterexample) | paper.md Part IV, Q09; `lean4/One/Aleph.lean` | — |
| Q10 | A nontrivial kernel does not obstruct EK; lawful naming does not imply EK. | REFUTED (counterexamples) | paper.md Part IV, Q10 | — |
| T03 | Five component paths: four displays, parent/length/last-component each force equality. | CHECKED (fixture) | `lean4/ComponentBoundary.lean` | No resolver claim |
| Q13 | Unrestricted co-Kleisli closure. | OPEN | paper.md Part IV, Q13 | Exponential linearity |
| T01 | Explicit bounds on legal representatives. | OPEN | paper.md Part IV | Bound owed |
| T02 | Exhaustive ambient-size classification. | OPEN | paper.md Part IV | Classification owed |

## Differential audit (2026-12-17)

| Claim ID | Statement | Status | Evidence | Unresolved |
| --- | --- | --- | --- | --- |
| DA-01 | Finite-family joint law incl. heterogeneous demands with computed joint codomain (no Nat encoding, no universe bump): `mergeable_family`, `mergeable_family_empty` (empty = constant-demand kernel, not total), `mergeable_hetFamily`, `mergeable_hetFamily_cons`; unconditional greatest stable kernel via label-augmented `futureReport`: `exists_coarsestWitness`, `mergeable_greatest`, `mergeable_trans`; final repair adds `futureReport_greatest_five` (equivalence / observation kernel / stability / enabledness+costs / contains all stable refinements; greatest is the future-profile kernel, not an intersection closure over candidate equivalences, and not the DA-07 maximal-separating poset) and degenerate cases (`empty_word_profile`, `disabled_profile`, `zero_costs_wordCost`, `empty_alphabet_futureReport_eq_iff`, `all_disabled_futureReport_eq_iff`, `constant_obs_all_disabled_mergeable`). | PROVED (4.33.0, integrated) | `lean4/One/Future.lean` (`One.Future`, canonical owner; fm Pfp/ObservationalAdequacy correspondence shape-level, §12) | fm/lean Pfp owner aliasing if it becomes a package dependency (local copies shaped to survive aliasing) |
| DA-02 | Shortest separating word: `extractSep_sound`, `extractSep_minimal`, `extractSep_complete`, `extractSep_none_iff_horizon`; three quantities distinct and sharp on countdown at d=m−1: `countdown_three_quantities`, `countdown_refineReport_strict_step`, `strict_chain_not_distinguishing_length`. Uniform bound d=m−classCount is the fm owner's counting argument, cited not reproved. | PROVED (4.33.0, integrated) | `lean4/One/Future.lean` | Exponential search; owner bound not reproved here |
| DA-03 | Five decoding levels distinct: kernel inclusion, realized-image, total, admitted, reconstruction/lift. Factorization determines a decoder exactly on the realized image; off-image freedom is codomain-dependent, so a total decoder is unique iff report surjective or answer type subsingleton (Unit→Bool/Unit counterexample to unconditional off-image non-uniqueness). Admitted-at-identity = paid: `admitted_id_iff_paid` (axiom-free). | PROVED (4.33.0) + paper qualification | `lean4/One/Future.lean` `total_unique_on_image`, `total_not_unique_off_image`, `total_not_admitted`, `admitted_not_unique`, `admitted_id_iff_paid`; paper.md ALEPH-C04/D01 | Closed 2026-12-18: One.Future.total_unique_iff_surjective_or_subsingleton + controls |
| DA-04 | RREF: shape admits ragged matrices; six separations (well-formed/shape/row-equivalence/uniqueness/algorithm/verification) under one contract `cert_iff_contract`; `verifyRREF_sound` (acceptance ⇒ WF+shape, not row-equivalence, not uniqueness); gemini N1 module has 17 elaboration errors on 4.33.0; certificate ≠ algorithm (`rref_algorithm_to_cert`, `rref_certs_to_algorithm` via choice). Final repair: truncated row-space invariant proved (`spanW_rowEquivalent`, `rowStep_length_ge` both directions — paths between width endpoints never dip below width, however ragged above it); uniqueness reduced to exact pure-shape obligation `RREFUniquenessObligation` via `rref_uniqueness_of_obligation`. Soundness (`verifyRREF_sound`) / completeness (`RREFCheckerComplete`, unproved) / existence (`RREFExistence`, unproved) / uniqueness (obligation open) / production (Python `_rref`, not verified against contract) kept separate. | REFUTED/PROVED + invariant PROVED (4.33.0, integrated) | `NormalFormCountermodels.lean` (`One.DifferentialAudit`) §D1c | `RREFUniquenessObligation` shape lemma; checker completeness; certificate existence |
| DA-05 | Saturation clipping min(t,0·t)=0, all tops incl. t=0; boundary targets uncertifiable; owner transport `cap_eq_min_succ`, `clip_not_injective_at_top`. | PROVED (4.33.0, integrated) | NormalFormCountermodels.lean | Negative-cert completeness |
| DA-06 | Unary noPair does not establish four-mechanism independence; apartness axioms independent (finite models, owner predicates `One.Kernel.Irrefl/Symm`). | REFUTED/PROVED | NormalFormCountermodels.lean | Per-mechanism models |
| DA-07 | Maximal separating equivalences need not have a greatest: both maximal, incomparable, no common upper bound (`sepA_isMaximal`, `sepB_isMaximal`, `sep_no_common_upper_bound`, `maximal_vs_greatest_contract`); 3 elements suffice; convention is part of the statement (`eq_greatest_opposite_order`). | REFUTED/PROVED (4.33.0, integrated) | NormalFormCountermodels.lean | — |
| DA-08 | Colliding writing ≠ identification; typed erasure residual forgets erased relation; unrestricted reachability collapses (`unrestricted_reach_iff`), persistence bought by refusal, weakest such restriction characterized (`weakest_restriction`, `persistenceStep_maximal`, both clauses necessary); `refusedReach_carries_apart`. Owners used (`One.Kernel.*`, `Aleph.Chains.Path`, `Aleph.Capacity.LawfulLift`); fm `CarryingMapObstruction` is statement-level transport only (different Lake project). Collapse/persistence atom vs future-profile endpoint readouts (`One.Future` §10/§12) are separate layers; no Genesis promotion (AuthorityEffect/Genesis: None). | PROVED (4.33.0, integrated) | `RepairBoundaries.lean`, 23 `#guard` controls | fm transport not imported; maximality scoped to legal WF states + two stated clauses |
| DA-09 | Zero budget = pending ≠ exhaustion; exhaustion algebra-relative; refusal ≠ exhaustion; receipt never authority (`receipt_never_authority`, axiom-free). | PROVED (4.33.0, integrated) | RepairBoundaries.lean | — |
| DA-10 | Historical replay receipt is not authority for current source; `experiments/alephir` absent on main `a66b2e00` (pinned historical ref: PR #1499 head `5434b4cd`). Superseded in part 2026-12-17: fresh pinned combined build on local mirror; final-repair receipt 2026-12-17 supersedes: `lake build One` exit 0 at 4.33.0 (12 linter warnings, 11 in `One/Future.lean`), 139 axiom principals in `One.lean` ⊆ {propext, Classical.choice, Quot.sound}, no sorryAx, stale `kernel_agreement` principal repaired to `kernel_retains_no_obstruction`; SG-AIR-01/02 thereby replayed at 4.33.0. Not pushed by the repair pass. | VERIFIED (local mirror); historical receipt still downgraded | DIFFERENTIAL_AUDIT.md; README.md Checks | Repo CI replay; SG-AIR-03 (ANA-051) pinned replay; pr-fast stale-path failure pre-existing, unrelated |
| DA-11 | Normal-form audit decisions (BQNF…MFNF; B rejected, C deferred) survive only in the historical Aleph.md at `5434b4cd`; no current-tree owner. | HISTORICAL (downgraded) | DIFFERENTIAL_AUDIT.md §A | Adopt into target docs or retire explicitly |
| DA-12 | No greatest safe quotient for a bare prohibition; no equivariant representative — now rehomed and proved in-tree: `One.DifferentialAudit.no_largest`, `no_natural_representative`, plus owner-used `kernel_retains_no_obstruction` (Retains/Refines are `FiberConstant` abbrevs in `One.Core`; agreement definitional, not reproved as a wrapper). Fixed-table largest stable quotient is a different demand and stands (`mergeable_greatest`). | PROVED (4.33.0, integrated) | `RepairBoundaries.lean` | Historical PFP016Audit owner absent on main; statements re-proved, not imported |


## Closure census (2026-12-18, HEAD c51b680f)

Source identity verified byte-for-byte against HEAD blobs; base `a66b2e00`.
Fresh pinned Lean 4.33.0 `lake build One` exit 0. The original
"135 new theorems" claim was off by one (comment-line grep artifact):
audit stage 134 theorems; HEAD modules Future/RepairBoundaries/
NormalFormCountermodels contain 344 theorems / 481 declarations, of which
343 theorems / 480 declarations are introduced vs base (106 defs, 12
structures, 12 inductives, 7 abbrevs; aliases are only the 7 abbrevs).
133 FutureKernel declarations relocated into `One.Future`; the orphan
`One/DifferentialAudit/FutureKernel.lean` still exists at HEAD unimported
and deletion is owed (connector cannot delete). 139 axiom principals in
`One.lean` verified. Full axiom audit of all 343 introduced theorems:
94 axiom-free, 114 depend on Classical.choice, sorryAx 0, no other axioms.
Decoder uniqueness closed: `One.Future.total_unique_iff_surjective_or_subsingleton`.
Adversarial controls in `One/DifferentialAudit/RegressionControls.lean`
(27 theorems, 21 guards) + `docs/test_regression_controls.py` (6/6).
Receipt-vs-authority remains convention, not typed: claimed-effect receipts
construct; no gate rejects them. RREF soundness/completeness/existence/
uniqueness/production remain separate; uniqueness conditional on
`RREFUniquenessObligation`. SG-AIR-03 replayed CHECKED at 4.33.0
(182/0). Oracle custody tombstone in change log; key treated exposed,
rotation owner's call. NF provenance DA-11 adopted historical (BQNF–MFNF,
B rejected, C deferred; no promotion). fm/lean local copies are
shape-verbatim, non-importable zero-dependency boundary; aliasing owed if
fm becomes a dependency, statement similarity is not definitional equality.

## Part V-B: IR Ledger & Counterexample Regression (2026-12-19)

**AuthorityEffect:** None.  
**Sources** · [IR review](../ANA-300-TFQM/docs/ir/review.md) and [condensed record](../ANA-300-TFQM/docs/ir/review.md#condensed-research-record).
**Lean 4.33.0 integration:** [lean4/One/3.3.IrLedgerCore.lean](lean4/One/3.3.IrLedgerCore.lean) (`One.IrLedger`), [lean4/One/3.4.IrLedgerCounterexamples.lean](lean4/One/3.4.IrLedgerCounterexamples.lean) (`One.IrLedgerCounterexamples`), and [lean4/One.lean](lean4/One.lean). Build receipt: `lake build One` exit 0 (43 jobs), `lake env lean -DwarningAsError=true` exit 0 on both new modules, 56 new `#print axioms` principals in `One.lean` all ⊆ `{propext, Classical.choice, Quot.sound}` (`sorryAx` 0, custom axioms 0).

| Claim ID | Statement | Status | Novelty | Evidence / Lean Declaration | Unresolved |
| --- | --- | --- | --- | --- | --- |
| `IRL-M01` | Local record multisets do not determine cross-record incidence | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Foundation.local_records_do_not_determine_incidence` | Conditional on no shared carrier |
| `IRL-M02` | Explicit binary port gluing suffices to witness finite chain steps | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Foundation.gluing_represents_finite_chain` | — |
| `IRL-M03` | Orientation separates traversal `L+` from comparison `L-` | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Foundation.orientation_forget_obstruction`, `forget_orientation_equal` | Two-record level |
| `IRL-M04` | Independent polarity unnecessary for the two-record experiment | `PAPER_PROOF` | ESTABLISHED | `review.md` §2 (`M04`) | Arity ≥ 3 not covered |
| `IRL-M05` | Strict `Nat`-measure decreasing contraction terminates | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Foundation.contraction_terminates_of_measure` | Concrete graph contraction instantiation separate |
| `IRL-M06` | Terminating locally confluent contraction has unique normal forms (Newman) | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Foundation.newman_confluent`, `unique_normal_form_of_confluent` | Iso-class graph instantiation separate |
| `IRL-M07` | Subdivision-invariant `F : P → Y` (arbitrary `Y`) cannot recover raw length ratios `n/m` | `PAPER_PROOF` | ESTABLISHED | `review.md` §2 (`M07`); `ir_discussion_v001.md` Part 1 | Preserved invariant ratios (`β, R`) excluded from no-go |
| `IRL-M08` | Blocking alone does not force arithmetic (overlaps `IRL-E01`) | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedgerCounterexamples.c04_boolean_blocking_quotient` | — |
| `IRL-M09` | Cycle-rank survival: `β₁(J_k(A,B)) = k - 1` (`k ≥ 1`, incl. parallel edges) | `PAPER_PROOF` | ESTABLISHED | `review.md` §2 (`M09`) | Exogenous cross-gluings; fails at `k = 0` |
| `IRL-M10` | Reversal-count invariance `R(P)` (`R(L+)=0`, `R(L-)=2`) | `PAPER_PROOF` | ESTABLISHED | `review.md` §2 (`M10`) | Not a complete invariant |
| `IRL-M11` | Ratios require coupled refinement + compositional comparison closure | `PAPER_PROOF` | ESTABLISHED | `review.md` §2 (`M11`) | Capabilities absent from primitive |
| `IRL-E01` | Blocking admits a finite Boolean quotient (`Bool, \|\|`) | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedgerCounterexamples.c04_boolean_blocking_quotient` | Duplicates `IRL-M08` |
| `IRL-E01b` | Coherent blocking `B_coh` minimally requires 2 parallel coherent gluings (1 role-reversing gluing suffices for `B`) | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedgerCounterexamples.c05_single_role_reversing_gluing_irreducible` | General graph case |
| `IRL-E02` | Monotone saturation cannot separate parallel multiplicities ≥ 2 | `PAPER_PROOF` | ESTABLISHED | `review.md` §3 (`E02`) | Conditional on monotone rules |
| `IRL-E03` | Local discharge yields unbounded distinguishability | `PAPER_PROOF` | ESTABLISHED | `review.md` §3 (`E03`) | Discharge rule added |
| `IRL-E03b` | Decrement threshold / Myhill–Nerode unbounded linear distinguishability | `PAPER_PROOF` | ESTABLISHED | `review.md` §3 (`E03b`) | Uses external repetition |
| `IRL-E04` | Paired exhaustion characterizes equal deterministic depths | `PAPER_PROOF` | ESTABLISHED | `review.md` §3 (`E04`) | Requires paired synchronization |
| `IRL-E05` | Exhaustion spectra compose by Minkowski addition (assoc.) | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Exhaustion.minkowski_assoc` | Concrete discharge-trace definition separate |
| `IRL-E05b` | Path spectrum `E(H_n) = {⌊n/2⌋, …, n-1}` & cascade-contraction witness | `PAPER_PROOF` | UNVERIFIED | `review.md` §3 (`E05b`) | Not Lean-elaborated |
| `IRL-E06` | Minimum and maximum exhaustion depths are additive | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Exhaustion.isMin_minkowski`, `isMax_minkowski` | — |
| `IRL-E07` | Minimum and maximum induce distinct scalar quotients | `PAPER_PROOF` | ESTABLISHED | `review.md` §3 (`E07`) | — |
| `IRL-E08` | Exact joint extremal quotient is `I_*` (closed under addition) | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Exhaustion.Istar_add_closed`, `Istar_indecomposable` | Presentation-to-`I_*` surjectivity is `PAPER_PROOF` |
| `IRL-E09` | `I_*` is not finitely generated (independent of `E10`) | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Exhaustion.extremal_monoid_not_finitely_generated` | — |
| `IRL-E10` | Every exhaustion spectrum is an integer interval | `CONJECTURE` | UNKNOWN | Checked on 4,800 small presentations (`ir_discussion_v001.md` Part 2) | Unproved |
| `IRL-E11` | Multiplication is forced by the primitive | `OPEN` | UNKNOWN | `review.md` §3 (`E11`) | Not established |
| `IRL-W01` | Global realizability implies closed-walk survival | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Comparison.global_section_implies_closed_walk_survival` | — |
| `IRL-W02` | Deterministic holonomy fixed-point equivalence `Γ(N) ≅ Fix(H_u)` | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Comparison.bijective_holonomy_fixed_point_equiv` | Finite count `δ_u` external arithmetic |
| `IRL-W03` | Spanning-tree uniqueness suffices for unique global descent | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Comparison.spanning_tree_unique_descent` | — |
| `IRL-W04` | Closed-walk survival does not imply global realizability | `ELABORATED (Lean 4.33.0)` | Candidate specific witness (`C09`) | `c09_four_vertex_tree_no_global_section`, `c10_k4_three_color_closed_walk_no_global` | — |
| `IRL-W05` | Path dependence and global nonrealizability are independent | `PAPER_PROOF` | ESTABLISHED | `review.md` §4 (`W05`) | Not Lean-elaborated |
| `IRL-W06` | Ordinary relational composition forgets repeated-variable bindings | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Comparison.naive_does_not_enforce_binding_equality` | — |
| `IRL-W07` | Support-indexed witness relations compose by natural join | `ELABORATED (Lean 4.33.0)` | ESTABLISHED (CSP/DB) | `One.IrLedger.Comparison.W_concat` | — |
| `IRL-W08` | Natural-join composition is associative | `ELABORATED (Lean 4.33.0)` | ESTABLISHED (CSP/DB) | `One.IrLedger.Comparison.natural_join_assoc` | — |
| `IRL-W09` | Endpoint projection exact iff compatible overlap witnesses exist | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.Comparison.endpoint_projection_exact_iff`, `endpoint_projection_shared_overlap_exact_iff` | — |
| `IRL-W10` | Unbounded remembered-vertex witness memory hierarchy | `PAPER_PROOF` | Prior art unresolved | `review.md` §4 (`W10`) | Compare vs Freuder (1982) CSP local consistency |
| `IRL-W11` | Coherent witness preservation forces probabilities/amplitudes | `OPEN` | UNKNOWN | `review.md` §4 (`W11`) | Not established |
| `IRL-A01` | Maximal demand-preserving congruence & unique factorization through `Q_D` | `ELABORATED (Lean 4.33.0)` | **REDISCOVERED** (Słomiński `Syn(R_D)`) | `One.IrLedger.IR.equivD_equivalence`, `equivD_congr`, `equivD_maximal`, `sound_surjective_factorization` | Computational efficiency open |
| `IRL-A02` | Unsound encoding iff `ObstructionReceipt` exists | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.IR.unsound_iff_obstruction` | Does not guarantee repair |
| `IRL-A03` | Demand union intersects contextual congruences | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.IR.equivD_union` | Fixed operation alphabet |
| `IRL-A04` | Restricted-context observational equivalence | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.IR.equivL` (`3.3.IrLedgerCore.lean`) | — |
| `IRL-A05` | Hitting-profile normal form `Φ_F` is a complete invariant | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.IR.profile_complete_invariant` | Exponential worst-case size |
| `IRL-A06` | Saturation `Sat_F`: extensive, profile-preserving, idempotent, unique max | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.IR.subset_sat`, `profile_sat`, `sat_idem`, `sat_unique_maximal` | Minimal generators non-unique (`C16`) |
| `IRL-A07` | Observable-region theorem & full recovery iff `U_K = UnivP` | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.IR.equivL_unrestricted`, `full_recovery_iff` | — |
| `IRL-A08` | Lift-Receipt existence iff equal `(ρ, κ)` force equal refinement class | `ELABORATED (Lean 4.33.0)` | ESTABLISHED (factorization) | `One.IrLedger.IR.lift_exists_iff_receipt_sufficient` | Non-constructive choice; no effective algo |
| `IRL-A09` | Obstruction certificate need not be a repair certificate | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.IR.obstruction_does_not_imply_repair` | — |
| `IRL-A10` | Coarsening a receipt scheme can destroy Lift existence | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.IR.receipt_coarsening_can_destroy_lift` | — |
| `IRL-A11` | Recovering 3 classes requires carrier larger than 2 | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.IR.lift_requires_larger_carrier` | — |
| `IRL-A12` | No fixed finite `k`-state receipt budget distinguishes `k+1` classes | `ELABORATED (Lean 4.33.0)` | ESTABLISHED (pigeonhole) | `One.IrLedger.IR.pigeonhole`, `no_fixed_finite_receipt_budget` | — |
| `IRL-A13` | Internal reducedness does not certify external adequacy | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.IR.internal_reducedness_not_external_adequacy` | — |
| `IRL-A14` | Future-demand-relative receipt equivalence characterizes sufficiency | `ELABORATED (Lean 4.33.0)` | ESTABLISHED | `One.IrLedger.IR.receipt_equiv_characterizes_sufficiency` | Common evidence interface required |
| `IRL-C01`..`IRL-C17` | Regression suite (`C01, C03, C04, C05, C07, C08, C09, C10, C11, C15, C16, C17` Lean-verified; `C02, C06, C12, C13, C14` documented in `review.md` §9) | `ELABORATED (Lean 4.33.0)` / `PAPER_PROOF` | Mixed (`C09` specific witness) | `One.IrLedgerCounterexamples.*` (`3.4.IrLedgerCounterexamples.lean`) | `C02, C06, C12–C14` not yet Lean-encoded |
| `IRL-P4-01` | Part 4 novelty audit: `A01` = Słomiński `Syn(R_D)` (`REDISCOVERED`); Freuder (1982) check owed for `W10` | `AUDITED` | — | `ir_discussion_v001.md` Part 4; `review.md` §14.1 | Freuder comparison owed |
| `IRL-P4-02` | Three-history Clock vs Spin mutual underdetermination + 2-element minimality | `ELABORATED (Lean 4.33.0)` | ESTABLISHED_PHYSICS | `One.IrLedgerCounterexamples.p4_three_history_clock_spin_underdetermination` | Flat-space kinematics only |
| `IRL-P4-03` | Semiclassical Dirac compatibility `e^{iP} = e^{-iω_m ΔT} Ξ(W₁, W₂)` and 1+1D twin witness | `ESTABLISHED_PHYSICS` (conditional) | ESTABLISHED | `ir_discussion_v001.md` Part 4; `review.md` §14.3 | Exact arbitrary-acceleration factorization & curvature-repair claims NOT established |

### Integrated build & axiom census note (2026-12-19)

- `atlas/ANA-000-ONE-ALEPH/lean4`: `lake build One` exit 0 (43 jobs, pinned Lean 4.33.0).
- Standalone `experiments/ir_and_grsrqmbell/lean`: `lake build` exit 0 (14 jobs); `lake env lean Aleph/AxiomAudit.lean` exit 0.
- `One/3.3.IrLedgerCore.lean` and `One/3.4.IrLedgerCounterexamples.lean`: both pass `lake env lean -DwarningAsError=true` with exit 0 and zero warnings; zero `sorry`, zero `admit`, zero custom axioms.
- All 56 new `#print axioms` principals added to `One.lean` (lines 165–220) depend only on subsets of `{propext, Classical.choice, Quot.sound}` (`sorryAx` 0).
- Note: `One.IrLedger` is a standalone pure-core namespace alongside existing `One.Kernel`, `One.FaithfulNormalization`, and `MinusOne`; no existing theorems or Parts I–V claim statuses were modified or promoted.

## Part VI: Pre-Genesis (ANA-000-PREGEN)

Historical source: `papers/pregen_claim_ledger.md` (consolidated from `ANA-000-PREGEN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### ANA-000-PREGEN Claim Ledger

- **Level ID:** `ANA-000`
- **Status:** Active claims are the rows in [`../canonical_aleph_claim_crosswalk.tsv`](../documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv). `OWE-05` stays `OPEN`.
- **AuthorityEffect:** None.

The table below is the historical bridge receipt. `PreGenesisOwe05Bridge.lean` is not the active mathematical owner. `fm/lean/Aleph` is. Rust finite bit lists are not the Lean `Type` carriers. Reading order is not a proof dependency.

The sole active owner of the `PreMssnListed` declarations `FiberConstantOn`, `recon`, `listed_history_report_criterion`, `recon_eq_none_iff`, `recon_unique`, and `listed_factor_exists` is [`fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean`](../../fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean). [`lean4/ListedHistorySummary.lean`](lean4/One/1.7.ListedRecon.lean) is that same body, kept as historical evidence, and it is not a Lake root. [`fm/lean/Math/Tfqm/PregenConstructive.lean`](../../fm/lean/Math/Tfqm/PregenConstructive.lean) is an independent structural-recursion algorithm. Its relationship to the `List.find?` proofs is not settled here. `Aleph.LicensedFrames` defines the same six names in its own section. That section is not the `PreMssnListed` owner.

---

#### 1. Planned & Active Claim Bands

| Band ID | Concept / Source | Expected Owner (`lean4/` / `code/`) | Intake Disposition | Notes / Open Boundaries |
| --- | --- | --- | --- | --- |
| `ANA000-GND` | Containerless ground `<>`, `OWE-05` conditional bridge to `Beginning.oneOcc` / `d2`, running pair `(x, y)` | [PreGenesisOwe05Bridge.lean](lean4/One/0.1.PreGenesisBridge.lean) / [pregenesis_owe05_slice.rs](../../code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs) | `M1_POPULATED` | Conditional bridge receipt stands as previously recorded; not re-run here. `OWE-05` stays `OPEN`: closure needs a licensed interpretation from the received inscription to the occurrence structure that preserves the required distinctions. A host-constructed `(X, report, UniqueFibers)` alone does not discharge it. The crosswalk row records five statuses and does not close the item. |
| `ANA000-DK` | Difference kernel `(X, D, Z)`, apartness, `unary_descends_iff` | [`0.0.2.1.1.ZeroEquivalence.lean`](../../fm/lean/Aleph/0.0.2.1.1.ZeroEquivalence.lean) | `PENDING` | Not `PORTED`. `Kernel` takes `δ`, `Zero`, and `zero_refl`, `zero_symm`, `zero_trans` as fields. The file has `ResidualQuotient`, `classOf_eq_iff_zeroRel`, `unary_descends_iff`, `binary_descends_iff`, `UnaryCongruent`, `BinaryCongruent`, `DeltaCongruent`, `zero_status_descends_iff_refines`, and `zero_status_descends_own`. Separating fixtures, each one case: `nonconstantAllZero_not_exact_descends`, `same_zeroRel_different_descent`, `presentation_inequality_without_class_inequality`, `isolatedEdge_not_equivalence_complement`. Not compiled this pass. |
| `ANA000-G3` | Non-transitive 3-point control & `S2` / pointed `D2` | [`g3_not_transitive`](../../fm/lean/Aleph/0.4.2.1.1.FiniteLadderReadings.lean); [`no_exact_labels_of_nontransitive`](../../fm/lean/Aleph/0.0.2.1.4.RelationLabels.lean) | `PENDING` | Not `PORTED`. The clock example stays: `D 10 11 = false`, `D 11 12 = false`, `D 10 12 = true`. Separately, a triple `r a b`, `r b c`, `¬ r a c` rules out `q` with `q x = q y ↔ r x y`. The clock example is not that theorem. The quotient block stays unported. |
| `ANA000-U1` | `U0` cut, initial-admission transition, `U1` lex cost `(2, 1)` inside the declared `R2L` repair language | [`SnRenewal.lean`](lean4/One/1.8.CapacityGenerator.lean); [`GrammarMinimum.lean`](../../fm/lean/Aleph/0.1.3.1.0.GrammarMinimum.lean) | `PENDING` | Stays open unconditionally. `Tower`, `LengthSeparating`, and `TowerExpressible` are a sufficient package in `SnRenewal` for `NovelSummary`, `RenewAt`, and a `FreshChain` tower of every finite length. They are not claimed necessary, and the file does not show that they follow from `<>`. `LengthSeparating` stays in the package. `consecutive_prefix_renews_without_pairwise_length_separation` is one tower where it fails. `L_lex_minimum` is not an absolute minimum cost of a distinction. |

---

#### 2. Milestone 1 Populated Claims (`ANA000-GND-01` .. `ANA000-GND-04`)

All Milestone 1 Lean declarations compile in the self-contained `Init`-only package [lean4/PreGenesisOwe05Bridge.lean](lean4/One/0.1.PreGenesisBridge.lean) under `leanprover/lean4:v4.33.0` (`-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`, `0` custom axioms) and mirror the pinned checkout modules in `fm/lean/AnomalonCosmos/`. Matching Rust unit checks live in [code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs](../../code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs).

| Claim ID | Stage | Claim Summary | Terms (`holds_on`) | Lean 4 Declaration (`PreGenesisOwe05Bridge`) & `#print axioms` | Rust Entry Point / Test (`pregenesis_owe05_slice`) | Status / Reason Missing |
| --- | --- | --- | --- | --- | --- | --- |
| `ANA000-GND-01` | Pre-Genesis (`DER-9148`) | `receive frame = some .mark` iff `frame = [0x3C, 0x3E]` (`"<>"`); malformed frames return `none` | `frame : List UInt8`, fixed `markBytes = [0x3C, 0x3E]` | `receive_exact` (`none`), `refused_frame_none`, `malformed_bytes_refused`; mirrors `BoundaryReceipt.lean` | `receive`, `receive_accepts_mark_bytes_and_refuses_malformed_frames` | `DERIVED_CONSTRUCTIVE` + `FINITE_CONTROL` |
| `ANA000-GND-02` | Pre-Genesis (`OWE-05` / `DER-56`) | Raw `<>` underdetermines `Ends`; `Unit` admits no `beginningBill` model; the constant-false report fails `UniqueFibers` and `inducedRel` holds of no pair on that report | Host types `Unit`, `Bool`, `String`; `PtdRel`, `Irrefl` | `inscription_underdetermines_floor` (`none`), `bytes_underdetermine_occurrence` (`none`), `indexed_unit_relation_and_profile_irrefl_obstruction`, `dropping_unique_fibers_collapses_relation` (`[propext, Quot.sound]`), `s2_no_hom_to_d2`; mirrors `FirstThings.lean`, `BridgeObligationReductions.lean` | `check_unique_fibers`, `FinitePtdRel::try_new`, `adversarial_refusals_catch_scope_empty_singleton_constant_duplicate_loop_and_s2` | `STRUCTURAL_OBSTRUCTION` + `FINITE_CONTROL`; `inscription_underdetermines_floor` has no Rust `String -> Bool` quantifier (Lean-only) |
| `ANA000-GND-03` | Pre-Genesis (`OWE-05` ↔ `Beginning`) | Supplied `Licensed` terms induce a `beginningBill` model isomorphic in `PtdRel` to `oneOcc` and `d2`, and denote a unique `UnorderedOccurrence X` | `frame = markBytes`, `receiptScope = reportScope`, `X : Type`, `report : X → Bool`, `UniqueFibers report` | `licensed_induced_initial` (`[Quot.sound]`), `licensed_induced_iso_oneOcc_and_d2` (`[Quot.sound]`), `licensed_models_beginning_and_iso_oneOcc` (`[Quot.sound]`), `acceptsIndexed_models_beginning` (`[propext, Quot.sound]`), `licensed_has_unique_occurrence` (`[Quot.sound]`), `oneOcc_iso_d2` (`[Quot.sound]`), `flip_preserves_license`; mirrors `ReceiptAdmission.lean`, `Beginning.lean`, `PointedInitiality.lean` | `evaluate_pregenesis_offer`, `FinitePtdRel::check_iso_to_d2_and_one_occ`, `licensed_bool_id_and_flipped_induce_beginning_model_iso_to_d2` | `DERIVED_CONSTRUCTIVE` (conditional); `OWE-05` stays `OPEN`. A host-constructed `(X, report, UniqueFibers)` does not discharge it |
| `ANA000-GND-04` | Pre-Genesis Running Pair `(x, y)` | `x = ("<>", Bool, id)` and `y = ("<>", Unit, const false)` share `R(x) = R(y) = some .mark` while `A(x) = true ≠ false = A(y)` | Old report `R = receive`, target `A = Licensed ∧ ∃ P, beginningBill P` | `pregenesis_running_pair` (`[Quot.sound]`) | `pregenesis_running_pair_x_vs_y_shares_report_but_splits_answer` | `DERIVED_CONSTRUCTIVE` + `FINITE_CONTROL` |


## Part VII: S(n) (ANA-001-SN)

Historical source: `papers/sn_claim_ledger.md` (consolidated from `ANA-001-SN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### ANA-001-SN Claim Ledger

- **Level ID:** `ANA-001`
- **Status:** `ARCHIVE RECEIPT RECORDED / LEAN4 INTEGRATED` ([`lean4/`](lean4/lakefile.toml) integrates the 5 `SnPresentation` modules from former `education/lean4/`, `SnArithmetic.lean`, [`SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean), [`SnRenewal.lean`](lean4/One/1.8.CapacityGenerator.lean), and [`SnAntiAdmission.lean`](lean4/One/1.9.ErasureLedger.lean). `docs/ANA-001_Sn_Suite.zip` is absent. Do not unpack a missing zip into `code/`. Present code entry points are [`code/sn_single.py`](code/sn_single.py) and [`code/test/test_sn_single.py`](code/tests/test_sn_single.py). Cross-linked to [`../CLAIM_LEDGER.md`](../documentation/anomalon_cosmos/CLAIM_LEDGER.md))
- **AuthorityEffect:** None.

Active mathematical owners are the Aleph rows in [`../canonical_aleph_claim_crosswalk.tsv`](../documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv). The zip and `SnPresentation` entries below are historical. `Q-01` through `Q-08` stay `OPEN`; `Q-09` is formalized for one declared finite calculus in [`lean4/SnAntiAdmission.lean`](lean4/One/1.9.ErasureLedger.lean); `Q-10` is `DISCHARGED` by [`lean4/SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean). `MSS-2 = S(2)` stays refuted. Reading order is not a proof dependency.

**Notation Fence (`C` and `S`):** Comparison and sameness use `C` and `S` (never `D` and `Z`), matching [`../ANA-000-PREGEN/paper.md`](paper.md#part-vi-pre-genesis-ana-000-pregen) and [`../CANONICAL_ALEPH_ALIGNMENT.md`](../documentation/anomalon_cosmos/CANONICAL_ALEPH_ALIGNMENT.md). Bare `S`, `S_R`, and `S_Q` denote sameness predicates. `S(n)` is the obstruction-guided development of presentations. `P_n` is the presentation. `S^n = g(P_n)` and `S(h)` (`S_hist` in the kernel) denote glyph stock. `Lambda_n` is the admitted operations, `E_n` the expressible constructions, `k_n` the fresh-glyph cost of one certified continuation, and `m` the minimum under a declared response language. `S^{n+1} = S^n` does not imply `P_{n+1} = P_n`. `same_repair_different_rule` is one `Bool` readout, not every readout.

Aleph is the located owner of `0.2.0.0.0.ReportTerms.lean`, `0.2.0.1.4.InitialReportBoundary.lean`, `0.1.5.0.0.ReportCapacity.lean`, `0.1.1.0.0.GeneratedCounting.lean`, `0.1.1.1.0.TallyArithmetic.lean`, `0.1.5.1.1.FreeAdditiveTally.lean`, `0.1.5.2.0.BalanceCompletion.lean`, `0.1.5.3.0.GaussianIntegers.lean`, `0.1.5.4.0.GaussianLocalization.lean`, `0.1.5.5.0.LiftSchedules.lean`, `0.1.5.5.1.StageCapacityControls.lean`, and `0.0.0.0.3.Obstruction.lean`. Those files exist. Located ownership is not declaration-by-declaration equivalence. The `namespace SnCarrier` body matches `fm/lean/Aleph/0.4.4.0.123.SnCarrier.lean` (93 lines). The `namespace SnPresentation` body matches `fm/lean/Aleph/0.4.4.0.124.SnSyntax.lean` (128 lines). The whole files differ by the Aleph import banners. Paper-local `SnTheorems.old_image_base` uses `decide_eq_true`. `fm/lean/Aleph/0.4.4.0.125.SnTheorems.lean` still uses `beq_self_eq_true`. The proof was not ported.

---

#### 1. Module & Claim Inventory (`Anomalon/ANA001/`)

`docs/ANA-001_Sn_Suite.zip` is absent, so `verification/receipt.json` is not a live file. A historical note recorded Lean `4.33.0` counts (`416` explicit public theorems + `492` Lean-generated support constants = `908` audited). This pass does not recheck that receipt. Do not unpack a missing zip into `code/`. Present code entry points are [`code/sn_single.py`](code/sn_single.py) and [`code/test/test_sn_single.py`](code/tests/test_sn_single.py):

| Claim Band | Unified Spine ID | Owner Module | Key Theorems / Countermodels | Recorded Axiom Footprint | Rust Entry Point / Parity | Notes / Scope Terms |
| --- | --- | --- | --- | --- | --- | --- |
| `ANA001-PRE` | `AC-00-06` | `Prelude.lean` | `IsApart` | None | `MISSING: Lean apartness interface only; finite check in ANA-001_Sn_Suite.zip` | Constructive apartness relation interface. |
| `ANA001-FR` | `AC-01-01` | [`lean4/SnArithmetic.lean`](lean4/One/1.8.CapacityGenerator.lean) `FirstAdmission` | `first_four_terms_force_second_distinct_report`, `cm_fa_drop_report_only_singleton`, `cm_fa_drop_report_empty`, `cm_fa_drop_retain_external`, `cm_fa_drop_distinct_rebind`, `cm_fa_drop_renew_one_shot` | None | `MISSING: Python finite_checks.first_admission in verify.py` | Four terms force `r1 ≠ r0` with the retained report labelled `cZero` and the renewed report labelled `cOne`. The one-element carrier fails only the report term. The empty carrier fails both report and renew. The retain omission fails only retain and does not state that `T_report` of the empty carrier equals itself. |
| `ANA001-FRM` | `AC-01-02` | `Framework.lean` | `HasCapacity`, `LawfulLift`, `empty_expr_no_lawful_lift_to_unit`, `ch03_counting_forces_minimal_lift` | None / `propext` | `MISSING: Python finite controls in verify.py & test_chunk2_sn_endogenous.py` | Attained cost-1 lift on canonical `Fin (n+1) -> Fin (n+2)` under `cap(g) = g`; arbitrary-stage transport stays open (`Q-01`, `Q-02`). |
| `ANA001-CNT` | `AC-01-03` | `Counting.lean` | `Tally`, `repCount_tower`, `tower_mem_iff`, `not_mem_tower`, `{0, 1, 3}` counterexample, `g1_exact_threshold`, 2-glyph unary encoder | None / `propext` / `Quot.sound` | `MISSING: Python finite_checks.repertoire_self_counting in verify.py` | Consecutive preserved construction; `{0, 1, 3}` blocks unrestricted self-counting growth claim. |
| `ANA001-INT` | `AC-01-04` | `Integers.lean` | `BalInt`, `bInt_sufficient`, `neg_one_not_in_tally_image`, 2-glyph & 3-glyph encodings | None / `propext` / `Quot.sound` | `engine_kernel::exact` (`BigInt`/`BigRational` substrate) | Resolves `a + x = b`; `bInt_sufficient` takes explicit inverse data rather than deriving it from `I_inv` (`Q-05`). |
| `ANA001-GI` | `AC-01-05` | `GaussianIntegers.lean` | `SnGauss` (`Z[i]`), `imaginary_unit_not_in_integer_image`, `2z != 1`, 2-glyph & 4-glyph encodings | None / `propext` / `Quot.sound` | `engine_wdp::genesis_realification_adapter` | Chosen root `i^2 + 1 = 0`, norm multiplicativity, integral domain; excludes `1/2`. |
| `ANA001-GR` | `AC-01-06` | `GaussianRationals.lean` | `SnGaussRat` (`Q(i)`), zero-divisor countermodel, `half_not_in_gaussian_integer_image`, `snGaussRat_no_sqrt_two`, `heron_step_residual`, 2-glyph & 5-glyph encodings | `propext` / `Quot.sound` | `engine_kernel::square_root_enclosure` + Python `x = 1/10` check | Resolves nonzero division; algebraic `heron_step_residual` separated from convergence (`x = 1/10` grows residual; `Q-07`). |
| `ANA001-TP` | `AC-01-07` | `TowerPolicies.lean` | `CertifiedStage`, `witness_carrying_image_has_decoder`, `SubsetSchedule` bounds & lookahead tie controls | None / `propext` / `Quot.sound` | `MISSING: Python checks in verify.py & test_capacity_pigeonhole_and_frugal_backlog` | Retraction vs. total forgetting map separation; `SubsetSchedule` (`2^S - S`) scoped strictly to its subset family. |
| `ANA001-CB` | `AC-01-08` | `CarrierBoundary.lean` | `swap_is_S2_automorphism`, `swapInvariant_classifier_cannot_separate` | None | `MISSING: Finite control in ANA-001_Sn_Suite.zip` | Fixes invariant-classifier naming; equivariant maps remain admissible where target carries matching swap. |
| `ANA001-RB` | `AC-01-09` | `ReportBoundary.lean` | `shadow_collision_blocks_total_decoder`, `shadow_quotient_descent_iff_fiber_invariance`, `shadow_coarsening_cannot_repair_collision`, `shadow_derived_augmentation_cannot_repair_collision` | None / `Quot.sound` | `engine_wdp::genesis_report_runtime::{evaluate, Decision::Collision}`; `engine_wdp::question_preserving_encoding::check` | Replaces legacy wrappers using equality kernel on realized reports (`Q-06`). |
| `ANA001-OPT` | `AC-01-10` | `PacketContracts.lean`, `TowerProfiles.lean` | `LicensedLift` packet check, `delta_tower_zeta_family_no_authority` (`zetaAt`) | None / `propext` | `MISSING: Optional Lean contracts only` | Isolated under `Anomalon.ANA001.Optional`; establishes no analytic zeta or RH claim (`Postnikov` refutation in `GenesisAtlas.Ch03`). |

---

#### 1a. Canonical `(C, S)` Definition, Compiled Certified-Step Kernel, Renewal Terms & Anti-Admission (`ANA001-DEF`, `lean4/SnKernel.lean`, `lean4/SnRenewal.lean`, `lean4/SnAntiAdmission.lean`)

The canonical $S^n$ definition in [`paper.md`](paper.md#part-vii-sn-ana-001-sn) §1.1–§1.7 is implemented across [`lean4/SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean) (`Q-10` discharged; `lake build SnKernel`, exit `0`, `30` `#print axioms` lines: `23` `[]`, `6` `[propext]`, `1` `[propext, Quot.sound]`; log has `0 sorryAx` and no `Classical.choice`), [`lean4/SnRenewal.lean`](lean4/One/1.8.CapacityGenerator.lean) (`Q-08` sufficient package, omission countermodels, and one prefix-summary tower; `lake build SnRenewal`, exit `0`, `16` lines: `2` `[]`, `1` `[propext]`, `13` `[propext, Quot.sound]`; log has `0 sorryAx` and no `Classical.choice`), and [`lean4/SnAntiAdmission.lean`](lean4/One/1.9.ErasureLedger.lean) (`Q-09` declared finite prohibition/withdrawal/readmission calculus; 2026-12-12 receipt, not rebuilt here). `SnTheorems.old_image_base` reports `[propext]`. This is not a package-wide zero-`Classical.choice` count. Metatheoretic modeling choices—external `Nat` history indexing, `Fin` glyph-slot counting, equality specialization `EqO` alongside `RelO`, and explicit policy/grammar/finite-universe inputs—are not admissions of arithmetic or global identity into the native Cosmos.

| Claim ID | Topic / Construction | Compiled Owner (`lean4/SnKernel.lean` & Counterparts) | Axiom Footprint (`#print axioms`) | Scope & Open Obligations |
| --- | --- | --- | --- | --- |
| `ANA001-DEF-01a` | `(C, S)` comparison, sameness, and `distinct_of_receipts` (`S(C(a, a)) ∧ ¬S(C(a, b)) → a ≠ b`) | [`lean4/SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean) (`Same`, `distinct_of_receipts`, `apart_without_diagonal_no_distinct`); [`lean4/MirrorWitnessTransport.lean`](lean4/One/5.5.CarrierAndMirror.lean) (`presentation_ne_of_receipts`); [`0.0.2.1.4.RelationLabels.lean`](../../fm/lean/Aleph/0.0.2.1.4.RelationLabels.lean) (`ne_of_noSameness`); [`0.0.0.0.6.TeachingInterface.lean`](../../fm/lean/Aleph/0.0.0.0.6.TeachingInterface.lean) (`related`) | None (`[]`) | No metric, numerical zero, symmetry, or transitivity required; host equality and negation explicit. |
| `ANA001-DEF-01b` | Report obstruction (`RelO`, `EqO`, `O`) and failed descent | [`lean4/SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean) (`RelO`, `relO_blocks_respecting_factor`, `EqO`, `eqO_blocks_factor`); [`0.0.0.0.3.Obstruction.lean`](../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) (`O`, `RelWitness`, `O_blocks_factors`, `relWitness_blocks_decoder`) | None (`[]`) | `EqO r q a b` blocks `f : R → Q`; `RelO` blocks sameness-respecting descent. |
| `ANA001-DEF-01c` | Certified `Step` record (`Pol : Policy P`, `sufficient`, `necessary`, `priority` for Rule I before Rule II), `History First P`, `S_additive`, and minimal lift | [`lean4/SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean) (`Step`, `History`, `S_hist`, `S_additive`, `rule_one_blocks_unnecessary_fresh_glyph`, `first_minimal_lift_step`) | None (`[]`) for `S_additive` & `rule_one_blocks_unnecessary_fresh_glyph`; `[propext]` for `first_minimal_lift_step` | `Q-10` discharged; targets `Q-01`..`Q-03` without closing them; no axiom asserts a successor exists. |
| `ANA001-DEF-01d` | Zero glyph cost vs. structural growth, and Rule I vs. a new zero-glyph operation (`k_n = 0 ⊬ P_{n+1} = P_n`) | [`lean4/SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean) (`zero_glyph_growth_step`, `zero_glyph_growth_gains_distinction`, `boolIdentityMove`, `identityAdmittedPolicy`, `newOperationPolicy`, `same_repair_different_rule`); [`lean4/SnArithmetic.lean`](lean4/One/1.8.CapacityGenerator.lean) (`EvolutionStep.minimalLift`, `kPos : 0 < k`; `EvolutionStep.eliminate` is zero-cost and does not test prior admission); [`0.1.5.5.1.StageCapacityControls.lean`](../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean) (`one_glyph_words_exceed_identity_capacity`, `zeroCost_can_gain_report_information`) | None (`[]`) for `same_repair_different_rule` and the zero-glyph growth theorems | The same identity repair at `fresh = 0` is Rule I under `identityAdmittedPolicy` and not under `newOperationPolicy`. `minimalLift` cannot record that repair. |
| `ANA001-DEF-01e` | Countermodel to unconditional continuation, and the image-gap bound on advances | [`lean4/SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean) (`separated`, `separated_no_obstruction`, `separated_no_step`, `step_extends_separated`, `history_advances_le_image_gap`, `image_full_blocks_advance`, `no_step_of_full_separation`, `self_containing_repertoire_halts`) | `separated_no_step`: None (`[]`). `step_extends_separated`, `history_advances_le_image_gap`, `image_full_blocks_advance`, `no_step_of_full_separation`: `[propext]`. `nodup_fin_length_le`: `[propext, Quot.sound]` | Witnessed difference holds while `∀ q, ¬ ∃ a b, O N a b` and `Step separated N Pol → False`. With `ReportDec h`, `History.initialSeparated h reps`, and every duplicate-free case list of length at most `card`, `History.advances h + reps.length ≤ card`, including zero-glyph advances. `History` does not store image cardinalities and `Rep` is an arbitrary type, so this is not a bare `\|X\| - \|im r_0\|` on every history. The bridge from `SnRenewal` repertoire growth to the next stage's cases or obligations is missing. |
| `ANA001-DEF-01f` | Sufficient endogenous renewal package (`Tower`, `LengthSeparating`, `TowerExpressible`), omission countermodels, and one tower without pairwise length separation | [`lean4/SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean) (`first_admission_forces_eqO_on_constant_report`, `minimal_renewal_forces_fresh_report`, `minimal_renewal_forces_obstruction_on_collapse`, `cm_drop_novel_summary_self_containing`, `first_admission_four_term_independence_bundle`); [`lean4/SnRenewal.lean`](lean4/One/1.8.CapacityGenerator.lean) (`tower_mem_prefix`, `tower_novel`, `tower_fresh`, `renewal_package_forces_novel_and_renew`, `tower_extends`, `renewal_unbounded`, `subsingleton_no_tower_two`, `subsingleton_blocks_renewal`, `mark_carrier_blocks_renewal`, `mark_sustains_first_step_only`, `mark_const_renews_without_novelty`, `nat_regime_satisfies_package`, `cm_drop_tower`, `nat_regime_unbounded`, `consecutive_prefix_renews_without_pairwise_length_separation`, `package_supplies_first_admission`); [`lean4/SnArithmetic.lean`](lean4/One/1.8.CapacityGenerator.lean) `FirstAdmission` | `SnKernel` theorems in this row: None (`[]`). `SnRenewal`: `2` `[]`, `1` `[propext]` (`package_supplies_first_admission`), `13` `[propext, Quot.sound]` including `consecutive_prefix_renews_without_pairwise_length_separation` | The three terms suffice for `NovelSummary ∧ RenewAt` and unbounded `FreshChain`. They are not claimed to be necessary. Omission countermodels: `cm_drop_tower`, `mark_const_renews_without_novelty`, `mark_sustains_first_step_only`. `Unit` blocks `LengthSeparating ∧ TowerExpressible`. `prefixSummaryRegime` has `val = id`, summarizes `List.range` prefixes by length and every other list by `0`, renews `List.range n` at every `n`, and has `summary [] = summary [1]`, so pairwise `LengthSeparating` fails. That example does not replace the hypothesis of `tower_novel`. Deriving the package from `<>` stays `OPEN` (`Q-08`). |
| `ANA001-DEF-01g` | Anti-admission & erasure calculus (prohibition, withdrawal, readmission, dependencies, protected glyphs, accounting, demand non-satisfaction) | [`lean4/SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean) (`surviving`, `retention_branch_additive`, `erasure_breaks_monotonicity`); [`lean4/SnAntiAdmission.lean`](lean4/One/1.9.ErasureLedger.lean) (`withdrawal_reversible_prohibition_permanent`, `readmit_zero_fresh`, `readmit_requires_withdrawn`, `step_fresh_monotone`, `step_preserves_closed`, `run_preserves_closed`, `step_keeps_protected`, `run_keeps_protected`, `admit_live`, `withdraw_live`, `readmit_live`, `prohibit_live`, `step_accounting`, `run_accounting`, `demand_erasure_is_not_satisfaction`, `satisfaction_needs_admitted_witness`, `bool_run_receipt`, `bool_refusals`) | `SnKernel`: None (`[]`) for `retention_branch_additive` and `erasure_breaks_monotonicity`. `SnAntiAdmission`: 2026-12-12 receipt, `22` `[]`, `7` `[propext, Quot.sound]` (`countSt_update_mem`, `*_live`, `*_accounting`); file not rebuilt here | `readmit_live` states `live' = surviving (live) 1 0` and `fresh' = fresh`: live stock increases by one and cumulative fresh admissions stay unchanged. `admit_live` uses the same live update and increments `fresh`. `surviving` stays three-argument. Formalizes one declared finite `Spec G` calculus (`Q-09`); does not claim uniqueness across alternative erasure rules. |

---

#### 2. Renamed / Corrected Claims in This Revision

| Previous Upload Name / Issue | Updated Name / Fix in `ANA-001_Sn_Suite.zip` | Reason |
| --- | --- | --- |
| Empty-carrier omission example for term 1 | `cm_fa_drop_report_only_singleton` and `cm_fa_drop_report_empty` in [`lean4/SnArithmetic.lean`](lean4/One/1.8.CapacityGenerator.lean) | The empty carrier fails both the report term and the renew term. The one-element carrier isolates the report term: retain, distinct, and renew hold. `cm_fa_drop_retain_external` fails only retain and does not state that `T_report` of the empty carrier equals itself. |
| Empty-stage premise in lift example | `empty_expr_no_lawful_lift_to_unit` | Replaces untenable start premise with total-forgetting obstruction into `Empty`. |
| Three zero-new-glyph impossibility names | `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image` | Actual theorems witness absence from earlier value carriers, not impossibility across all encodings. |
| Unmarked input-carrying decoder | `witness_carrying_image_has_decoder` | Clarifies decoder reads bundled input rather than reconstructing from report alone. |

---

#### 3. Open Frontier Obligations (`ANA-001`)

1. **`Q-01` Initial admission, two questions:** A weaker-map extension of an empty carrier can be expressed with supplied host structure (`Empty.elim` into a supplied inhabited host, and a map into `Option Empty` constantly `none`). That is not a theorem that `<>` generates the initial admission. `empty_expr_no_lawful_lift_to_unit` refuses the total `forget` contract. `Aleph.EmptyCarrier.no_report_in_empty_expr` refuses `Unit → Empty`. `drop_report_only_boundary` is a one-point system on which `T_report` fails while retain, distinct, and renew hold. Whether `<>` itself generates the initial admission stays open.
2. **`Q-02` Obstruction-to-repair transport:** Relate arbitrary obstructed stages to the canonical repaired stage in `ch03_bridge_tower_exact_obstruction`.
3. **`Q-03` Multi-stage evolving system:** `history_advances_le_image_gap` hands a fixed finite case type to `Q-08`: advances, including zero-glyph advances, are at most the gap between a nodup card and a supplied initially separated list. The missing bridge is a certified account of how `SnRenewal` repertoire growth changes the next stage's cases or obligations. Assemble finite stages, inclusions, demand transport, and capacity certificates into one tower excluding stationary blind towers.
4. **`Q-04` Rival grammar/reader lower bounds:** Quantify over competing encoders/readers to establish positive fresh-glyph minima for sign, `i`, and fraction policies.
5. **`Q-05` Constructive inverse extraction:** Align `bInt_sufficient` assumptions with `I_inv` or extract inverse operations constructively.
6. **`Q-06` Realized-report quotient decoding (`OPEN`, not untouched):** `realized_fiber_decode_iff` is a decoder on `RealizedReportFiber` iff fiber constancy. `subtype_decoder_of_section` is choice-free once a section is supplied. `subtype_decoder_iff_fiber_constant` uses `Classical.choose` in the reverse direction and is not a total ambient decoder. `PreMssnListed.listed_factor_exists` and `Aleph.LicensedFrames`'s section-`ListedHistory` `listed_factor_exists` use a complete listing, `DecidableEq`, and fiber constancy. `witness_carrying_image_has_decoder` decodes an input that already contains the source witness. The constructive selection problem that remains is a representative for an arbitrary realized report when no section, no complete listing, and no source witness is supplied.
7. **`Q-07` Separated analytic completion (future level):** Formalize seed, norm/order, and convergence bounds separately from the `Q(i)` algebraic identity.
8. **`SnArithmetic.lean` header:** [`lean4/SnArithmetic.lean`](lean4/One/1.8.CapacityGenerator.lean) assigns `ANA-001` to `S(n)` on the pinned toolchain `leanprover/lean4:v4.35.0`, in agreement with [`paper.md`](paper.md#part-vii-sn-ana-001-sn). `docs/ANA-001_Sn.md` is absent. The first-admission theorems named in `ANA001-FR` are proved in that file.
9. **`Q-08` Endogenous renewal (origin of the generator, `OPEN`):** Narrowed in [`lean4/SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean) and [`lean4/SnRenewal.lean`](lean4/One/1.8.CapacityGenerator.lean): `(Tower, LengthSeparating, TowerExpressible)` is a sufficient package for `NovelSummary ∧ RenewAt` (`renewal_package_forces_novel_and_renew`), unbounded `FreshChain` towers (`renewal_unbounded`), and `FirstAdmission` (`package_supplies_first_admission`). `NovelSummary E L` says no retained element already denotes `summary L`. On a `Tower`, `tower_mem_prefix` sends each retained element to a strictly shorter list whose summary equals that element's value, so novelty on a tower only needs the current summary to differ from those prefix summaries. `LengthSeparating` quantifies over every pair of lists and is still assumed by `tower_novel`. That hypothesis was not replaced. Omission countermodels: `cm_drop_tower`, `mark_const_renews_without_novelty`, `mark_sustains_first_step_only`. `mark_carrier_blocks_renewal` shows `Unit` blocks `LengthSeparating ∧ TowerExpressible`. `consecutive_prefix_renews_without_pairwise_length_separation` shows pairwise `LengthSeparating` is not necessary for the `List.range` tower of `prefixSummaryRegime`; it is not a replacement hypothesis for `tower_novel`. Deriving a package from bare `<>` stays `OPEN`. The three terms are not claimed to be necessary. No new Lean theorem was added.
10. **`Q-09` General anti-admission / erasure calculus (`FORMALIZED (DECLARED FINITE CALCULUS)`):** Formalized for one declared finite glyph universe `Spec G` in [`lean4/SnAntiAdmission.lean`](lean4/One/1.9.ErasureLedger.lean). The 2026-12-12 receipt, not rebuilt in the 2026-12-15 pass, is `lake build SnRenewal SnAntiAdmission` under `leanprover/lean4:v4.35.0`, `Init`-only, `22` `[]`, `7` `[propext, Quot.sound]`, `0 sorryAx`, `0 Classical.choice` on that receipt: reversible withdrawal vs. permanent prohibition (`withdrawal_reversible_prohibition_permanent`), zero-fresh readmission (`readmit_zero_fresh`), dependency closure (`run_preserves_closed`), protected glyph retention (`run_keeps_protected`), per-event `surviving` counts and `live + retired ≤ fresh` (`run_accounting`), and demand erasure non-satisfaction (`demand_erasure_is_not_satisfaction`). Scoped to this declared finite calculus without claiming uniqueness across alternative erasure rules.
11. **`Q-10` Certified-step kernel compilation & axiom audit (`DISCHARGED` as abstract accounting):** `Response.fresh` is a supplied `Nat` and `S_hist` returns the stage index `g`. `S_additive` is `rfl`. Neither is a witnessed glyph collection. `Feasible` requires `Preserves`. `Aleph.ReportCapacity.LawfulLift` additionally requires `addedGlyphs`, `countLaw`, `glyphEmbed`, `glyphEmbed_inj`, `embed`, `retract`, `retract_iff`, `zeroCost_surj`, `forget`, and `forget_rep`. The two contracts are not identified, and no theorem in those files states the converse. Compiled and axiom-audited in [`lean4/SnKernel.lean`](lean4/One/1.8.CapacityGenerator.lean) (`lake build SnKernel` under `leanprover/lean4:v4.35.0`, exit `0`, `Init`-only, `30` `#print axioms` lines: `23` `[]`, `6` `[propext]`, `1` `[propext, Quot.sound]` for `nodup_fin_length_le`; `0 sorryAx`; the log contains no `Classical.choice`). Not rebuilt in this pass.

#### 3a. Review-Note Bindings

`docs/sn_definition_and_review_notes.md` is absent. The rows below name owners that were checked in this tree. They are not a substitute for that missing note. A historical review was recorded against commit `370f215ab3a57705c43fc4b6fc60e21d65e5dc09`:

| Topic / Control | Lean / DAG / Prose Owner | Scope / Parity Note |
| --- | --- | --- |
| Fixed-width binary word length vs. 2-glyph alphabet | `SnArithmetic.lean` (`g3_binary_width_lower_bound`, line 1204) | Lower bound on bit positions `L` (`2^L < n`); matching encoder gives attained optimum. |
| 1-glyph length-coded words vs. `HasCapacity id` | [stage capacity controls](../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean) (`listRep_injective`, `one_glyph_words_exceed_identity_capacity`) | Shows 1-glyph words (`a, aa, aaa`) encode `Fin m` injectively while violating `HasCapacity id`. |
| Zero glyph cost with new report information | [stage capacity controls](../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean) (`zeroCost_can_gain_report_information`) | Separates glyph stock `g = 2` from observation/procedure information (`q(x) = false` -> `q'(x) = x`). |
| Graph-coloring minimum width & `EvolutionStep` | [finite report widths](../../fm/lean/Aleph/0.2.1.3.0.FiniteReportWidth.lean) and [stage capacity controls](../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean) (`faithful_iff_proper`, `single_edge_minimum_two`, `c5_minimum_three`, `EvolutionStep`) | Demand graph edges force chromatic bounds (`2` on edge, `3` on `C5`); `eliminate` / `minimalLift` / `stuck` mirror `{0, k>0, inf}`. |
| Two boxed governing laws | [`tfq_0510_sn_two_boxed_laws.md`](../../dag/derivations/05_mssn_sn/tfq_0510_sn_two_boxed_laws.md) | Design requirements on continuation requests and response grammars; no general enforcing Lean checker yet. |
| Physics E20 observer completion (`V = Q^3`) | [`tfq_0526_sn_e20_observer_completion.md`](../../dag/derivations/05_mssn_sn/tfq_0526_sn_e20_observer_completion.md) | Written mathematical example (`ker(V/B -> W/q(B)) ~= K/(K cap B)`); no Lean or Rust verification in that strand yet. |
| Agentic protected-answer transport | [`tfq_0519_sn_protected_answer_transport.md`](../../dag/derivations/05_mssn_sn/tfq_0519_sn_protected_answer_transport.md) | Separates record recovery, protected-answer compatibility, new-demand resolution, and transition preservation. |

#### 4. Analytic appendix at modulus one

| Result | Terms and status |
| --- | --- |
| Sharp dyadic sum | Exact signed Möbius tail and Mellin zero-detection implication in the appendix; the classical RH consequence $B(x)=O(\sqrt{x}\log^2(2x))$ from $\psi(x)-x$ is not re-derived in the appendix, and a direct prime-side derivation from this tail remains open here. |
| Gaussian-centered sum | Prose derivation of the exact growth exponent $\sup_\rho\Re\rho-1/2$ using the zeta functional equation, partial fractions and zero counting. The checked critical-line theorem (`riemannHypothesis`, `riemannZeta_eq_zero_re`, axioms `propext`, `Classical.choice`, `Quot.sound`) sets the exponent to zero. The endpoint gives $D(u)=O(1)$, bounded unit-window energy for every $N\ge0$, and the two localized estimates. |
| Positivity | A smooth compactly supported test refutes the prime-only inequality in the appendix. On the checked critical-line theorem, the zero side of the completed Weil form becomes a sum of nonnegative squares for admissible tests (classical consequence outside the appendix's conditional section); a direct arithmetic positivity derivation remains a separate question. |

The signed-sum appendix (`docs/signed_sum_audit.md`, historical; not in current tree) gives the Gaussian derivations, the corrected Vaughan identity, the counterexamples, and the scope of the finite and quotient-height receipts. The Lean counts in §1 belong to the archived suite (`0 Classical.choice`).


## Part VIII: MSS-N (ANA-002-MSSN)

Historical source: `papers/mssn_claim_ledger.md` (consolidated from `ANA-002-MSSN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### ANA-002-MSSN Claim Ledger

- **Level ID:** `ANA-002`
- **Status:** `CONSOLIDATED FROM SOURCE ESTATE` (sourced from `dag/derivations/05_mssn_sn/tfq_0528..0535`, `ANA-002-MSSN/education/`, and `ANA-003-GEN/lean4/GenesisAtlas/Ch03..Ch04`; cross-linked to [`../CLAIM_LEDGER.md`](../documentation/anomalon_cosmos/CLAIM_LEDGER.md))
- **AuthorityEffect:** None.

`D = 0` stays. `MSS-2` is not `S(2)`. `SameReportTree`, `MSS-8`, and `MSS-18` are `NOT_PORTED`. The cycle theorems in Aleph are a three-edge specialization, not a row license. See [`../canonical_aleph_claim_crosswalk.tsv`](../documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv). Reading order is not a proof dependency.

---

#### 1. Populated `MSS-N` Claim Bands (`ANA002-*`)

| Band ID | Unified Spine ID | Concept / Source | Verified Lean 4 Owner | Rust / Python Verification Entry Point | Intake Disposition | Notes / Open Boundaries |
| --- | --- | --- | --- | --- | --- | --- |
| `ANA002-GRAM` | `AC-02-01`, `AC-02-02` | `MSS-2 ≠ S(2)` (`SnCarrier` refutation), inert-import firewall (`D = 0`), Ascent Triad (`declared ≠ candidate ≠ licensed`), `Γ38` / `22` public starts in `mssn.ebnf`, syntax ≠ decoding (`TFQ-0528..0533`) | `GenesisAtlas.Ch03.{mss2_ne_s2_base, table_ne_base_stage_zero, no_alphabet_matches_stages_one_two, sn_import_does_not_derive_apart}` | `code/rust/presentation/sameness.rs::{FinPres, decide_same, all_words_agree}`; Python `ANA-002-MSSN/education/code/check_mssn.py` (`39` cases over `22` starts) | `CONSOLIDATED` | Preserves inert-import firewall (`D = 0`); `MSS-1..MSS-6` stay specified targets with unlicensed lift status. |
| `ANA002-CIRC` | `AC-02-03`, `AC-02-04` | Four-gate `obstP` factorization, triangle circulation obstruction `I(d0 g) = 0` vs `I(1,0,0) = 1`, `MSS-8` primal-dual `ℓ¹` cuts (`Φ₁`) and `MSS-18` `ℓ²` Hodge split (`TFQ-0534`, `TFQ-0535`) | `MssnObstructionDetector.{obstP_factors, obst_of_gates, cycle_circulation_coboundary_vanishes, circulation_flux_obstruction, no_scalar_potential_for_unit_flux}` (`education/lean4/MssnObstructionDetector.lean`); `GenesisAtlas.Ch05.{int_cycle3_coboundary_sum_zero, int_cycle3_222_not_coboundary}` | `engine_wdp::cochains::{d0_matrix, d0_adjoint}`; `engine_wdp::fenchel_duality::{WeightedComplex, FenchelDualityReceipt}` | `CONSOLIDATED` | Both `MSS-8` and `MSS-18` stay unlicensed; evaluator labels (`ConcentricDispatcher`, `HodgeProjector`) are uncredited prose tags. |
| `ANA002-HOR` | `AC-02-05` | Finite-horizon tree/Moore stabilization (`SameReportTree ↔ obsTrajectory`), `strict_horizon_separation` on `horizonSys T` | `GenesisAtlas.Ch04.{no_static_next_predictor, sameReportTree_blinds_strategy, sameReportTree_iff_obsTrajectory, strict_horizon_separation}` | `engine_wdp::retention::{tree_behavior_equivalent, compute_exact_behavioral_quotient}` | `CONSOLIDATED` | Bounded finite-depth policy separation; **Task:** separate `(false,0)` vs `(true,0)`, **Class:** `AdaptiveStrategy d`, **Cost:** depth `d`. |
| `ANA002-ENDO` | `AC-02-06`, `AC-02-07` | One-copy complementary disturbance (`disturb_no_xor_recovery`), endogenous self-revision (`targetA` unlocked vs `targetB` blind), mirror handedness (`echoRep` vs `asymRep`) | `GenesisAtlas.Ch04.{no_adaptive_strategy_recovers_both_complementary_bits, disturb_no_xor_recovery, endogenous_self_improvement_unlocks_A, structural_limit_B_survives_all_self_improvement, mirror_pooling_cannot_recover_handedness, mirror_transverse_channel_resolves}` | `MISSING: Python finite controls in ANA-003-GEN/code/tests/test_chunk2_sn_endogenous.py (0/128 at depth 2 with erasure)` | `CONSOLIDATED` | Separates build/calibrate upgrades from invariant obstructions surviving all legal internal moves. |
| `ANA002-BRIDGE` | `AC-01-02`, `AC-02-02` | `TFQ-0514` (`Item`-cost `(2, 1)` to EBNF glyph-count $g(m)$ spelling bridge) & multi-stage assembly | `NONE_BOUND` (`OPEN`) | `MISSING: Requires formal reader + spelling map quantifying over rival encoders` | `OPEN` | Tracks `ANA-001-SN` Questions `Q-03` and `Q-04`; no automatic promotion from `Item` count to fresh glyph types. |

---

#### Aleph crosswalk

| Band | Aleph evidence | Remaining boundary |
| --- | --- | --- |
| `ANA002-GRAM` | [Obstruction](../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) and [Refinement](../../fm/lean/Aleph/0.0.0.0.4.Refinement.lean) give conditional report/demand and refinement laws. | No grammar-specific `O` pair or licensed ascent follows without additional data and proof. |
| `ANA002-CIRC` | [CyclePeriod](../../fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean) proves zero period for `d0` and non-exactness of `(1,0,0)` in its `Fin 3 → Int` representation. | The original tuple-based detector remains the owner of its four-gate theorem. No gate-to-decoder equivalence is proved. MSS-8 and MSS-18 remain specified targets here. |
| `ANA002-HOR` | [HorizonCertificates](../../fm/lean/Aleph/0.3.6.0.0.HorizonCertificates.lean) constructs `horizonCert` for every `d ≤ T`, blocks a decoder of bounded unit-action trajectories, and imports Ch04's separating strategy at `T + 1`. | This is not a theorem for an arbitrary reply system. |
| `ANA002-ENDO` | [Obstruction](../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) blocks any decoder once a particular equal-report, unequal-demand pair has been established. | Ch04 supplies the actual disturbance and mirror results; their generic `Cert` instantiation is not claimed here. |
| `ANA002-BRIDGE` | [Refinement](../../fm/lean/Aleph/0.0.0.0.4.Refinement.lean) retains supplied data. | It does not prove the `TFQ-0514` item-to-glyph bridge or a minimal cost. |

[RestrictionTransport](../../fm/lean/Aleph/0.2.3.3.0.RestrictionTransport.lean) checks preservation on the image of a compatible restriction, and gives a counterexample to lifting every lower obstruction. It does not establish sheaf, higher-cochain, light-cone, or shtuka claims. The original proof owners and receipt pointers above are retained.

---

#### 2. Source Crosswalk (`dag/derivations/05_mssn_sn/`)

- `tfq_0528_mssn_atlas_not_derivation.md`: `C(N)` coverage vs. `D(k) = 0` licensed depth (`MSS-2 ≠ S(2)`).
- `tfq_0529_mssn_ascent_triad.md`: Three-way separation `declared successor ≠ candidate lift ≠ licensed lift`.
- `tfq_0530_mssn_alphabet_declarations.md`: `Γ38` / `Σ36` alphabet and 8-dimensional model declaration discipline.
- `tfq_0531_mssn_many_readings.md`: Explicit public-start parsing over `22` starts in `mssn.ebnf` (`39` cases in `check_mssn.py`).
- `tfq_0532_mssn_syntax_not_decoding.md`: Lexical, context-free, and semantic side-condition separation.
- `tfq_0533_mssn_rows_1_to_6_specified.md`: Unlicensed target specifications `MSS-1..MSS-6` (`MSS-5` excluded).
- `tfq_0534_mssn_circulation_obstruction.md`: `MssnObstructionDetector.lean` 4-gate factorization & triangle circulation obstruction.
- `tfq_0535_mssn_l1_cuts_hodge_rows.md`: `MSS-8` (`ℓ¹` primal-dual cochain cut) & `MSS-18` (`ℓ²` Hodge split) target obligations.


## Part IX: Genesis Atlas (ANA-003-GEN)

Historical source: `papers/gen_claim_ledger.md` (consolidated from `ANA-003-GEN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### Omega Codex Cosmos Atlas — Canonical Claim Ledger

**AuthorityEffect:** None.

The 48 rows below are the historical GenesisAtlas ledger. They are not automatic Aleph owners. Refuted rows stay refuted. `GCA-C8-06` stays `OPEN`. Narrow Aleph matches are in [`../canonical_aleph_claim_crosswalk.tsv`](../documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv). Reading order is not a proof dependency.
**Status:** Chunk 4 Active (`GCA-C1`–`GCA-C8` all `48` canonical claims populated alongside `Audit_AllAxioms.lean`).
**Baseline Revision:** `origin/main` at `10f3346a48` (`10f3346a481c132021f9f1745357cba772fbfb43`); Chunk 1 merged at `2908430856`; Chunk 2 committed at `0677155560`; Chunk 3 committed at `e528ed253b`.

---

#### 1. Five-Field Canonical Claim Record Schema

Every substantive claim added to `paper.md` across Chunks 1–4 MUST have a matching entry below with all five fields populated:

1. **`Claim ID` & `Status`:** Unique band ID (`GCA-C<chapter>-<index>`) and verified status (`DERIVED_CONSTRUCTIVE`, `DERIVED_WITH_DECLARED_CHOICE`, `FINITE_CONTROL`, `STRUCTURAL_OBSTRUCTION`, `REFUTED`, `OPEN`, or `WITHDRAWN`).
2. **`Holds On (Terms)`:** Explicit caller/party supplies (`Terms`, `holds_on`, `supplies_terms`) required for the statement to count, plus `(task, comparison class, cost measure)` whenever stating a minimum or lower bound.
3. **`Lean / Code Receipt`:** Exact Lean 4 module + theorem symbol (with `#print axioms` dependency tuple under `leanprover/lean4:v4.33.0`) and/or `code/` test symbol.
4. **`Obstructed Inference / Countermodel`:** Concrete witness or countermodel showing which stronger reading fails when a term is dropped.
5. **`Provenance & Boundary Link`:** Upstream DAG node IDs, paper claims, or explicit fences in docs/refuted_and_open_register.md (historical; not in current tree).

Formal distinction, structural obstruction, operational specification, and performed witnessing remain separated in every row.

---

#### 2. Reserved Chapter Claim Bands (Chunks 1–4)

| Chapter & Band | Target Chunk | Status in Chunk 0 | Scope & Mandatory Boundary Cross-Link |
| --- | --- | --- | --- |
| `GCA-C1-*` (Ground, `<>` Grammar, `(X, D, Z)`, `G3`, `S2`/`D2`) | `Chunk 1` | `CHUNK_1_POPULATED` | `GCA-C1-01..06` populated in §3; `U0` quiet `"I am"` prose-only and `OWE-05` open per refuted_and_open_register.md (`docs/refuted_and_open_register.md`, historical; not in current tree). |
| `GCA-C2-*` (Pre-Genesis Fibers, Homology, `U1` `(2,1)` Min, `BypassContact`) | `Chunk 1` | `CHUNK_1_POPULATED` | `GCA-C2-01..06` populated in §4 (`0` `Classical.choice`); `(3,2)` exchange kept separate and `S(2)->S(3)` glyph bridge open. |
| `GCA-C3-*` (`S(n)` Sense a/b/Tower, `MSS-N`, `capSum`, `LawfulLift`) | `Chunk 2` | `CHUNK_2_POPULATED` | `GCA-C3-01..06` populated in §5 (`0` `Classical.choice`); `MSS-2 ≠ S(2)`, Postnikov refutation (`TFQ-0520`), inert import fences, and `S(2)->S(3)` open kept explicit. |
| `GCA-C4-*` (Dynamic Lookahead, Disturbance, Endogenous Self-Improvement, Mirror) | `Chunk 2` | `CHUNK_2_POPULATED` | `GCA-C4-01..06` populated in §6 (`0` `Classical.choice`); internal calibration separated from invariant structural limits. |
| `GCA-C5-*` (FOC Cochain Exactness, `BundleTerms`, Cyclic Monodromy, Chromaticity) | `Chunk 3` | `CHUNK_3_POPULATED` | `GCA-C5-01..06` populated in §7 (`0` `Classical.choice`); keeps local vs. global gluing, `cover_refinement_preserves_drift`, and CH11 non-Lean scope honest. |
| `GCA-C6-*` (Signed Bell, PR Negative Mass `W ≤ 2·N`, Five `14/5` Separation) | `Chunk 3` | `CHUNK_3_POPULATED` | `GCA-C6-01..06` populated in §8 (`0` `Classical.choice`); distinguishes the five `14/5` CHSH objects with Hilbert/Tsirelson attainment kept `OPEN`. |
| `GCA-C7-*` (Auth Incompleteness, `Know / Accomplish / Certify`, `OpenInterface`) | `Chunk 4` | `CHUNK_4_POPULATED` | `GCA-C7-01..06` populated in §9 (`0` `Classical.choice` under `v4.33.0`); preserves `OWE-4264` & `TFQ-0330` `OPEN`. |
| `GCA-C8-*` (Direct WDP Handoff Interface: `WD2`, `GEN-WDP-73`, `O01..O05`) | `Chunk 4` | `CHUNK_4_POPULATED` | `GCA-C8-01..06` populated in §10 (`0` `Classical.choice` under `v4.33.0`); keeps all `13` frontier obligations `OPEN`, `TFQ-0581` linear `L ≤ N·(2·eps)`, and `TFQ-0570` firewall active. |

---

#### 3. Chapter 1 Populated Claims (`GCA-C1-01..06`)

All Chapter 1 Lean claims reside in [lean4/GenesisAtlas/Ch01_GroundAndDiff.lean](lean4/One/7.0.GenesisGroundAndFibers.lean) (`33` public theorems: `20` `[none]`, `13` `[propext]`, `0` `[Classical.choice]`, `0` `[sorryAx]`) and Python finite controls in [code/controls/chunk1_rungs01_controls.py](code/chunk1_rungs01_controls.py).

| `Claim ID` & `Status` | `Holds On (Terms)` | `Lean / Code Receipt` | `Obstructed Inference / Countermodel` | `Provenance & Boundary Link` | `Spine Cross-Ref` |
| --- | --- | --- | --- | --- | --- |
| `GCA-C1-01` (`DERIVED_CONSTRUCTIVE`; `OWE-05` stays `OPEN`) | Discriminated `HostInput α` with a value only in `declaredCarrier a`. `parseMark` returns a `ParsedToken` | `Ch01`: `missing_ne_emptyWord` (`none`), `literalMark_ne_emptyWord` (`none`), `bare_literal_no_carrier_element` (`none`); [test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py) `test_angle_bracket_four_states_separate` | The Python literal-mark result carries zero occurrence positions (`parse_angle_bracket_four_states("<>") = ("literal_mark", ())`) | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §1.1, `WDP-P000-001`, docs/refuted_and_open_register.md (historical; not in current tree) `OWE-05` | `AC-00-01`, `AC-00-02` |
| `GCA-C1-02` (`DERIVED_CONSTRUCTIVE`; ANA-000 admission/folding `OPEN`) | Host-supplied `X : Type`, `D : X -> X -> R`, predicate `Z : R -> Prop` (not an erasing op), offer `against : X → Prop`, local diagonal zero `Z (D x x)` in `noSameness_ne_local` | `Ch01`: `noSameness_ne_local` (`none`), `unadmitted_input_comparable` (`none`), `singleton_nonzero_self` (`[propext]`), `sameness_does_not_entail_eq` (`none`), `distinct_results_can_count_as_nothing` (`none`), `empty_offer_yields_neither` (`none`), `alternatives_change_verdict` (`[propext]`), `nothingness_pairwise_of_symm_trans` (`none`), `nothingness_iff_no_somethingness_of_stable` (`none`) | No `Sameness -> x = y`; `unadmitted_input_comparable` shows no built-in admission gate; `D false true ≠ D true false` under constant `Z`; empty offer yields neither; ANA-000 μ/κ admission/folding contract stays `OPEN` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §1.2, `fm/lean/DifferenceVocabulary.lean`, docs/refuted_and_open_register.md (historical; not in current tree) Tables B & E | `AC-00-05` |
| `GCA-C1-03` (`STRUCTURAL_OBSTRUCTION` / `FINITE_CONTROL`) | `G3` (`ind3`), `nearCm` (`10, 11, 12` cm tol `1`), the two projections on `Bool × Bool`, Q12 update `g = (0, 2, 1)` | `Ch01`: `ind3_refl`, `ind3_symm`, `ind3_not_trans`, `non_transitive_blocks_quotient`, `nearCm_refl`, `nearCm_symm`, `nearCm_not_trans`, `nearCm_blocks_label_quotient`, `horizontal_sameness_independent_of_target`, `fixed_input_zero_can_separate_alternatives` (`[propext]`), `missed_right_switch` (`none`); `test_non_transitive_quotients_blocked_and_mutation_restores`, `test_grok_l6_map_invalidation_exact_six_of_twenty_seven` | `0/27` quotient maps for `G3` and `nearCm`; drop transitivity leaves `Nothingness` with `NoSameness` between `0,1`; `missed_right_switch`; `6/27` bijective survivors on Q12 | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §1.3, `grok_passes_0-4_results.md` §1 & Q12 (`L6`) | `AC-00-06` |
| `GCA-C1-04` (`DERIVED_CONSTRUCTIVE`) | `Diff R` relation on `X`, pair `w : X × X`, `Irrefl R` only where named | `Ch01`: `irrefl_witness_ne`, `selfdiff_consistent`, `symm_selfdiff_consistent`, `meta_diff_without_assertion`, `factors_through_point_iff`, `no_witness_on_subsingleton` (all `none`) | Self-difference stays consistent absent `Irrefl`; subsingleton has no witness; one map from `Unit` hits both named values iff they coincide | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §1.4, `003_u1_genesis/lean4/Derivation/PrimDiff.lean` | `AC-00-07` |
| `GCA-C1-05` (`DERIVED_CONSTRUCTIVE`) | Pointed `D2` (the map preserves the two named endpoints) vs. unpointed `S2` (`Bool` apartness); local refusal on `Bool` | `Ch01`: `D2_aut_rigid` (`none`), `S2_aut_swap` (`[propext]`), `D2_unique_morphism` (`none`), `local_refusal_without_global_irrefl` (`none`) | `S2` has swap automorphism while `D2` is rigid (`id` only); local refusal at `(0,1)` does not require global irreflexivity | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §1.5, `D2_initial_pointed`, `ne_of_local_refusal` | `AC-00-07` |
| `GCA-C1-06` (`FINITE_CONTROL` + `OPEN`) | `000_u0_eschaton/decision_memory/receipt.json` + `reference_review.json`; writes defined as `effect ∈ {"APPLIED", "ACK_MISSING"}` | `check_u0_decision_memory_census` / `test_u0_decision_memory_real_census_and_sensitivity`; `16` total, `13` `Verified`, `4` writes, `9` Verified non-writes, `36` unordered pairs | Reclassifying `ACK_MISSING` drops writes to `3` and pairs to `30`; quiet `"I am"` remains prose-only and `OPEN` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §1.6, `grok_passes_0-4_results.md` Pass 1 | `AC-00-08` |

---

#### 4. Chapter 2 Populated Claims (`GCA-C2-01..06`)

All Chapter 2 Lean claims reside in [lean4/GenesisAtlas/Ch02_FibersAndU1.lean](lean4/One/7.0.GenesisGroundAndFibers.lean) (`35` public theorems: `18` `[none]`, `9` `[propext]`, `1` `[Quot.sound]`, `7` `[propext, Quot.sound]`, `0` `[Classical.choice]`, `0` `[sorryAx]`) and Python finite controls in [code/controls/chunk1_rungs01_controls.py](code/chunk1_rungs01_controls.py).

| `Claim ID` & `Status` | `Holds On (Terms)` (inc. task / class / cost for bounds) | `Lean / Code Receipt` | `Obstructed Inference / Countermodel` | `Provenance & Boundary Link` | `Spine Cross-Ref` |
| --- | --- | --- | --- | --- | --- |
| `GCA-C2-01` (`DERIVED_CONSTRUCTIVE`) | General `report : H -> V`, `answer : H -> S` for collision/uniqueness; finite `Fin n` with `[DecidableEq V]` for constructive factorization | `Ch02`: `factors_implies_fiber_constant` (`none`), `no_decoder_of_collision` (`none`), `history_factor_unique` (`[Quot.sound]`), `factor_not_unique_off_image` (`none`), `findRepPair_complete` (`[propext]`), `evalFromRep_some` (`none`), `finite_fiber_constant_factors` (`[propext]`), `first_lost` (`none`), `doubled_descends` (`none`); `test_finite_fiber_factorization_and_collision` | Legacy `history_report_criterion` used `Classical.choice`; off-image extensions are non-unique; `(true,false)` and `(false,true)` collide in `first_lost` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §2.1, `WDP-P000-004..005`, `WDP-P001-018`, Table D | `AC-01-09`, `AC-04-11` |
| `GCA-C2-02` (`DERIVED_CONSTRUCTIVE`; ordinary homology fenced) | `ChainComplex1` records (types and functions only, no additive chain-group structure), maps commuting with boundaries and preserving zeros, left inverse in degree one | `Ch02`: `retraction_injective_on_cycles` (`none`), `retraction_preserves_nonzero_homology` (`none`), `attachment_kills_cycle_keeping_names` (`none`), `zero_is_nonzero_homology_on_open_loop` (`none`) | `zero_is_nonzero_homology_on_open_loop` shows `0 : Int` satisfies `NonZeroHomology1` when `C2 = Empty`; do not import as ordinary nonzero homology. Changing `C2` to `Int` with `id` makes `1` a boundary | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §2.2, `E-07`, `WDP-P001-007..013`, Table E | `AC-03-02` |
| `GCA-C2-03` (`DERIVED_CONSTRUCTIVE`) | **Task:** separate already-present `(0,1)` on `R2L`. **Class:** declared `Item` lists `validResponse R2L 0 1 δ`. **Cost:** `mu1 δ = δ.length` (item count only) | `Ch02`: `no_insts_no_separation` (`[propext]`), `applyDelta_single` (`[propext]`), `applyDelta_pair` (`[propext, Quot.sound]`), `cost1_insufficient_R2L` (`[propext]`), `validResponse_R2L` (`[propext]`), `reversed_order_fails` (`[propext]`); `test_u1_r2l_minimality_and_mutation_controls` (`0` length-1 valid) | Length `≤ 1` fails (`0` valid); `newInst` before `newForm` returns `none`; empty `insts` cannot separate | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §2.3, `E-03`, `WDP-P000-007` | `AC-00-08` |
| `GCA-C2-04` (`DERIVED_CONSTRUCTIVE`; glyph bridge `OPEN`) | **Task:** separate `(0,1)` on `R2L` at length `2` & `aritySum ≤ 1` vs. `2`. **Class:** `validResponse R2L 0 1 [a,b]`. **Cost:** `(mu1, aritySum)` (two items + unary arity; not endpoint generation) | `Ch02`: `deltaMarkedAlpha_valid`, `deltaMarkedOmega_valid`, `deltaBL_valid`, `deltaBD_valid`, `mu2_unary_unique_R2L`, `markedAlpha_markedOmega_datum_swap_iso` (all `[propext, Quot.sound]`), `uniform_rule_erases_separation` (`[propext]`); `test_u1_r2l_minimality_and_mutation_controls` | `markedAlpha`/`markedOmega` (formerly `U0`/`U1`) are two marked alternatives related by datum swap, NOT foundational `U₀ → U₁`; only `deltaMarkedAlpha` and `deltaMarkedOmega` qualify at `(2,1)` (`deltaBL/BD` at `(2,2)`); `newRuleAll 0` erases separation (`TFQ-0385`); `S(2)->S(3)` fresh-glyph count stays `OPEN` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §2.4, `WDP-P000-008`, `TFQ-0385`, docs/refuted_and_open_register.md (historical; not in current tree) Tables A, C & E | `AC-00-08` |
| `GCA-C2-05` (`DERIVED_CONSTRUCTIVE`) | **Task:** populate both symmetric orientations `(0,1)` and `(1,0)` in binary form on `R2L`. **Class:** valid item deltas. **Cost:** `(3, 2)` witness | `Ch02`: `exchange_delta_cost_3_2` (`[propext]`); `test_u1_r2l_minimality_and_mutation_controls` | Distinct task from one-pair `mu2_unary_unique_R2L`; no minimality theorem for `(3,2)` exchange is claimed here | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §2.5, `grok_passes_0-4_results.md` §2 Pass 3 | `AC-00-08` |
| `GCA-C2-06` (`DERIVED_CONSTRUCTIVE`; routing `OPEN`) | `ContactHistory` fields `covered`, `bypassLoaded`, `bypassReported`, `namedPeer`, `currentSample`, `releasedByChoice`, and `selectedPresent` | `Ch02`: `liveWired_answered`, `warrants_answered_iff`, `list_warrants_answered_iff_dec`, `defeat_tapped_motor`, `defeat_public_cue`, `defeat_earlier_replay`, `defeat_disjoint_pair`, `orbit_coverage_does_not_entail_answered` (all `none`); `test_bypass_contact_defeats_and_single_bit_sensitivity` | Any of `tapped`, `cueStroke`, `replay`, `disjoint` preserves `OrbitCovered` while falsifying `warrants_answered`; external routing/peer stays `OPEN` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §2.6, `02_whose_answer_reached_me.md` | `AC-00-08` |

---

#### 5. Chapter 3 Populated Claims (`GCA-C3-01..06`)

All Chapter 3 Lean claims reside in [lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean](lean4/One/7.1.GenesisCapacityAndHorizon.lean) (`51` public theorems: `22` `[none]`, `9` `[propext]`, `20` `[propext, Quot.sound]`, `0` `[Classical.choice]`, `0` `[sorryAx]`) and Python finite controls in [code/controls/chunk2_sn_endogenous_controls.py](code/chunk2_sn_endogenous_controls.py).

| `Claim ID` & `Status` | `Holds On (Terms)` (inc. task / class / cost for bounds) | `Lean / Code Receipt` | `Obstructed Inference / Countermodel` | `Provenance & Boundary Link` | `Spine Cross-Ref` |
| --- | --- | --- | --- | --- | --- |
| `GCA-C3-01` (`DERIVED_CONSTRUCTIVE`) | Subset `Nodup` lists `W, D, B`; section `u, r` fixing old image; `SnPresentation` vs. tagged repair | `Ch03`: `removeAll_nil`, `removeAll_cons`, `supplied_tag_separates`, `old_image_injective`, `repair_not_implied`, `carrier_card_table_disagrees_with_higher` (`none`), `nodup_subset_length`, `removeAll_nodup`, `removeAll_length`, `observation_not_implied`, `refusal_token_round_trip_changes_input`, `refusal_token_not_recovered`, `answer_transport_free_bits` (`[propext]`), `demand_accounting`, `off_image_not_implied` (`[propext, Quot.sound]`); [test_chunk2_sn_endogenous.py](code/tests/test_chunk2_sn_endogenous.py) `test_sense_three_way_separation_and_table_b_refutations` | Off-image targets/obstructions stay unconstrained; `unconstrainedSectionLift` corrupts `.nonDescent` to `.ground`; `UnrepairedCarrier.higher 0 0` inhabits stage `0`; `4` free extensions on `(1 -> 3)` over `Bool` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §3.1, `WDP-P001-019`, `Paper001.lean`, `SnCarrierDischarge.lean` | `AC-01-02`, `AC-02-02` |
| `GCA-C3-02` (`DERIVED_CONSTRUCTIVE`) | Finite alphabets `Fin n`, `MonoidIso`, `Indecomposable`, `swapFin2` | `Ch03`: `iso_preserves_indecomp` (`none`), `not_indecomposable_long` (`[propext]`), `indecomposable_singleton`, `indecomposable_iff`, `iso_letters`, `fin_pigeonhole`, `unequal_fin_monoids_not_iso`, `swapFin2_involutive`, `fin26_not_inj_into_fin2` (`[propext, Quot.sound]`) | Choice-free `unequal_fin_monoids_not_iso` replaces historical `Classical.choice` (`Table D`); `Fin 26 -> Fin 2` admits no injection | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §3.2, `Table D`, `Paper001.lean` | `AC-01-03` |
| `GCA-C3-03` (`REFUTED` / `STRUCTURAL_OBSTRUCTION`) | `carrierCard`, `baseCard g = 1 + g + 3*g^2`, `snPi0`, `.openStatus` `ImportBox` depth `0` | `Ch03`: `postnikov_preserves_pi0_refutes_sn_tower`, `sn_import_does_not_derive_apart` (`none`), `table_ne_base_stage_zero`, `mss2_ne_s2_base`, `no_alphabet_matches_stages_one_two` (`[propext, Quot.sound]`); `test_sense_three_way_separation_and_table_b_refutations` | `snPi0 0 ≠ snPi0 1` refutes Postnikov tower (`TFQ-0520`); `MSS-2 ≠ S(2)`; `.openStatus` import consistent with empty apartness; `S(2)->S(3)` & 15 seeds stay `OPEN` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §3.3, `TFQ-0520`, `TFQ-0510`, `TFQ-0528`, docs/refuted_and_open_register.md (historical; not in current tree) Table B & C | `AC-01-10`, `AC-02-01` |
| `GCA-C3-04` (`DERIVED_CONSTRUCTIVE`; glyph spelling & tower progress `OPEN`) | `Stage X` (`glyphCount : Nat`, arbitrary `Expr`), `LawfulLift S S'` (`retract_iff`, `zeroCost_surj`, `forget_rep`), external `Resolves`, `WitnessTower` (`stage`, `liftAt` only) | `Ch03`: `not_eliminable_of_obstruction`, `LawfulLift.sectionLaw`, `LawfulLift.embed_inj`, `LawfulLift.retract_off_image_none`, `LawfulLift.preservesPrior`, `no_zeroCost_lift_unit_to_bool`, `oracle_sum_cheat_blocked_by_zeroCost_surj`, `rule1_elimination_nonvacuous`, `repCompat_blocks_obstruction_resolution`, `resolves_blocks_constant_report_on_bool`, `zero_glyph_stage_resolves_bool_identity`, `blind_tower_never_resolves` (all `none`) | `zeroCost_surj` blocks zero-cost smuggling while `rule1` stays inhabited; `zero_glyph_stage_resolves_bool_identity` shows `glyphCount` is declared accounting; `blind_tower_never_resolves` shows `WitnessTower` does not force progress | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §3.4, `gemini/jeremys_insanity.lean` §3, Table E | `AC-01-02`, `AC-01-07` |
| `GCA-C3-05` (`DERIVED_CONSTRUCTIVE`; folding contract `OPEN`) | **Task:** resolve `need`. **Class:** `C.Admissible S' l` (`Resolves need S'`). **Cost:** `l.addedGlyphs` (`g' = g + addedGlyphs`) | `Ch03`: `stuck_not_resolvable` (`none`), `eliminate_not_minimalLift`, `minimalLift_rules_out_zero_cost`, `minimalLift_cost_unique` (`[propext, Quot.sound]`) | The three `EvolutionStep` branches are disjoint and minimal admissible cost is unique per `(S, need, C)`; `eliminate` means zero added glyphs with prior separations preserved and cannot reduce glyphs or fold/merge reports | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §3.5, `gemini/jeremys_insanity.lean` §3, Table E | `AC-01-02` |
| `GCA-C3-06` (`DERIVED_CONSTRUCTIVE`) | **Task:** injectively separate `Fin m`. **Class:** `HasCapacity cap S'`. **Cost:** `cap S'.glyphCount` | `Ch03`: `cantor_no_surjection` (`[propext]`), `bounded_capacity_forces_obstruction`, `capacity_lower_bound_of_resolves`, `pow2_ge_succ`, `backlog_never_zero`, `frugal_delta` (`[propext, Quot.sound]`); `test_capacity_pigeonhole_and_frugal_backlog` | No map `Fin (n+1) -> Fin n` avoids collision; `cap < m` blocks `Fin m` resolution; `pow2 s - s ≥ 1` (`2^n - 1` delta) | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §3.6, `gemini` §3b, `glm` §§0–3 | `AC-01-02`, `AC-01-07` |

---

#### 6. Chapter 4 Populated Claims (`GCA-C4-01..06`)

All Chapter 4 Lean claims reside in [lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean](lean4/One/7.1.GenesisCapacityAndHorizon.lean) (`17` public theorems: `7` `[none]`, `8` `[propext]`, `1` `[Quot.sound]`, `1` `[propext, Quot.sound]`, `0` `[Classical.choice]`, `0` `[sorryAx]`) and Python finite controls in [code/controls/chunk2_sn_endogenous_controls.py](code/chunk2_sn_endogenous_controls.py).

| `Claim ID` & `Status` | `Holds On (Terms)` (inc. task / class / cost for bounds) | `Lean / Code Receipt` | `Obstructed Inference / Countermodel` | `Provenance & Boundary Link` | `Spine Cross-Ref` |
| --- | --- | --- | --- | --- | --- |
| `GCA-C4-01` (`DERIVED_CONSTRUCTIVE`) | Deterministic `DynamicSystem X A P`, `SameReportTree`, open-loop `obsTrajectory` | `Ch04`: `no_static_next_predictor` (`none`), `no_static_next_need_decoder` (`[Quot.sound]`), `sameReportTree_blinds_strategy`, `sameReportTree_iff_obsTrajectory` (`[propext]`) | Equal depth-`(t+1)` report trees blind all depth-`t` strategies and coincide iff action-words of length `≤ t` agree | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §4.1, `gemini` §§2 & 7 | `AC-02-05` |
| `GCA-C4-02` (`DERIVED_CONSTRUCTIVE`) | **Task:** separate `(false,0)` vs `(true,0)` on `horizonSys T`. **Class:** `AdaptiveStrategy Unit Bool Bool d`. **Cost:** depth `d` | `Ch04`: `strict_horizon_separation` (`[propext, Quot.sound]`); `test_horizon_separation_and_one_copy_disturbance_sensitivity` (`T = 0..4`) | Every depth `≤ T` policy collides on `horizonSys T` (`SameReportTree` depth `T+1`), while depth `T+1` resolves `s.1` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §4.2, `gemini` §7 | `AC-02-05` |
| `GCA-C4-03` (`DERIVED_CONSTRUCTIVE`) | Single prepared copy `(z, x, none)` under `compSys` (`mZ` / `mX` erase partner) | `Ch04`: `no_adaptive_strategy_recovers_both_complementary_bits`, `compSys_resolves_single_bit_at_horizon_one` (`[propext]`) | No finite depth recovers `(z, x)` jointly from one copy, though horizon `1` recovers either single bit | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §4.3, `gemini` §7 | `AC-02-06` |
| `GCA-C4-04` (`DERIVED_CONSTRUCTIVE`) | One-copy `disturbSys` on `BitPair` (`bitAt` + complementary bit reset) | `Ch04`: `disturb_erases`, `disturb_pairwise_detectable` (`none`), `disturb_strategy_collision`, `disturb_no_xor_recovery` (`[propext]`); `test_horizon_separation_and_one_copy_disturbance_sensitivity` (`0/128` at depth 2 with erasure) | All `6` pairs are separated in 1 action yet every `ReplyTree` meets a colliding XOR pair (`zeroPair`, `lostInput s`) | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §4.4, `gemini` §11 | `AC-02-06` |
| `GCA-C4-05` (`DERIVED_CONSTRUCTIVE`) | `ambientSys` over `{probe, buildInstrument, inspectA}` on `AmbientState` | `Ch04`: `endogenous_self_improvement_unlocks_A` (`none`), `present_arrangement_blind_to_A`, `structural_limit_B_survives_all_self_improvement` (`[propext]`); `test_endogenous_self_improvement_and_mirror_transversality` | `NoBuildAction` blinds `targetA` while `calibrateAndInspectA` unlocks `s.1`; `targetB` stays collapsed under all `ambientSys` acts | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §4.5, `gemini` §14 | `AC-02-07` |
| `GCA-C4-06` (`DERIVED_CONSTRUCTIVE`) | `MirrorState = Bool × Bool`, `mirrorInv`, invariant `echoRep`, transverse `asymRep` | `Ch04`: `echoRep_inv`, `mirror_pooling_cannot_recover_handedness`, `mirror_transverse_channel_resolves` (`none`); `test_endogenous_self_improvement_and_mirror_transversality` | Pooling `k` copies of `echoRep` collapses handedness `s.2` while `(echoRep, asymRep)` resolves `MirrorState` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §4.6, `gemini` §14 | `AC-02-07` |

---

#### 7. Chapter 5 Populated Claims (`GCA-C5-01..06`)

All Chapter 5 Lean claims reside in [lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean](lean4/One/7.2.GenesisGluingAndBell.lean) (`36` public theorems: `15` `[none]`, `11` `[propext]`, `10` `[propext, Quot.sound]`, `0` `[Classical.choice]`, `0` `[sorryAx]`) and Python finite controls in [code/controls/chunk3_foc_bell_controls.py](code/chunk3_foc_bell_controls.py).

| `Claim ID` & `Status` | `Holds On (Terms)` | `Lean / Code Receipt` | `Obstructed Inference / Countermodel` | `Provenance & Boundary Link` | `Spine Cross-Ref` |
| --- | --- | --- | --- | --- | --- |
| `GCA-C5-01` (`DERIVED_CONSTRUCTIVE`) | `localEdgeValid` on `Fin 3`, `PartialTranslation P₁ P₂`, `Coherent t`, `TransIdent t` | `Ch05`: `coherent_r12_inj`, `coherent_r21_inj`, `one_way_round_trip_not_coherent`, `sharedCore_fst_inj`, `sharedCore_snd_inj`, `r12_inj_with_r21_collapse_not_coherent`, `common_carrier_requires_partial_matching`, `coherent_implies_partial_matching`, `asymmetric_collapse_fails_partial_matching` (`none`), `triangle_local_edges_valid_but_no_global_2coloring`, `partial_coherent_non_total_example` (`[propext]`) | Local pairwise edges or one-way round trips do not force global 2-coloring or `PartialMatching`; mutual `Coherent` forces `PartialMatching` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §5.1, `gemini` §4 | `AC-03-01` |
| `GCA-C5-02` (`DERIVED_CONSTRUCTIVE`) | `evenParity` on `Bool³`, `pathDiff`, `ViewConflict q h f`, `SenderState`/`SenderView` | `Ch05`: `validViewTag_iff_proper_coloring`, `view_conflict_self_loop_blocks_all_tags` (`none`), `even_parity_code_injective_on_first_two`, `sender_view_k2_needs_three_tags` (`[propext]`), `path_cochain_determined_by_diff_and_offset` (`[propext, Quot.sound]`); [test_chunk3_foc_bell.py](code/tests/test_chunk3_foc_bell.py) `test_monodromy_chromaticity_and_cochain_exactness` | `K = 2` fiber size does not bound tags when `ViewConflict` has a triangle (`0/8` 2-tag maps valid; `3` tags pass) | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §5.2, `gemini` §§5–5b | `AC-03-01` |
| `GCA-C5-03` (`DERIVED_CONSTRUCTIVE`) | `ObserverFamily`, `JointRep`, pairwise coherent `t12, t23, t31` on `Fin 3` | `Ch05`: `empty_carrier_vacuously_commutes` (`none`), `triple_monodromy_forces_collapse` (`[propext]`), `joint_adequate_while_each_observer_obstructed`, `pairwise_coherent_triple_monodromy_fails`, `triple_monodromy_no_inhabited_carrier` (`[propext, Quot.sound]`) | Coalition adequacy holds despite per-observer failure; `+1 mod 3` monodromy collapses any inhabited carrier | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §5.3, `gemini` §6 | `AC-03-01` |
| `GCA-C5-04` (`DERIVED_CONSTRUCTIVE`) | `BundleTerms`, `TokenPath`, `NoDrift`, `SubBundle`, `twistedBundle`, `flatBundle` | `Ch05`: `tokenPath_names`, `subBundle_lifts_path`, `flatBundle_has_faithful_carrier` (`none`), `tracking_closes` (`[propext]`), `faithful_iff_noDrift`, `cover_refinement_preserves_drift`, `twisted_no_faithful_carrier`, `twisted_refinement_no_faithful_carrier` (`[propext, Quot.sound]`); `test_monodromy_chromaticity_and_cochain_exactness` | Faithful carrier iff `NoDrift`; cover refinements preserving `SubBundle` preserve twist drift (`0` twisted vs. `2` flat sections) | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §5.4, `gemini` §10 | `AC-03-01` |
| `GCA-C5-05` (`DERIVED_CONSTRUCTIVE`) | `cycle3Delta` on `Fin 3 → Bool`, `pathDiff` | `Ch05`: `cycle3_coboundary_even`, `cycle3_all_true_not_coboundary`, `path_every_1cochain_is_coboundary`, `cycle3_coboundary_iff_even`, `cycle3_single_defect_not_coboundary` (all `[propext]`) | Open path integrates all `(d1, d2)` while `C₃` admits only the `4` even-parity 1-cochains | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §5.5, `gemini` §8 | `AC-03-02` |
| `GCA-C5-06` (`DERIVED_CONSTRUCTIVE` + `FINITE_CONTROL`) | `g : Fin 3 → Int`, `w = (2, 2, 2)` rational check | `Ch05`: `int_cycle3_coboundary_sum_zero`, `int_cycle3_222_not_coboundary` (`[propext, Quot.sound]`); `test_monodromy_chromaticity_and_cochain_exactness` (`path_tree_residual = 0`, `min_l1 = 6`) | Integer coboundary sums vanish, blocking `(2,2,2)`; CH11 `(0,6,4)` minimum stays non-Lean per `Table A` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §5.6, `grok_passes_5_plus_results.md` §1 (`WDP-CH11-P02`) | `AC-02-04`, `AC-03-02` |

---

#### 8. Chapter 6 Populated Claims (`GCA-C6-01..06`)

All Chapter 6 Lean claims reside in [lean4/GenesisAtlas/Ch06_SignedBell.lean](lean4/One/7.2.GenesisGluingAndBell.lean) (`15` public theorems: `7` `[none]`, `8` `[propext, Quot.sound]`, `0` `[Classical.choice]`, `0` `[sorryAx]`) and exact `Fraction` controls in [code/controls/chunk3_foc_bell_controls.py](code/chunk3_foc_bell_controls.py).

| `Claim ID` & `Status` | `Holds On (Terms)` (inc. task / class / cost for bounds) | `Lean / Code Receipt` | `Obstructed Inference / Countermodel` | `Provenance & Boundary Link` | `Spine Cross-Ref` |
| --- | --- | --- | --- | --- | --- |
| `GCA-C6-01` (`DERIVED_CONSTRUCTIVE`) | Nonnegative `w : Assign → Nat`, `chshTerm` | `Ch06`: `chshTerm_pm_two` (`none`), `finite_chsh_bound`, `sumWeighted_chshTerm_decomp` (`[propext, Quot.sound]`) | Every deterministic 4-tuple scores `±2`, restricting nonnegative sums to `[-2·W, +2·W]` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §6.1, `gemini` §8, `EmpiricalModel.lean` | `AC-03-03` |
| `GCA-C6-02` (`DERIVED_CONSTRUCTIVE`) | Positive nonnegative weight `0 < sumWeights w allAssigns` realizing PR correlators `(M, M, M, -M)` | `Ch06`: `pr_box_locally_consistent` (`none`), `pr_box_no_global_distribution` (`[propext, Quot.sound]`) | Individual correlators are locally satisfiable yet blocked globally (`4·M ≤ 2·M`) | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §6.2, `gemini` §8 | `AC-03-03`, `AC-04-06` |
| `GCA-C6-03` (`DERIVED_CONSTRUCTIVE`) | Signed integer weight map `v : Assign → Int` split by `intPosPart`, `intNegPart` | `Ch06`: `int_pos_sub_neg`, `sumInt_eq_pos_sub_neg`, `sumSignedWeighted_eq_pos_sub_neg`, `sumSignedWeighted_chshTerm_decomp` (all `[propext, Quot.sound]`) | Signed weights separate cleanly into two nonnegative CHSH tables | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §6.3, `gemini` §8 | `AC-03-03` |
| `GCA-C6-04` (`DERIVED_CONSTRUCTIVE`) | **Task:** realize PR correlators `(W, W, W, -W)` with total `W`. **Class:** signed `v : Assign → Int`. **Cost:** negative mass `N` | `Ch06`: `pr_box_signed_negative_mass_lower_bound` (`[propext, Quot.sound]`) | Linear bound `4·W ≤ 2·(W_+ + N)` together with `W = W_+ - N` forces `W ≤ 2·N` (`N / W ≥ 1/2`) | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §6.4, `gemini` §8 | `AC-03-03` |
| `GCA-C6-05` (`DERIVED_CONSTRUCTIVE`) | `codexSignedPR σ = 1 + chshTerm σ` on `Assign` | `Ch06`: `pr_box_signed_negative_mass_tight` (`none`); `test_signed_bell_negative_mass_and_five_14_5_separation` | `8` `+3` rows and `8` `-1` rows yield `W = 16`, `N = 8`, attaining equality `2·N = W` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §6.5, `gemini` §8 | `AC-03-03` |
| `GCA-C6-06` (`DERIVED_CONSTRUCTIVE`; Tsirelson `OPEN`) | Scaled tuples `q2Tuple10`, `isoTuple10`, `sec1911Tuple10`, `wignerTuple10`, and cleared integer bounds | `Ch06`: `chsh_14_5_gt_classical`, `chsh_14_5_lt_tsirelson_sq`, `five_14_5_tuples_share_score`, `five_14_5_tuples_pairwise_distinct` (all `none`); `test_signed_bell_negative_mass_and_five_14_5_separation` | Equal `14/5` score does not identify the five objects or construct Hilbert/Tsirelson operators (`OPEN`) | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §6.6, `grok_passes_5_plus_results.md` §1, Table B | `AC-03-03` |

---

#### 9. Chapter 7 Populated Claims (`GCA-C7-01..06`)

All Chapter 7 Lean claims reside in [lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean](lean4/One/7.3.GenesisAuthAndWdp.lean) (`46` public theorems under `v4.33.0`: `18` `[none]`, `17` `[propext]`, `11` `[propext, Quot.sound]`, `0` `[Classical.choice]`, `0` `[sorryAx]`) and Python finite controls in [code/controls/chunk4_auth_wdp_controls.py](code/chunk4_auth_wdp_controls.py).

| `Claim ID` & `Status` | `Holds On (Terms)` (inc. task / class / cost for bounds) | `Lean / Code Receipt` | `Obstructed Inference / Countermodel` | `Provenance & Boundary Link` | `Spine Cross-Ref` |
| --- | --- | --- | --- | --- | --- |
| `GCA-C7-01` (`DERIVED_CONSTRUCTIVE`; `OWE-4264`/`TFQ-0330` `OPEN`) | `FactorsThrough`, `Adequate`, `NoTotalDecider allowed valid`, `AuthorizationTerminal` (`AcceptanceSound`, `RejectionSound`, `TerminalClosed`) | `Ch07`: `total_authorization_requires_adequacy`, `split_fiber_blocks_total_authorization`, `self_receipt_splits_validity`, `self_receipt_blocks_authorization`, `complete_receipt_decides_toy_contract`, `closed_two_sided_terminalization_is_acceptance_complete` (`none`), `acceptance_bit_true_iff`, `acceptance_bit_decides_of_sound_complete`, `no_total_decider_blocks_sound_complete_authorization`, `no_total_decider_blocks_closed_two_sided_terminalization`, `finite_closed_terminalizer_remains_possible` (`[propext]`); [test_chunk4_auth_wdp.py](code/tests/test_chunk4_auth_wdp.py) `test_auth_incompleteness_exact_agent_grid_and_replay_defeat` | `selfReceipt` collapses `Packet` onto `Unit`; `NoTotalDecider` blocks closed two-sided terminalization in `allowed`, while closed Boolean fixture remains inhabited | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §7.1, `authorization_incompleteness_core.lean`, `OWE-4264`, `TFQ-0330` | `AC-03-04`, `AC-04-10` |
| `GCA-C7-02` (`DERIVED_CONSTRUCTIVE`) | **Task:** `exactNeed authNeed` on `agentArena n gate` / `replayArena v n`. **Class:** finite-memory scheduled `Candidate`. **Cost:** `(n, gate, b.slots, t)` (`2<n`, `gate=true`, `2≤b.slots`, `1≤t`) | `Ch07`: `padTree_runs`, `drive_bisim`, `same_under_bisim`, `decodeBool_encode`, `idleSched_mem`, `agent_replay_no_grant` (`none`), `unroll_runs`, `no_call_collision`, `disturb_schedule_no_xor`, `agent_requires_call`, `agent_access_wins` (`[propext]`), `agent_sealed_bisim`, `agent_no_grant`, `agent_requires_memory`, `agent_exact_boundary` (`[propext, Quot.sound]`); `test_auth_incompleteness_exact_agent_grid_and_replay_defeat` (`(3, True, 2, 1)` only; `0` replay wins) | Dropping any one of `2<n`, `gate=true`, `2≤b.slots`, or `1≤t` blocks win (`exact_grid_matches`); unanchored constant replay defeats all `16` grid points | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §7.2, `ASI/OpenTerms.lean`, `gemini` §11 | `AC-03-04` |
| `GCA-C7-03` (`DERIVED_CONSTRUCTIVE`) | `HistoryInterface`, `WorldSource I`, `OpenPolicy I Y`, `AgreeDepth E F d h`, `StepInvariant E F R` | `Ch07`: `runOpen_zero`, `runOpen_succ`, `agree_all_depths` (`none`), `same_decision_of_agree`, `answer_unique`, `persistent_inability` (`[propext]`) | Equal `StepInvariant` across two worlds with `f x ≠ f y` prevents recovery at any finite depth (`¬ RecoversAtAnyDepth E h f`) | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §7.3, `ASI/OpenTerms.lean` (`persistent_inability`) | `AC-03-05` |
| `GCA-C7-04` (`DERIVED_CONSTRUCTIVE`) | **Task:** certify `witnessExhausted` on `witnessSource none b` by step `D`. **Class:** `WitnessSound A p`. **Cost:** query horizon `D` | `Ch07`: `no_finite_certificate_of_open_alternatives` (`[propext]`), `witness_sealed_blind`, `witness_same_prefix`, `witness_retrieve`, `witness_eventually_reads`, `witness_cannot_certify_exhaustion`, `inspect_silent`, `inspect_live`, `witness_exhaustion_by_D_iff` (`[propext, Quot.sound]`); `test_open_terms_exhaustion_threshold_and_capability_triad` (`D=3` vs `4`) | Unbounded address space blocks sound exhaustion certification at every depth; finite certification holds iff `∀ n, A n → n < D` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §7.4, `ASI/OpenTerms.lean` (`witness_exhaustion_by_D_iff`) | `AC-03-05` |
| `GCA-C7-05` (`DERIVED_CONSTRUCTIVE`) | `triadSys` (`readLeft | readRight | setTarget u v`), `steerTo u v`, `VerifierSound` / `VerifierComplete` inspecting `w.1` | `Ch07`: `know_without_certify_gap` (`none`), `accomplish_target_without_knowing_prestate`, `certify_succeeds_with_anchored_witness` (`[propext]`); `test_open_terms_exhaustion_threshold_and_capability_triad` | `steerTo u v` sets `(u, v)` without reading prestate while `ReplyTree` cannot learn `pairXor`; `w.1`-only verification cannot certify `w.2`, while `anchoredCheck` closes both | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §7.5, `ASI/OpenTerms.lean` §4 | `AC-03-05` |
| `GCA-C7-06` (`DERIVED_CONSTRUCTIVE`) | `postCoupledBit _ c = !c`, `postInertBit x _ = x`, plus `[Ch01..Ch08]` `#print axioms` census in [Audit_AllAxioms.lean](lean4/One/7.3.GenesisAuthAndWdp.lean) | `Ch07`: `action_coupled_self_certification_blocked`, `inert_self_certification_succeeds` (both `none`); `test_open_terms_exhaustion_threshold_and_capability_triad` (`coupled_solution_count=0`) | Action-coupled fixed-point equation `c = !c` has zero solutions in `Bool`, while passive `postInertBit` admits `x` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §7.6, `ASI/OpenTerms.lean` | `AC-03-05` |

---

#### 10. Chapter 8 Populated Claims (`GCA-C8-01..06`)

All Chapter 8 Lean claims reside in [lean4/GenesisAtlas/Ch08_WdpInterface.lean](lean4/One/7.3.GenesisAuthAndWdp.lean) (`22` public theorems under `v4.33.0`: `14` `[none]`, `2` `[propext]`, `6` `[propext, Quot.sound]`, `0` `[Classical.choice]`, `0` `[sorryAx]`), audited alongside `Ch01`–`Ch07` in [Audit_AllAxioms.lean](lean4/One/7.3.GenesisAuthAndWdp.lean) and Python controls in [code/controls/chunk4_auth_wdp_controls.py](code/chunk4_auth_wdp_controls.py).

| `Claim ID` & `Status` | `Holds On (Terms)` (inc. task / class / cost for bounds) | `Lean / Code Receipt` | `Obstructed Inference / Countermodel` | `Provenance & Boundary Link` | `Spine Cross-Ref` |
| --- | --- | --- | --- | --- | --- |
| `GCA-C8-01` (`DERIVED_CONSTRUCTIVE`) | `MooreMachine S A O`, horizon word relation `Related M n x y` | `Ch08`: `related_refl`, `related_symm`, `related_trans`, `related_mono`, `word_kernel_agreement`, `factored_report_preserves_related`, `unfactored_report_splits_r0` (all `none`) | Equivalence nests monotonically in `n` and lifts through factored `g ∘ M.obs`, whereas unfactored state readout splits `Related M 0 false true` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §8.1, `dag/derivations/06_wdp` `WD2` | `AC-03-06`, `AC-04-01` |
| `GCA-C8-02` (`DERIVED_CONSTRUCTIVE`) | `AuthorityPacket` `(receipt, jurisdiction, perm, proc, appeal)`, presentation map `q : X → P`, `out : P → Y` | `Ch08`: `same_presentation_same_output`, `four_step_authority_refusal_chain` (both `none`) | Shared presentation collapses output while four separate packets preserve `receipt -> proc -> perm -> appeal` distinctions | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §8.2, `tfq_0588_wdp_ch11_intersubjective_presentation_descent.md`, `WDP-CH14`/`CH15` | `AC-03-06`, `AC-04-10` |
| `GCA-C8-03` (`DERIVED_CONSTRUCTIVE` / `FINITE_CONTROL`) | `chooseNat` sum `1 + 15 + 495 + 4 * chooseNat 22 4` | `Ch08`: `gen_wdp_73_arena_count` (`none`); [test_chunk4_auth_wdp.py](code/tests/test_chunk4_auth_wdp.py) `test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555` (`29771`) | Bounded count (`29,771`) verifies `GEN-WDP-73` arena cardinality without unbounded claims | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §8.3, `GEN-WDP-73` | `AC-03-06` |
| `GCA-C8-04` (`DERIVED_CONSTRUCTIVE`; ceiling `REFUTED`) | **Task:** decide `y` or cover `L : Int`. **Class:** `classifyThickenedAffine c0 c1 eps y`, `N` cells width `≤ 2·eps`. **Cost:** linear bound `L ≤ (N : Int) * (2 * eps)` | `Ch08`: `thickened_affine_far_exterior_decided` (`none`), `thickened_affine_dyadic_covering_bound` (`[propext]`), `thickened_affine_decide0_sound`, `thickened_affine_decide1_sound`, `thickened_affine_boundary_abstains` (`[propext, Quot.sound]`); `test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555` | Overlap/band points yield `.abstainNoRule` and covering stays strictly linear (`L ≤ N·(2·eps)`); fabricated `N^2` ceiling remains `REFUTED` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §8.4, `slice_1_tfq_0581_covering_bound.md` | `AC-03-06` |
| `GCA-C8-05` (`DERIVED_CONSTRUCTIVE`) | `ReceiptStandingModel`, `[DecidableEq X]`, `antisymExcess e x y` on `Fin 3 → Fin 3 → Int` | `Ch08`: `receipt_verification_independent_of_jurisdiction`, `irrefl_cut_iff_observer_separates` (`none`), `antisym_excess_loop_zero`, `antisym_excess_skew`, `antisym_excess_raising_is_coboundary` (`[propext, Quot.sound]`), `carrier_identification_breaks_same23_loop` (`[propext]`); `test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555` | Constant-true validators (`TFQ-0570`) erase standing differences; scalar node gauges are cycle-trivial (`0`), while node identification breaks loop (`1`) (`TFQ-0555`) | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §8.5, `TFQ-0570`, `TFQ-0566`, `TFQ-0555` | `AC-03-06` |
| `GCA-C8-06` (`OPEN`) | `FrontierId` (`13` typed open frontier items) mapped to `FrontierStatus.openObligation` | `Ch08`: `all_frontier_items_remain_open` (`none`); `test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555` (`frontier_count = 13`) | All `13` obligations (`owe05`, `glyphSpellingBridge`, `seeds15Partial`, `genWdpO01..O05`, `owe06Window`, `owe4264`, `tfq0330`, `owe350`, `r7Img10`) stay explicitly `.openObligation` | [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) §8.6, docs/refuted_and_open_register.md (historical; not in current tree) Table C | `AC-03-07`, `AC-04-13` |

---

#### 11. Baseline Registry (Preserved Unmodified)

- **Legacy Claims Tracked Without Modification:** Historical `paper/paper_claim_ledger.md` (`E-01..E-08`, `WDP-P000-*`, `WDP-P001-*`, `PGM-*`, `SN-*`, SHA-1 pinned at `10f3346a48` in docs/provenance_crosswalk.tsv (historical; not in current tree)), [dag/derivations/01_pregenesis/CLAIM_LEDGER.md](../../dag/derivations/01_pregenesis/CLAIM_LEDGER.md) (`522` primary claims), [dag/derivations/03_finite_obstruction/CLAIM_LEDGER.md](../../dag/derivations/03_finite_obstruction/CLAIM_LEDGER.md) (`91` primary claims), and [dag/derivations/06_wdp/README.md](../../dag/derivations/06_wdp/README.md) (`151` primary claims) remain anchored at their historical revisions.
- **Open Obligations Pinned Before Recomposing:** All withdrawn/killed items, refutations, and `OPEN` obligations stay catalogued in docs/refuted_and_open_register.md (historical; not in current tree).

---

#### 12. Claim Hygiene Summary

1. **What it supports:** Populates all `48` canonical claim records (`GCA-C1-01..06` through `GCA-C8-01..06`) bound to all `251` compiled public theorems across [Ch01_GroundAndDiff.lean](lean4/One/7.0.GenesisGroundAndFibers.lean) (`32`), [Ch02_FibersAndU1.lean](lean4/One/7.0.GenesisGroundAndFibers.lean) (`34`), [Ch03_SnMssnCapacity.lean](lean4/One/7.1.GenesisCapacityAndHorizon.lean) (`49`), [Ch04_HorizonAndEndogenous.lean](lean4/One/7.1.GenesisCapacityAndHorizon.lean) (`17`), [Ch05_ObstructionAndGluing.lean](lean4/One/7.2.GenesisGluingAndBell.lean) (`36`), [Ch06_SignedBell.lean](lean4/One/7.2.GenesisGluingAndBell.lean) (`15`), [Ch07_AuthTriadOpenTerms.lean](lean4/One/7.3.GenesisAuthAndWdp.lean) (`46`), and [Ch08_WdpInterface.lean](lean4/One/7.3.GenesisAuthAndWdp.lean) (`22`) (`0 Classical.choice`, `0 sorry`, `0` custom `axiom`s under pinned `v4.33.0`, checked in [Audit_AllAxioms.lean](lean4/One/7.3.GenesisAuthAndWdp.lean); `11/251` pull `Classical.choice` transitively through `v4.35.0` `Init` internals), plus `16` Python unit tests (`7` + `4` + `2` + `3`).
2. **What it does not support:** Machine-checked `1-to-1` claim-ledger/Lean/Python binding script (`Chunk 5`), legacy cleanup (`Chunk 6`+ explicit review), Hilbert/Tsirelson attainment in Chapter 6, CH11 Lean credit for `(0, 6, 4)`, or discharge of any `13` typed `.openObligation` frontier items (`owe05`, `glyphSpellingBridge`, `seeds15Partial`, `genWdpO01..O05`, `owe06Window`, `owe4264`, `tfq0330`, `owe350`, `r7Img10`).
3. **Narrowest defensible claim:** All `48` canonical Chapters 1–8 claim rows hold strictly on their stated `Terms`, verified theorem lists, and Python witnesses, with zero `Classical.choice` on pinned `v4.33.0` and all refutations/`OPEN` obligations intact.
4. **Next test needed:** Commit Chunk 4 after custody & unittest checks, then run Chunk 5 (`verify_atlas_bindings.py` + permanent dual-toolchain Lean CI runner) and Chunk 6 (`docs/` worked appendices + `354`-caller cutover runbook + final `--check-callers` sweep).

## Part X — WDP absorption correspondence (PR #1584)

Historical IDs preserved, not renumbered: `GEN-WDP-01`…`GEN-WDP-75`
(register `atlas/ANA-004-WDP/docs/04_roadmap_and_gaps/genesis_bridge_register.md`),
`WD2-L1`, `WD2-T1`…`WD2-T6`
(`atlas/ANA-004-WDP/docs/01_substantiated/wd2_claim_ledger.md`).
No bare `WDP-001`/`WDP-005`…`WDP-009` claim IDs exist; those strings
occur only inside `GEN-WDP-*`. Surviving owners: primitive difference
`fm/lean/Aleph/1.1.0.0.11.Difference.lean`; MinusOne
`fm/lean/Aleph/0.0.0.0.0.MinusOne.lean`; descent/retraction
`Aleph.Discovery.FiberDescent`; Lift/search
`fm/lean/Aleph/FiniteControlDescent.lean` (TFQM-87); WD2
`1.1.0.0.198.FiniteDistinction`, `1.1.0.0.204.BehavioralQuotient`;
cochain/residual `1.1.2.0.0.Obstruction`; discrete ℓ¹
`0.4.1.3.0`/`0.4.1.6.0`/`0.4.1.11.3` gauge modules. Real ℓ¹
characterization: OPEN FOR FORMALIZATION. Deleted duplicates:
WDP Core/Difference/Descent/Obstruction/Observer/Measurement/
FiniteDistinction/BehavioralQuotient, One 0.0.MinusOne,
One 8.0.WitnessedDifference. Remaining ANA-004-WDP tree (manuscript,
code, other Lean modules, DAG derivations) is UNREVIEWED for deletion
and retained.

---

## Part XI — Research nuggets RN-001–RN-010 integration (2026-12-25)

Source: `experiments/research_nuggets.md` rows RN-001–RN-010 (all ten
removed from that file by this integration; RN-011–RN-030 untouched).
Paper text: `paper.md`, closing section "Research nuggets
RN-001–RN-010: integration and disposition (2026-12-25)". New Lean:
`fm/lean/AlephIR/KernelCongruence.lean` (namespace
`AlephIR.KernelCongruence`; 37 declarations, 23 theorems + 14
definitions/structures), a root of the `AlephIR` library in
`fm/lean/lakefile.toml`. Receipt on the exact integrating tree:
`lean -DwarningAsError=true` exit 0 and `lake build AlephIR` success
(8 jobs) under Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`);
`#print axioms` covers all 37 declarations exactly once, every
footprint empty or ⊆ `{propext, Quot.sound}`, no `sorryAx`, no
`Classical.choice`, no Mathlib import.

| Claim ID | Statement | Status | Evidence | Unresolved / does not establish |
| --- | --- | --- | --- | --- |
| `RN-001` | $O_{\pi,d}(a,b) \iff \pi(a)=\pi(b) \land d(a)\ne d(b)$; an obstruction is a distinction required by a demand but erased by a report. | `OWNED` (no new claim) | `ALEPH-C03`; `Aleph.Obstruction.O` and `O_blocks_factors` in `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` | The nugget's $d$ is the owner's single demand function, not a demand family. Nothing added. |
| `RN-002` | Wiring identity and observational indistinguishability are different relations; neither silently replaces the other. | `DISTINCTION` | `paper.md` Part XI §RN-002; boundary witness `AlephIR.KernelCongruence.agree_not_injective` | No wiring formalism is defined or owned here; no theorem is claimed. |
| `RN-003` | An inscription does not independently determine its interpretation, carrier or relational structure. | `OWNED` in corrected form; label `Formalized` downgraded | `bytes_underdetermine_occurrence` (no axioms) and obligation `OWE-05` (`inscription_underdetermines_floor`: inscription-alone determination *not established*), Part I §1.5 | The unrestricted sentence is a modelling distinction, not a theorem about all inscriptions. A licensed distinction-preserving interpretation stays open (OWE-05). |
| `RN-004a` | For a fixed demand family $d$ and fixed context class $\mathcal{C}$, $\Theta_D = \bigcap_{i,C} \ker(d_i \circ C)$ is an equivalence relation, antitone in demands and in contexts, and preserves each demand when the identity context is admitted. | `KERNEL_CHECKED` | `AlephIR.KernelCongruence.ThetaFam`, `thetaFam_equivalence`, `thetaFam_antitone`, `thetaFam_context_antitone`, `thetaFam_preserves` (all axiom-free) | Fixed context class is a hypothesis throughout; heterogeneous-codomain families are handled per demand at the relation level (see RN-005 scope). |
| `RN-004b` | For $\mathcal{C}$ = the word contexts of an operation set $G$, $\Theta_D$ is the largest $G$-congruence preserving $D$; the quotient by $\Theta_D$ is the coarsest adequate compositional representation. | `KERNEL_CHECKED` (this presentation) + prior owners for the single-observation form | `AlephIR.KernelCongruence.CtxOf`, `thetaFam_congr`, `thetaFam_largest` (axiom-free); cross-referenced owners: `AIR-C02`, `DA-01` (`One.Future.mergeable_greatest`, `futureReport_greatest_five`), `fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean`, `AlephIR.MarkedPartition.universal_coarsest` | Total operations only (contexts are total functions). No cost bound for computing $\Theta_D$ (see RN-007). Owners are cross-referenced, not copied. |
| `RN-004c` | The nugget's claim with the context class unspecified, or read as all functions $\alpha \to \alpha$. | `REFUTED` as stated | `AlephIR.KernelCongruence.thetaFam_univ_collapse` (axiom-free): with all functions as contexts and one separating demand, $\Theta_D$ is equality, so the "coarsest representation" is the carrier itself | Refutes only the unspecified/all-functions readings; RN-004b is the surviving scoped claim. |
| `RN-005` | For fixed contexts, $\Theta_{D_1 \cup D_2} = \Theta_{D_1} \cap \Theta_{D_2}$; additional demands can only refine the semantic quotient. | `KERNEL_CHECKED` (elementary) | `AlephIR.KernelCongruence.thetaFam_union` (axiom-free); corollary `thetaFam_antitone` | Formalized for families over a common codomain; the heterogeneous form is the same identity at the level of relations. No law is claimed when the context class changes with the demands. |
| `RN-006` | Kernel equivalence does not preserve every structural property of a report: equal factorization behaviour need not imply equal images or additive structure. | `KERNEL_CHECKED` (finite witness) | On `Bool × Bool → Fin 4`: `repF_repG_same_kernel`, `repF_attains_one`, `repG_never_one`, `repF_repG_range_ne`, `repG_additive`, `repF_not_additive` (footprints ⊆ `{propext}`) | Holds on the named carrier/codomain/additions. No classification of preserved properties is claimed; factorization through the kernel quotient is preserved by definition and is not contradicted. |
| `RN-007` | A canonical semantic normal form need not be computationally efficient; semantic minimality and computational minimality are separate obligations. | `DISTINCTION` | `paper.md` Part XI §RN-007; `AIR-C02`'s splitting bound counts block increases, not time/space | No complexity claim, in either direction, about any particular normal form in the estate. |
| `RN-008` | Minimal joint representation need not equal minimal independently composable representation. | `KERNEL_CHECKED` (verified finite witness, built here; the nugget's claimed witness was not located in the estate) | On `Bool × Bool` with demand $C(a,b)=(a==b)$: `agree_not_injective`, `agree_attains` (joint minimum 2 classes) vs `composable_injective`, `composable_pair_injective`, `composable_no_unit` (composable codes distinguish all 4 joint inputs); footprints ⊆ `{propext, Quot.sound}` | This carrier and demand only. RN-028 (quaternion comparison) is a different witness with its own evidence and is not restated. |
| `RN-009` | An optimal compression of a completed computation need not adequately represent its independently evolving components. | `DISTINCTION` (principle) | `paper.md` Part XI §RN-009; finite mechanism = RN-008 witness | No claim about Woland's runtime or any concrete compressor. Vacuous where components have no independent future demands. |
| `RN-010` | Reconstructive Lift exists iff identical retained receipts and evidence determine isomorphic required refinements. | `REFUTED` as stated | Countermodel `AlephIR.KernelCongruence.no_complete_lift_in_countermodel` + `unit_not_bij_bool` (both axiom-free): refinements `Bool`/`Unit` under one constant receipt admit no bijection, while a mere choice-of-type lift exists trivially. "Isomorphic" was undefined in the nugget; read here as explicit bijection (`Bij`), the weakest carrier-level reading | Refutes the stated iff. Whether any concrete Aleph IR receipt format has a receipt-complete lift is open per format and is not claimed. |
| `RN-010-C` | Corrected conditional: if two required refinements are both in bijection with one common target — in particular a receipt-complete lift's value at their common receipt — then they are in bijection with each other. | `KERNEL_CHECKED` (elementary by design) | `AlephIR.KernelCongruence.bij_of_common_target` (axiom-free) | The content is the receipt-completeness hypothesis, which RN-010's countermodel shows can fail; it is not a consequence of a lift merely existing. |

---

## Part XII — Foundational Consolidation: BAOL, UAWD, Two Rules, WDP Nucleus, Operad Boundaries & Anhypostatic Frontier (2026-12-25)

**AuthorityEffect:** None. **Toolchain:** `leanprover/lean4:v4.35.0` (`lake build One`, 106 jobs, exit 0; `fm/lean` WDP migration build exit 0). Zero `sorry`, zero `admit`, zero new custom axioms, zero `Classical.choice` across all 69 new theorems in `One/000`–`030`. Classifications follow the consolidation rubric: `PROVED` / `FINITELY CHECKED` / `ASSUMED` / `CONJECTURED` / `REFUTED` / `UNDERDETERMINED` / `UNCOMPILED` / `REDUNDANT`.

| Claim ID | Statement | Status | Canonical Lean Owner & Axioms (`v4.35.0`) | Does NOT Establish / Excluded Scope |
|---|---|---|---|---|
| `CONSOL-EQ-01` | `One.Kernel.{O,Factors,Joint}` coincide definitionally with `Aleph.Obstruction.{O,Factors}` and `Aleph.Refinement.Joint`; `FiberConstant` coincides with `AuthorizationIncompleteness.Adequate` on `Bool`. | `PROVED` | `One.FoundationalEquivalences.{one_O_iff_aleph_O,one_factors_iff_aleph_factors,one_joint_eq_aleph_joint,fiberConstant_iff_authAdequate}` (axiom-free) | Does not derive any of these definitions from `One.Fence` or `MinusOne`. |
| `CONSOL-EQ-02` | `One.Dual.Observer X A` is in bijection with `OmegaCodex.ZeroEquivalence.Kernel X A`, preserving `ZeroRel`. | `PROVED` | `One.FoundationalEquivalences.{observer_zeroKernel_left_inv,observer_zeroKernel_right_inv,observer_zeroRel_iff_kernel_zeroRel}` (axiom-free) | Does not supply a metric, topology, or non-empty carrier. |
| `CONSOL-EQ-03` | `Aleph.Dynamics.Future` equals `AlephIR.KernelCongruence.ThetaFam` for a single demand over unary word contexts `CtxOf (unaryGen step)`. | `PROVED` | `One.FoundationalEquivalences.dynamics_future_iff_thetaFam` (axiom-free) | Does not extend to multi-port contexts (separated by `RR-8`). |
| `BAOL-01..06` | `ReportDecoder.decoder_preserves_fibers` is a corollary of `One.Kernel.fiberConstant_of_factors`; empty-source control separates `FiberConstant` from total `Factors`; `directedEdge` separates irreflexive distinction from symmetric apartness and `O`. | `PROVED` | `One.FoundationalEquivalences.{decoder_preserves_fibers,finite_collapsed_no_decoder,empty_source_fiber_constant_not_factors}` (axiom-free); `{irrefl_not_symm_witness,directedEdge_not_O}` (`[propext]`) | Does not rule out quotient descent on realized fibers when `report` is surjective. |
| `BAOL-07..10` | Executable finite search `findObstructionList` is sound and complete on explicit finite lists; vacuous implication `False → C` and `interpretation_underdetermination` mark the Outside-Lean boundary. | `PROVED` / `FINITELY CHECKED` | `One.HostCommitmentsAndBoundary.{findObstructionList_some_sound,findObstructionList_none_complete,bool_collapsed_exec_witness,bool_identity_exec_clear,vacuous_premise_soundness_gap,interpretation_underdetermination}` (all axiom-free) | Finite lists only; does not make classical `total_factorization` computable. |
| `BAOL-15` | Deterministic-local PR-box bound: no `f, g : Bool → Bool` satisfies `bxor (f x) (g y) = (x && y)`. | `PROVED` | `One.LiftForgetAndOperadBoundaries.no_local_pr_box` (`[propext]`) | Does not rule out stochastic hidden-variable models or establish quantum theory. |
| `UAWD-003` | Two non-vacuous relational models (`collapse`, `split`) separate recovery; residual repair needs at least 2 codes (`Bool`, not `Unit`/`Empty`); `RawTerm` represents stuck terms explicitly. | `PROVED` / `FINITELY CHECKED` | `One.LiftForgetAndOperadBoundaries.{finite_underdetermination,residuals_injective,minimal_residual_repair}` (axiom-free), `{raw_roundtrip,raw_read_pub_stuck}` (`[propext]`) | Finite 2-role model only. |
| `UAWD-SPK` | `mSep`, `mCol`, `mSwap` are pairwise non-isomorphic; no transitive safe equivalence contains both `eq1` and `eq2` on `Tri`. | `PROVED` | `One.LiftForgetAndOperadBoundaries.{mSep_not_iso_mCol,mSep_not_iso_mSwap,mCol_not_iso_mSwap}` (axiom-free), `no_upper_safe_eq` (`[propext]`) | Does not classify all possible `M0Model` structures. |
| `UAWD-RR5` | On a unary signature with `F ∘ L = id`, `Pairable` collapses `α` to a subsingleton; `(TotalCut, AssocCut, ExchangeCut, ContextL)` are independent. | `PROVED` | `One.LiftForgetAndOperadBoundaries.pairable_subsingleton` (axiom-free), `cut_laws_independent` (`[propext, Quot.sound]`) | Does not obstruct multi-port binary signatures. |
| `UAWD-RR6` | Residuals compose as `(RG ∘ F, RF)`; minimal residual alphabet size is not multiplicative (`m(F)=m(G)=2`, `m(GF)=2`). | `PROVED` | `One.LiftForgetAndOperadBoundaries.residual_comp` (axiom-free), `residual_capacity_non_multiplicative` (`[propext]`) | Finite composition witness only; does not construct minimal canonical labels. |
| `UAWD-RR8` | On 3 elements, binary context `bin3 x z0` separates states indistinguishable under all unary iterations of `step3`. | `PROVED` | `One.LiftForgetAndOperadBoundaries.binary_breaks_unary_on_three` (`[propext]`) | Does not characterize general multi-port complexity. |
| `UAWD-A29` | Any 1-color operad with a binary op and total substitution inhabits every arity `k + 1 ≥ 1` and admits no finite cover. | `PROVED` | `One.LiftForgetAndOperadBoundaries.{A29_one_color_binary_operad_infinite_arities,A29_no_finite_cover}` (`[propext, Quot.sound]`) | Does not rule out finite colored operads where typing blocks self-composition. |
| `UAWD-A30` | Multi-input demand with non-composable colors `{c, d}` admits non-isomorphic binary hom-sets (`Unit` vs `Bool`). | `PROVED` | `One.LiftForgetAndOperadBoundaries.A30_non_iso_binary_hom_sets` (axiom-free) | Does not rule out uniqueness under additional symmetry/interchange terms. |
| `TWO-RULES-RR10` | Lexicographic rank `(remaining_capacity, |O|)` gives constructive `Acc` termination; monotonicity, confluence, progress, repair-order independence, and minimality are independent. | `PROVED` | `One.TwoRulesObstructionAlgebra.{lexAcc,moveDecreases,moveTerminates,extension_can_destroy_protected_demand,fork_terminates,fork_not_confluent,termination_not_progress,progress_not_termination,repair_order_not_confluent,confluent_allows_nonminimal_step}` (all axiom-free) | Does not decide repair existence (exhaustion guard remains an explicit proof obligation). |
| `TWO-RULES-AB33/34/36` | Warrant does not entail authority (`AB33`); demand replacement ≠ obstruction removal (`AB34`); `no_least_repair`; `pq_locally_irreducible_not_card_min`; `pqr_locally_irreducible_not_inclusion_minimal`. | `PROVED` | `One.TwoRulesObstructionAlgebra.{warrant_does_not_entail_authority,demand_change_ne_obstruction_removal,no_least_repair,pqr_locally_irreducible_not_inclusion_minimal}` (axiom-free); `tri_*`, `pq_*` (`[propext]`) | Finite Boolean-profile classes only. |
| `WDP-NUC-01` | Seven zero-Mathlib WDP Lean modules (`FiniteStateEffectReadout`, `DistinctImageCompletion`, `QuantumImports`, `CARResponseWitness`, `TrotterCharPoly`, `WdpSyntax`, `WdpParser`) migrated to `fm/lean/Math/WitnessedDifference/`, fixing broken import in `FiniteProcessComposition`. | `PROVED` / `FINITELY CHECKED` | `fm/lean/Math/WitnessedDifference/*` (Lean `v4.35.0`, zero `sorry`, zero `Classical.choice` in `FiniteStateEffectReadout`) | Does not migrate the 12 Mathlib-dependent companions retained in `atlas/ANA-004-WDP/`. |
| `ANHYP-01` | Single-use `Unit` warrant refutes Round 1's 2-inscription necessity claim; `ind3` ≠ `ID`; untagged joint Boolean unsatisfiable while tagged `Bool × Bool` succeeds; refusal ≠ negation (`AB32`); `a ★ b = !a` is non-associative and has no left identity (`AB41`). | `PROVED` (controls only) | `One.HostCommitmentsAndBoundary.{single_use_unit_warrant_unique,ind_ne_id_witness,not_ind_implies_ne_witness,left_local,right_local,untagged_joint_impossible,tagged_joint_exists,refusal_ne_negation,oneshot_non_assoc_witness,oneshot_no_left_identity}` (all axiom-free) | Controls only; **Anhypostatic Calculus itself remains `UNRESOLVED` / `NAME FIXED BUT CALCULUS NOT EARNED`.** |
| `ANHYP-02` | Finite alignment obstruction (`AC-2`, generalizing `v003.md` `<AB><CD>`): for two finite contexts with $n$ distinguishable, symmetrically presented constituents and all bijective alignments initially admissible, there are $n!$ alignments and any exact deterministic report distinguishing them requires $B_{\min} = \lceil \log_2(n!) \rceil$ bits ($n=2\to1, 3\to3, 4\to5, 5\to7, 10\to22$). | `PROVED` (prose pigeonhole application of `O`) | Application of `Aleph.Obstruction.O` / `One.Kernel.O`; source `anhypostatic_calculus/v003.md` + Rounds 1–4 review | Establishes cross-context discrimination capacity only; does **not** establish physical persistence, a persistent checker, `AC-0` (representation), or `AC-1` (recognition). Not yet Lean-compiled in `One/`. |
| `UAWD-006-INDEF` | Proposed primitive "indeficiency" (`the_universal_algebra_of_witnessed_distinction/006`). | `REDUNDANT` / `REFUTED` | Recorded in `MIGRATION_LEDGER.md` | Subsumed by existing underdetermination/closure notions (`R0`–`R7` ladder). |
