# ANA-666 — Unified claim ledger

**AuthorityEffect: None.**

The three component ledgers retain their original claim IDs, status vocabulary, evidence, and unresolved obligations. No historical status is promoted by consolidation.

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
| `ONE-EXT-LATER` | On a supplied finite code, every binary demand factors through the code on realized codes if and only if the code is injective. A merge has the indicator of one merged point as a separating demand. Admitting that demand is a further commitment. | `FINITE_HOST` | [`lean4/One/Core.lean`](lean4/One/Core.lean) `One.Kernel.every_binary_demand_factors_iff_injective` (absorbed from the former standalone `lean4/LaterDemand.lean`; bridge `AlephIR.later_demand_absorbed`). Historical standalone axioms: `propext`, `Quot.sound`. Counts \((1,0,0,1)\) and \((2,0,0,2)\) share a kernel and differ as values. | Not a consequence of the saying. Not in the twelve-reading census. The saying supplies neither the source nor the demands. |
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
| `ALEPH-C01` | The Lean layer is `fm/lean/Aleph` with aggregate `fm/lean/Aleph.lean`. Normal forms and IR already have first seats under it, and further layers of both remain to be built. | `OPENED` | Directory census; `Aleph.lean` has no `NormalForms` import; `NormalFormsCore.lean` imports `Aleph.«0.0.0.0.4.Refinement»`; ANA-667, `omega_engine_one_aleph_ir`, `src/aleph/ir` | Lake and Cargo receipts for those seats; the further layers |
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
| `ALEPH-C14` | Observational equivalence of finite families agrees with equality of constructive closures for every pair if and only if \(\mathrm{cl}_\Omega(A)=\{r:r\preceq_D A\}\) for every finite \(A\). On \(\mathbb N_0^3\), with constructors \(0,1,+,\odot\), \(U=\{100,010,001\}\) and \(V=\{200,020,002\}\) share both readout kernels, while \(010\in S(U)\) and \(010\notin S(V)\). From \(\{110,101\}\), multiplication builds \(100\), which those two tests do not recover. | `CHECKED` | [docs/observation_construction.py](docs/observation_construction.py) with tests split into [docs/test_observation_construction.py](docs/test_observation_construction.py) (final repair 2026-12-17: the six `test_*` functions were concatenated into the module with a mid-file `__future__` import and self-import, so it did not parse as committed; implementation/tests now separate, misplaced imports removed, three degenerate tests added; `py_compile` exit 0, 9/9 pass run directly, pytest not installed in the checking environment). Capped certificate for \(010\notin S(V)\): 9 triples in a 12-state box. Box counts \(55,125,35\) for \(W,U,V\). | Not a declaration in `fm/lean/Aleph`. No `lake build`. The general biconditional is the comparison of \(A\) with \(A\cup\{r\}\) in the manuscript. The \(128\)-family regression does not quantify over every input in \(\mathbb N_0^3\). `factors_iff_recoverable_and_nonempty_of_nonempty_report` is not restated. No characteristic-wide canonicality dichotomy. Subtraction is outside the cap. |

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
| `AIR-C01` | Five-state module-path boundary witness: `[A, "B.C"]` and `[A, B, C]` flatten to `A.B.C` yet yield distinct `parent` outputs (`A` vs `A.B`); agreement of `flatten` through three parents is equality on these five paths. | `FINITELY CHECKED` | [lean4/ComponentBoundary.lean](lean4/ComponentBoundary.lean) on Lean 4.33.0; `src/aleph/ir` crate `aleph-ir` (`cargo test --offline`, 3 passed); `omega_engine_one_aleph_ir/tests/test_component_boundary.py` (3 tests OK). `stableBit_iff_eq`, `sole_flatten_collision`, `flatten_collision`, `parent_separates`, `parent_displays`, and `display_hit` depend on no axioms. `flatten_lands` depends on `propext`. | A real Lean module resolver is still unchecked: quoted components in imports, package identity, search paths, and ambiguous imports. |
| `AIR-C02` | Fixed-terms coarsest stable quotient theorem: for carrier $X$, observation $O$, and total deterministic operations $G$, $x \sim y \iff \forall w \in G^*, O(w(x)) = O(w(y))$ is the unique coarsest stable equivalence preserving $O$, and finite splitting makes at most $\lvert X \rvert - \lvert X / \ker O \rvert$ strict block increases. | `PAPER_PROOF` + formalized by reference | [paper.md](paper.md#part-iii-aleph-ir); computable bound and decided relation owned by `fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean` (`finite_refinement_bound`) and ANA-051 `PFP016FutureFaithfulness.lean` (`sameFuture_joint`, `mergeable_iff`) — cross-referenced, not copied | State explicit partiality/frontier terms separately; do not duplicate the owners here. |
| `AIR-C03` | Architecture and wire contract decisions B1–B6 (refiner schema v1 with hash-linked unsigned `EpochReceipt`, prospective B3 threshold hypotheses, `omega_codex` root Lean 4.33.0 shard targets). Production Rust is `src/aleph/ir`, package `aleph-ir`. The application remains `omega_engine_one_aleph_ir`. | `DESIGN_DECISION` | [paper.md](paper.md#part-iii-aleph-ir) | The separate `fm/aleph_refiner` proposal is not the location in use. Schema v1, the MDL scorer, and the six-target shard are not implemented. |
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
