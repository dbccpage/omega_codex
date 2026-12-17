# Aleph | What survives a change of report?

## 1. Declaration ledger

**PROVED** For fixed finite partial dynamics, the coarsest faithful kernel is computable. Its fixed points are exactly the stable reports. **Two protected demands can be normalized independently and the results intersected.** This lets Omega reuse a previous result when a demand is added. **REFUTED** The kernel alone determines which additive defects can be lifted. Keep the actual map for that question.

**CHECKED scope.** [Omega Codex base fa128c8](https://github.com/dbccpage/omega_codex/tree/fa128c8ff82898594fe2bd771ab77a6b38ca831a). Inspected 17 Lean inputs and three notes, 503,598 lines including duplicated material. The ledger names selected declarations. PROVED means Lean replay of the indicated results, CHECKED includes source inspection or finite calculation, ASSUMED names inputs, REFUTED gives a counterexample, CONJECTURE marks open targets.

Under `atlas/papers/000_anomalon_cosmos`, S denotes `ANA-051-PFP-SYMGAME/lean` and O denotes `ANA-666-ONE-AND-ALEPH/lean4/One`. The two parts of `AlephIR2.lean` are S/normal_forms/AlephIR.lean and O/AlephIR.lean. Uploaded `SymbolGame.lean` joins S/SymbolGame.lean with S/PFP.lean material starting at GenesisBalance. O/Aleph.lean follows the separate TOECrosscheck opening. That opening and `TOEV0Seed.lean` have no confirmed standalone owner here. The seed was run separately. The two merged files overlap on ProtectedAnswerTransport and SnCarrierPfp. They were searched as source indexes. The live Pfp and ObservationalAdequacy modules are under `fm/lean/Aleph`. The separate bridge is `fm/lean/Math/ProjectionObstruction/AlephBridge.lean`.

| Structure | Existing declarations and terms | Safe identification or boundary |
|---|---|---|
| Distinction | O/Core, `One.Kernel.Witnessed`, `witnessed_ne`, `Cert.toWitnessed` | An irreflexive edge separates endpoints. A report collision also needs equal reports and unequal demanded answers. Erasing those data loses the obstruction. |
| Factorization | `One.Kernel.Retains`, `Aleph.Discovery.Pfp.Refines`, `AlephIR.KernelRefines`, `SymbolGame.FiberConstant` | **PROVED** `Replay.kernel_agreement` by definitional equality at common types. Kernel inclusion composes. `joint_least` gives the least static refinement. |
| Decoder | `One.Kernel.realized_fiber_decode_iff`, `total_factorization`, `One.LocalCuts.permission_matters` | Quotient lift uses fiber constancy. Classical total decoding additionally needs surjectivity or inhabited answers. A permitted decoder must also pass its policy. |
| Observer | `One.Dual.Observer.zeroSetoid`, `Aleph.Models.Cosmos.g3_not_transitive` | Zero must be an equivalence. Tolerance connects 10 to 11 and 11 to 12 while separating 10 from 12. Taking transitive closure changes the answer. |
| Continuation | `Aleph.Dynamics.largest`, `mergeFeasible`, `WitnessedDifference.GenerativeHistoryCompression.greatest_question_preserving_congruence` | Total right actions use suffixes. Parallel typed histories require all legal left and right contexts. No automatic reduction to right actions. |
| Refusal | `PFP.Rewriting.Future`, `AlephIR.SymbolGame.partialAutomaton`, `SymbolGame.Stable`, `Pfp.Stable` | **PROVED** `Replay.refusal_agreement` for the first two. SymbolGame pairs successful results with natural costs. Pfp also protects labels and exact rational enabled costs. |
| Retraction | `PFP.Rewriting.Section.image`, `cancel`, `composite`, `nonDescent_iff`, `SymbolGame.LiftForget.oldImage` | Exact image gives partial inverse and refusal off image. Left cancellation alone leaves off-image behavior free. |
| Extension | `OmegaEngine.TwoRules.Extension`, `ProtectedAnswerTransport.transition_square_not_implied_general`, `snRetract_nonDescent_iff` | Preservation of successful repairs is one-way. Injectivity, reflection, and commutation with old operations each need terms. External transport inspected at source. |
| Retention | O/Aleph, `Aleph.Erasure.Cl`, `complete`, `trimSafe`, `optimal` | Facts and rules form the stock. Live proof trees support retained conclusions under the safety hypotheses. Trimming need not minimize. Optimization ranges over a supplied list and price. |
| Defect | `One.Dual.Cycle.ir1_does_not_determine_ir2`, `OmegaEngine.min_residual_eq_abs_curl`, `SymbolGame001.Graph.phi_zero_iff_exact` | Integer image obstruction, triangle optimum and positive-weight zero residual have different terms. The graph file and `ProjectionObstruction.AlephBridge.three_edge_exact_iff_anchored` were source checks only. |
| Rewriting | S/GrammarRewriting, `PFP.Rewriting.newman`, `path_preserves_future`, O/Core `One.Dual.Words.allModels` | Rank decrease plus local joins gives confluence. Semantic soundness needs step invariance. Word normalization classifies equality across all models satisfying forget after lift equals identity. |
| Evidence | `PFP.S5.genesis_receipt_is_unverified`, `Supplement.B0.SymbolGame.boundedSession_all_returns_replay`, `OmegaEngine.receipt_without_grant_has_no_standing` | A trace, a checked proposition, and a grant are separate. `HostReplay.no_false_acceptance` requires the supplied checker's soundness. |
| Syntax | `PFP.Rewriting.Packet`, `SymbolGame.Packets.Packet`, `SymbolGame.Grammar.suffixes_sound` | Grammar shape, payload constraints and token recognition differ. A recognized suffix does not type a continuation. |
| Generation | O/Aleph `Aleph.Algebra.Gen`, `saturation`, O/Consolidation `finiteUse` | Pointwise natural generators, zero, one, addition and multiplication admit target-capped saturation and finite support. This supplies neither arbitrary typed holes nor theorem synthesis. |

## 2. Minimal dependency DAG

```mermaid
flowchart TD
 W["Witness and report"] --> K["Kernel inclusion"]
 K --> J["Joint demand"]
 J --> T["Stable future kernel"]
 A["Partial action and cost"] --> T
 T --> G["Omega replay"]
 P["Typed word and decoder"] --> G
 W --> M["Actual coboundary map"]
 M --> R["Image witness or residual"]
 R --> G2["GBQNF routing"]
```

The edges express mathematical dependency. The cochain route is separate from the executable word gate. Retention and authority constrain what a caller may do with either result.

## 3. One semantic IR with two readouts

**ASSUMED** Supply the local states `Fin m`, actions `Fin k`, deterministic partial step, state label, protected report q and rational cost on enabled edges. Labels and reports have decidable equality. No ambient state space or positivity hypothesis enters refinement. Use the existing `FutureTable`. The only word constructors are empty and action followed by word. A request selects merge or a proposed distinguishing word.

**Translation and semantics.** A finite report uses zero actions and label q. A total action returns `some`. A partial action preserves `none`. Convert natural edge costs by exact inclusion. Pack simultaneous demands as a product. Running a word yields the optional endpoint report and optional sum of costs. Refusal gives two absent values. Prefixes are separately observable. Empty acts by identity at cost zero. Concatenation binds partial results and adds successful costs. These are semantic adapters, with no claim of a general Lean front end.

**PROVED normalization.** Write \(K(q)\) for equality of q and \(N_T(q)\) for the relation decided by `sameFuture`. Start with q. At each split retain the old signature and label and, per action, the successor signature and enabled cost or refusal. At depth \(d=m-|q(X)|\) compute equality of signatures.

- `finite_refinement_bound` finds adjacent equal kernels by d for any refining sequence with changing decidable output types. Each strict refinement adds a class. `finite_fixed` makes this persistent for the actual Pfp iterates using `stabilized_refineReport_coarsest` and `faithful_refines_refineReport`.
- `mergeable_iff` identifies exactly those pairs merged by some stable refinement of q. Thus N is the greatest stable equivalence contained in K. It contracts kernels, is monotone by inclusion of feasible refinements, and is idempotent by stability of its output. `stable_iff_fixed` proves the fixed-point test.
- **New composition law in this patch** — `sameFuture_joint` proves \(N_T(q,p)=N_T(q)\cap N_T(p)\). Project a joint witness in one direction and pair two stable witnesses in the other. No label-coverage premise. The table, action meanings and costs must agree. For a stored pair matrix this update uses one Boolean conjunction per ordered pair after computing the new demand's matrix.
- If q determines the label, `sameFuture_iff` and `horizon_complete` identify N with equality of both readouts on every word, already decided by lengths at most d. The first-letter cost cancels from successful suffix comparisons. Refusal is matched before cancellation.

**Reconstruction and loss.** For fixed state identifiers the Boolean matrix is a canonical invariant of the resulting partition. On its classes, pick any member to read q, label and enabled cost and to project the successor. Stability makes these independent of the member. Total decoding outside the image needs additional terms. Retain a dictionary and transition data for literal recovery. A kernel forgets names, multiplicities inside a quotient without its projection, disabled costs, internal history, proofs and grants. Even singleton constant reports 0 and 1 share a kernel. The suggested unanimous-fiber relation also loses the order of conflicting Boolean values inside a collapsed pair. An actual additive map must remain available for image questions.

**Wire and execution.** S/SymbolGame uses `Glyph`, digits 0–9 and A–Z, plus angle brackets. A word of n actions costs n+2 ASCII bytes. Empty uses the ground packet `<>`, nonempty uses an atom. `readDigit_payload`, `word_roundtrip` and `word_preserves` cover all lengths and every typed word readout. `futureGate` fixes k=36, takes T, q and label coverage explicitly, and treats outer `none` as a merge request. `word_replay` checks exactly the proposed separating word. Malformed text never reaches the checker. The word does not encode the table, pair, merge tag, evidence or permission. PFP.S35.Gamma38 token numbers, MSS-n prefix operators in `src/omega_engine/symbol_game/src/mssn_tower.rs`, named EBNF starts and S(n) typed sections require separate interpretation. No global wire equivalence is claimed.

## 4. Normal-form audit

**CHECKED** The ANA-005-SMPLX root index has 121 distinct IDs. S/normal_forms gives 92 in `NormalForms.all_contracts_count_92`, 27 in `AlephIR.nfCatalog` and 17 in `sqlContractInventory`. These inventories overlap. The ANA-004-WDP YAML contracts and `dag/taxonomy/normal_form_sources.tsv` keep separate obligations, including OWE-7300/7301, 7305 and 7325/7326. This patch changes no registry status.

| Contract | Decision and exact limit |
|---|---|
| BQNF | Existing. `bqnf_update_preserves_quotient` uses boundary commutation. `bqnf_cache_matches_full_update` also charges exact cache maintenance. The Rust `process_bqnf_incremental_repair` floating arithmetic needs a separate correctness argument. |
| GBQNF | **Strengthened, PROVED** `gbqnf_exact_witness_repairs`. For nonzero ω with supplied α the router returns Repair iff d₀α = ω. Zero preserves. A nonclosed defect fails closure. Missing witness on a closed nonzero defect escalates. |
| DHNF | **Strengthened, PROVED** `dhnf_decomposition_unique`. Given two decompositions, adjointness, the complex laws and positive-definite pairing force equal exact, harmonic and coexact components. Existence and choice of potentials remain separate. |
| HCNF | Existing rational Hodge contract. Modulo exact cochains keep coexact plus harmonic for general input. Harmonic alone represents closed input under the decomposition hypotheses. A gauge chooses potentials. |
| EQNF | Existing draft. `eqnf_universal_factor_unique` uses surjectivity and two supplied factorizations. It does not verify the claim-handling fields of `ClaimHygieneQuad`. |
| ODNF | Existing. Fix observers and compare their responses. Changing the probes changes the equivalence. |
| OQNF | Proposed, already realized in part. `Aleph.FiniteReport.canonicalLabels_eq_iff` classifies kernels on a supplied list by last-occurrence labels. `IR.llr_decode_rows` and `accepted_unique` address literal recovery with dictionary and acceptance terms. |
| TQNF | **Strengthened, PROVED** Direction A uses the finite normalization in §3. The new contract includes a computable bound, enabled rational costs, label-sensitive mergeability, fixed points and joint composition. No extra NF name. |
| RCNF | Proposed rewrite certificates require a replayable path and preservation. Confluence alone supplies neither. Keep distinct from the Regge entry `nf.physics.rcnf`. |
| LGNF | Proposed. `LossRecord` can report omissions. Completeness requires comparing it with a source schema. |
| MFNF | Proposed. `MasterNormalForm` takes a canonicalizer, dynamics, evidence and loss data as inputs. No universal producer follows. |

**B rejected as one additional NF.** `Words.allModels` already classifies the cancellation language. Image membership, a transition square and minimum repair price are independent. Over the integers d₀ = 2 and d₁ = 0 make 1 closed and unrepairable. With d₀ the identity it is repairable, although both maps are injective. Even with the same feasible repairs, swapping their prices can swap the optimum.

**C deferred.** Existing `aleph_ir.production.pack_records` reconstructs exported records. `generalize.anti_unify` on literals 0 and 1 returned a reconstructing hole with unresolved type and no certified proof. Substitution data, parameter types, exceptions and a checked instantiation map must all be charged. The six-constructor absorbed-expression view also loses binder annotations and constant universe arguments. No additional independent normal form meets the requested test here.

## 5. Smallest owner changes and Omega policy

| Changed file | Implementation |
|---|---|
| `fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean` | Generalize the finite rank argument. Keep `finite_stabilization_bound` as its original specialization. |
| S/PFP016FutureFaithfulness.lean | Apply that bound to the existing `0.2.3.1.5.FutureFaithfulCompression` iteration. Decide, compose and characterize kernels. |
| S/SymbolGame.lean and S/PFP016Replay.lean | Reuse packet rendering, parsing and `OmegaEngine.HostReplay.Pipeline` for merge and separation requests. |
| S/normal_forms/NormalForms.lean | Replace two commented draft proofs with checked results. |
| O/FiniteTests.lean | Revert the local binding into the decision goal in `Process.orderBound` for Lean 4.33.0. Statement unchanged. |

A collision certificate justifies rejecting that merge. Adjoining its demand by `Joint` is the least static split. Close it under protected actions before forgetting. A new demand on unchanged T can use the joint law. Adjoining a new action changes T and requires another stability check.

`TwoRules.Step.repair` needs a working operation. Its build branch needs evidence of no available repair, a licensed preservation map and a working operation in the extension. `MinimumRepair` takes minimality as input. `fewest_operations_not_cheapest` separates path length from price. The finite split bound terminates this particular computation. `advance_has_bound_and_strict_descent` and `descent_length_bound` require a descending measure. `exhausted_is_resource_unknown` prevents treating a spent budget as proof of impossibility. A repair predicate on Unit can encode any proposition, so a uniform constructive yes/no oracle for unrestricted repair would decide every proposition.

## 6. Positive and negative fixtures

**PROVED or CHECKED** in `PFP016Audit.lean`, its imports and the ONE run.

- **Sharp delay.** Constant output, one action, 0 refuses and each positive state decrements for 1/3. States 1 and 2 agree for one step. At 00 one refuses and the other costs 2/3. The wire tests distinguish merge, empty word, malformed nesting and successful separation. For n ≥ 2 the same chain separates n−2 and n−1 first at n−1 by counting decrements. The general lower bound is a paper argument. Lean checks the three-state instance.
- **Lost operation.** Reuse `DiffInterface.ThreePoint`. Swap 1 and 2, start with a constant report and refine to (0,0,1). The active collision disappears but 0 and 1 now have differently reported successors. `repair_breaks_step` rejects the merge. `two_no_break` proves minimality for a proper split because two states then separate completely.
- **Missing terms.** Disabled 1/3 and 2/3 costs merge. Enabling self-loops separates them. Even with zero actions a constant q on two differently labeled states is insufficient for the all-word converse.
- **No greatest safe quotient for a bare prohibition.** Forbid 0≈1, take identity dynamics and allow either 0≈2 or 1≈2. Any common coarsening joins the forbidden pair by transitivity. Two points leave no mediator. `no_natural_representative` also rules out a swap-equivariant representative of the single Boolean class.
- **Independent readouts.** `One.Transport.projections` gives 0 and 2u from opposite edges. `One.FiniteTests.noPositiveJoint` excludes the two stated joint tables at positive mass. `One.TOEV0.controls` checks −80, 0, 0, 80 on supplied defect parameters. The seed's `sequential_non_descent` was checked separately.

**REFUTED by direct examples.** Empty X and Q with singleton report type give vacuous fiber constancy and no total decoder. One old point and two extended points permit successful decoding of the extra point under a left inverse alone. Two old operations can both map to the sole new one and preserve every old success. Two incomparable singleton extensions can each repair with no least extension under inclusion. Two proofs of one conclusion permit safe retention of both where one suffices. A terminating rewrite 0 → 1 changes the identity readout. A constant report followed by itself then identity on two states shows why one plateau is insufficient. An empty local probe list is quiescent even on a self-loop (`pending_forever`). Repeatedly adjoining one fresh operation need never terminate.

## 7. Compression and verification receipt

Run `bash experiments/alephir/replay.sh` from the patched repository. **CHECKED** exit 0 on Lean 4.33.0, targeted Lake builds, 16 ONE checks including identities through n=8, 182 grammar cases with zero mismatches and 10 gate guards. No new placeholders or postulates. `receipt.txt` records 69 individual dependency audits, source hashes and export accounting. Neither merged file was used as a module. No whole-repository or Mathlib bridge build.

The kernel agreements use no logical axioms. The finite bound, stable fixed points, joint law and merge test use at most propext and Quot.sound. GBQNF uses propext and DHNF adds Quot.sound. The word equivalence, horizon proof, packet round trip and replay gate transitively use Classical.choice. Total factorization is classical. The audited list has no sorryAx. Separate legacy PFP and Supplement builds reported 169 and 74 placeholder warnings. They are excluded from the gate.

| Cost in source bytes | Before | After |
|---|---:|---:|
| Shared rank proof owner | 25,511 | 24,341 |
| PFP016 specialization and fixtures | 3,296 | 10,490 |
| SymbolGame including the wire adapter | 466,145 | 467,813 |
| Omega replay adapter | 0 | 1,479 |
| NormalForms including drafts | 150,887 | 149,283 |
| ONE finite tests | 9,063 | 9,071 |
| Cross-owner audit, replay shell and archive check | 0 | 8,164 |
| **Total excluding prose and receipt** | **654,902** | **670,641** |

The shared argument removes two private proof helpers and retains the public specialization. Zero independent public definitions or proofs were eliminated. Net growth is 15,739 bytes. The unchanged FutureFaithfulCompression owner alone adds 40,218 bytes of host source. The recursive signature comparison can branch up to k+1 ways at each depth, with quadratic initial deduplication and additional rational bit costs. The depth theorem gives no polynomial runtime guarantee.

**CHECKED storage.** With proof export enabled, 28 records (17 theorem, 11 definition, including generated declarations) reconstructed exactly, with 17 internal/private records skipped. Canonical JSON went from 1,597,943 to 250,436 bytes including the dictionary. With zlib on both sides, 44,098 to 29,717. Countdown alone grew from 750 to 1,021 compressed bytes. Host costs include 13,922 bytes for ExportIR, 282,117 bytes of loaded Aleph Python sources including production and reconstruction, Python, zlib, Lean, imported modules and the Lake environment. The Lean distribution archive alone was 574,882,764 bytes. This is record equality. No Lean proof regeneration or net standalone implementation saving is claimed.

**Dispatch boundary.** Both short problems were attempted through the pinned `experiments/anomalon/omega_engine_moscow/analyze_routine/llm_call.py` registry. The checkout lacked root .ENV and FUGU_BASE_URL. Both attempts stopped before transmission. The supplied response log had a blank Ultra response and 19 Max responses. Its four-state example can be reduced to three for the proper-split task. The notes on decoder permissions, coverage, rewrite evidence and template holes were treated as proposals and tested against the owners.

## 8. Next five mathematical obstructions

1. **CONJECTURE** A shared partition implementation can realize `sameFuture` without expanding recursive signatures. Prove equivalence and bound its bit cost.
2. Extract a shortest separating word with a minimality certificate from the first split. The gate currently checks a supplied word.
3. Characterize reuse under changes to actions, labels or costs. A single newly enabled edge can invalidate the stored answer.
4. Compute the least permitted exact repair under stated prices and provide a witness of obstruction or nonattainment otherwise.
5. Type and replay one actual generator family with substitutions, exceptions and universe data. Require smaller total reconstruction cost than the existing archive on the same family.
