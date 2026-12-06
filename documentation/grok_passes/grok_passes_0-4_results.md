# Grok Passes 0–4 results

Read-only inventory and change design for the Genesis estate. No file under `C:\Users\a343o\source\repos\omega_codex_1` was edited. No Lake build and no Cargo run was started. Axiom lists below are census files the readers opened, not a fresh `#print axioms`.

Ten agents did the reading. Seven covered Passes 0–4. Three tried to kill the change proposals. Working notes from that round are under `C:\Users\a343o\AppData\Local\Temp\grok_pass1\`. This file is the organized result. Checkout: `C:\Users\a343o\source\repos\omega_codex_1`. Date of the read: 2026-12-05. Brief: `C:\Users\a343o\Downloads\grok_pass1.md`.

Frozen means `atlas/archive/000_genesis/**` and pin `e38945d`. Active means `fm/lean` and `dag/derivations` surfaces the readers opened.

## 1. Primitive D / Z and the black-wall audit

The live types are in `fm/lean/DifferenceVocabulary.lean`. `Difference X R` is `X → X → R`. `ZeroRelation R` is `R → Prop`. `Sameness D Z x y` is `Z (D x y)`. `NoSameness` is its negation. `Somethingness` is an offered `y` with `NoSameness`. `Nothingness` is a nonempty offer on which every offered `y` is `Sameness` with `x`. These files contain no paint, no palette, and no identifiers `Terms`, `supplies_terms`, or `holds_on`. `fm/lean/SPINE.md` has the prose "Holds On (Terms)" only.

The wall sentence needs three terms these modules do not supply: a target carrier for blue and red, a presentation `q` from configurations to reports, and a `ZeroRelation` on colors. Until those are supplied, no theorem here is the sentence "two equal black reports are two target goals."

| Mode | Typed reading on the terms that do exist | Lean that actually binds it | What drops the conclusion |
| --- | --- | --- | --- |
| 1. Horizontal agreement | Equality of two reports is equality in a report type. `Sameness` is one zero verdict on one ordered pair from one carrier. | No theorem. `transcript_cannot_witness_both` (`fm/lean/PrimitiveVocabulary.lean`) is a different claim: the constant transcript `(true, true)` does not `WarrantsAt` both parties at `.live`. | A shared affirmative transcript still fails that warrant. Equal color words are not that transcript. |
| 2. Vertical mismatch | `Sameness` of the two reports does not mention a third goal. | No theorem from a report to an external target. Nearest: `distinct_results_can_count_as_nothing`, where `Z` is constantly true, so `Nothingness` holds while `D false true ≠ D true false`. | Diagonal zero gives `x ≠ y` from `NoSameness` (`noSameness_ne`). There is no converse `Sameness → x = y`. |
| 3. Dual-target incompatibility | If `Nothingness` holds at one point against both alternatives, and `Sameness` is symmetric and transitive, the two alternatives are `Sameness` with each other. | `nothingness_pairwise_of_symm_trans`. | Drop transitivity and `fixed_input_zero_can_separate_alternatives` keeps `Nothingness` at `2` against `{0,1}` with `NoSameness` of `0` and `1`. |
| 4. Report fiber | Two panels can share one reading and differ on the unread coordinate. A total decoder is refused when `report x = report y` and `task x ≠ task y`. | `missed_right_switch`: `(false,false)` and `(false,true)` are `Sameness` under `compareSwitch Prod.fst` and `NoSameness` under `Prod.snd`. The decoder refusal is `no_decoder_of_collision` in `fm/lean/ReportCollision.lean`, outside the five spine files. | Giving the decoder `Prod.snd` distinguishes the panels. The left-switch bit does not. |
| 5. Sensitivity to `against` and to the feature | Same observer, same point: the offer changes the verdict. Same panels, same zero test: the selected coordinate changes the verdict. | `alternatives_change_verdict`: `Nothingness` against `{false}`, `Somethingness` against `{true}`. `missed_right_switch` as above. `empty_range_yields_neither` when the offer is empty. | Drop stability `(¬¬ Sameness) → Sameness` and `¬ Somethingness` does not become `Nothingness` (`nothingness_iff_no_somethingness_of_stable`). |

Boundaries that are on disk:

- `singleton_nonzero_self` drops diagonal zero and allows a nonzero self-comparison.
- `not_apart_equivalence` needs irreflexivity, symmetry, and cotransitivity. `bystander_blocks_apartness` is the three-point relation that fails cotransitivity.
- `togetherness_can_leave_encounter_ambiguous`: both matching directions accept two right-hand entries, so `RecognizedAt` fails.
- `translation_gap_refuses_totalization` blocks a totalization that would preserve an undefined scoped arrow. `coherence_residual_refutes_round_trip` blocks `RoundTripCoherent`. `FaithfulCommonDescent` is inhabited exactly when `RoundTripCoherent` holds (`faithful_descent_iff_round_trip_coherent`). The header of `fm/lean/PresentationDescent.lean` introduces no zero predicate and no observer.

Five proposed additions to these files were killed. Each was a gloss, a duplicate of a theorem already at the right strength, or a sentence that is not a type until it names the carrier the header keeps out. `distinct_results_can_count_as_nothing` is the strongest kill: symmetry, transitivity, diagonal zero, and `Nothingness` can all hold while the raw results differ.

## 2. Inventory matrix

Status words are the files' own words. The ledger at `atlas/archive/000_genesis/paper/paper_claim_ledger.md` was read through E-01..E-08, WDP-P000-001..025, WDP-P001-001..019, CLAIM-MSSN-001..018, SN-C01..C08, and PGM-001..038.

### Pass 0 — primitive spine (active)

| Unit | Status | Terms the file states | Countermodel if a term is dropped | Surface |
| --- | --- | --- | --- | --- |
| `Difference`, `ZeroRelation`, `Sameness`, `NoSameness`, `Somethingness`, `Nothingness` | definitions | The comparison, the zero predicate, and the offer `against` are supplied. | Empty offer: neither verdict (`empty_range_yields_neither`). | active `fm/lean/DifferenceVocabulary.lean` |
| `noSameness_ne` | proved | Diagonal zero. | `singleton_nonzero_self` | active |
| `nothingness_pairwise_of_symm_trans` | proved | `Nothingness`, symmetry, transitivity | `fixed_input_zero_can_separate_alternatives` | active |
| `alternatives_change_verdict`, `missed_right_switch` | proved | Fixed observer or fixed panels; the offer or the switch changes | Same inputs, different offer or switch, different verdict | active |
| `transcript_cannot_witness_both`, `togetherness_can_leave_encounter_ambiguous` | proved | The replay transcript, or both matching directions | A further binding can still warrant (`shared_act_suffices` must stay) | active |
| `bystander_blocks_apartness`, `not_apart_equivalence` | proved / negative | Irreflexivity, symmetry, cotransitivity | Cotransitivity fails on `edge3Sym` | active |
| `translation_gap_refuses_totalization`, `coherence_residual_refutes_round_trip`, `FaithfulCommonDescent ↔ RoundTripCoherent` | proved | The declared translation pair | A different pair may still close. Failure is for this pair. | active `fm/lean/PresentationDescent.lean` |
| `no_decoder_of_collision` | proved | `report x = report y` and `task x ≠ task y` | A decoder exists when the task is constant on the fiber | active `fm/lean/ReportCollision.lean` |

`CL-0-INERTIA` and `OWE-4264` do not occur in the paper, the ledger, the change log, or the four docs assigned to that pass.

### Pass 1 — U0 (archive frozen; `fm/lean/U0` active)

| Unit | Status | Terms | Countermodel | Surface |
| --- | --- | --- | --- | --- |
| Boolean difference `difference`, `binary_difference_swap_invariant`, `identified_witness_violates_irrefl` | proved | Both inputs are `Bool`. Identification is the map that sends both ends of a positive witness to one point. | `Push` fails irreflexivity after that collapse. `fm/lean/U0/U0Beginning.lean` does not contain `Bool.xor`. | active `fm/lean/PrimitiveDifference.lean` |
| Quiet "I am" | open | Writing `0` is already a comparison. | A sentence that puts a cut inside the unwritten awareness oversteps the file. | open in `atlas/archive/000_genesis/000_u0_eschaton/U0_CURRENT.md`; active README does not close it |
| Zero-exclusion `(∀ a, T a → ¬ Z (p a)) ↔ (∀ a, Z (p a) → ¬ T a)` | prose, uncompiled | Coverage: a zero report excludes the target. | The biconditional is contraposition on a negation. It does not say which zero-case occurred. | frozen `U0_CURRENT.md`, `reviews/rounds-30-49-coverage.md` |
| Rhythm, sandcastle, Q12 | bounded examples | Count-3 patterns; tolerance 1 cm on 10, 11, 12; labels `(0,0,1)`, `g = (0,2,1)`, 6 of 27 maps. | 10~11 and 11~12 with 10 not~12. The 6-of-27 count is the Python checker, not a Lean theorem. `eq_of_preserves_g_and_separates` is about equivalences. | frozen reviews; Lean equivalence theorem active |
| Decision memory census | bounded count, recounted | 16 histories, 13 with `finding = Verified`, 4 writes (`APPLIED` or `ACK_MISSING`), 36 unordered pairs of verified histories that disagree on the write bit (`4 × 9`). | `question_revision` is `Verified` and `REVISION_REQUIRED`, so it is not a write. | frozen JSON. `fm/lean/U0/DecisionMemory.lean` proves other collisions and does not state 13 or 36. |
| Rounds 30–49 | historical controls | Round 49: `π_Q(g0) = π_Q(g1) = π_Q(r)`. Round 40: probabilities 1 and 1/2. Round 45: `S = 8/3` and `S = 4`. Round 37's extension is `S = 2`. | Fair local marginals with a classical communication protocol. Agreement on `Q` leaves the grounded histories and the relational description with the same image. | frozen reviews |
| `u0Distinct_viaGenesis` | absent | The bridge review names it. | No such declaration in `fm/lean/U0` or `fm/lean/U1`. `ne_of_local_refusal` is in `fm/lean/U1/FourStartingPoints.lean`. | active client not yet written |

### Pass 2 — monograph, pregenesis Lean, DAG

| ID | Status in the ledger or note | Terms | Boundary | Surface |
| --- | --- | --- | --- | --- |
| E-01, WDP-P000-001, CLAIM-MSSN-001, PGM-001 | definition | Grammar, host representation, recording rules. Four states: missing input, empty word, literal `<>`, declared carrier. | A second supply can extend history while the regime stays fixed. | frozen |
| WDP-P000-003 | architectural requirement | Six acts stay separate. | The paper's fourth verb is "accept" (`paper/paper.md`). This row still says "admission". | frozen |
| E-02, WDP-P000-004, WDP-P000-005, WDP-P001-018 | theorem on the realized image | Equal reports imply equal answers. | Off-image answers are free. Slips `01` and `10` collide in `first_lost`. Slip `11` is a prose row. `history_report_criterion` uses `Classical.choice` on the existence direction. | frozen Lean plus active `fm/lean/FactorDomains.lean` |
| DER-04 | proved on its note | One-referent and two-referent assignments, same Boolean table, opposite identity answers. | Extra data decodes on these assignments when it separates them. | active |
| E-06, WDP-P001-005..010, 014, 019, SN-C08 | proved on the image; negative boundary off it | `old_image_base` on `BasePresentation`. `ground_carrier_empty` at stage 0. | `unconstrainedSectionLift` loses a refusal token. `UnrepairedCarrier` inhabits an empty stage. Unrestricted recovery stays a negative boundary. SN-C08's historical type "Proved Contract" is narrowed by its edition sentence to WDP-P001-019. | frozen |
| E-07, WDP-P001-007..013 | proved / negative boundary | Chain retraction fixing the old complex forces homology injectivity. | Adding the edge `a → b` kills the class while both names remain. A degree-`m` face quotients `H_1`. `Fin 2` versus `Fin 26` is a discrete category, not a cyclic group. Free monoids on different finite alphabet sizes are `unequal_finite_alphabets_not_iso`, with `Classical.choice` in the census. | frozen package; active `fm/lean/Math/Tfqm/ChainRetraction.lean` uses Mathlib and is not that census |
| E-08, WDP-P001-016 | interpretation; negative boundary | Both sides, their records, and the handover terms are supplied. Signs `(1,1,-1,1)`: one orientation gives 0, the other gives 4, bound 2. | The paper does not use the word "facet". No parties, metric, scale, or aeon crossover is derived. | frozen |
| WDP-P001-017 | withdrawn | Withdrawn claims are not reactivated. | Pentagon, univalence, and universal physics or bisimulation claims stay withdrawn. | frozen |
| PGM-012, PGM-023, PGM-024 | withdrawn and corrected, or univalence withdrawn | The surviving non-isomorphism is WDP-P001-007. The surviving CHSH miss is WDP-P001-016. | The Cech identification stays withdrawn. | frozen |
| PGM-027 | narrowed | Stored-matrix involution and B3 checks retained. | Pentagon, hexagon, and SQL/Lean bisimulation clauses withdrawn. | frozen |
| PGM-028, 030, 031, 032, 033, 036, 038 | withdrawn | Implementation or sampler removed, or the claim lacked the stated evidence. | Not live cosmology. | frozen |
| OWE-05 | open | Bytes, parse, two-place comparison, and occurrence are separate entries. | `licensed_iff_reaches` needs an anchor, a partner, a distinguishing report, and coverage. The bytes do not supply them. `inscription_underdetermines_floor` is the active obstruction. | open in the DAG note and the prompt file; not a ledger row |
| DER-11 | registered Lean; Rust receipt lacking in the cited edition | `S0_lean_core_host` | A section of the whole report type is a further term. | active note |

`three_contracts_differ_on_a_new_letter` is absent from frozen `WordRecovery.lean` and present in active `fm/lean/Math/Computability/FreshLetterRecoveryContracts.lean`. The archive definitions of restriction, partial recovery, and erasure remain the frozen statements. No `sorry` was found in the twelve pregenesis Lean files assigned to that pass.

### Pass 3 — finite genesis and U1

The monograph letters `(D, F, I, U, Q)` are `data`, `forms`, `insts`, `rules`, `reqs` in frozen `atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/Basic.lean`.

| Unit | Status | Task, class, cost | Boundary | Surface |
| --- | --- | --- | --- | --- |
| E-03, WDP-P000-007, WDP-P000-008 | source theorem; bounded computation | First pair separation. Comparison class: the declared item grammar on a form-less, instance-less regime. Cost: item count, then `(items, arity sum)`. | `cost1_insufficient_general`: cost 1 fails. `deltaK_valid` and `markK_pairwise_noniso`: infinitely many non-isomorphic cost-2 responses. `mu2_unique` and `mu2_unique_F`: `(2,1)` selects the unary class. Census uses `propext` and `Quot.sound`. | frozen |
| Endpoint exchange `(3,2)` | tower task, not WDP-P000-008 | A different task: both `E(a,b)` and `E(b,a)`. | No Lean theorem of that minimum in the derivation files read. `test_witness_tower.py` checks orbit counts and one symmetric example. | frozen tower and test |
| WDP-P000-006, 013, 014, 015 | source model / corollary | Positive arities. `erase_replay` commutes with erasure. | `contextWords_length` is one arity. The sum over forms `((n+1)^{a_f} - n^{a_f})` is a written corollary, not a compiled theorem in the files read. | frozen |
| E-04, WDP-P000-009, 016, 017, 018 | conditional / counterexample | Fresh well-formed targets, duplicate-free store. Bound `2(\|Q₀\| + m) ≤ n(n-1)`. | R2L: the sole pair is already stored and collapsed, so zero fresh moves leave it unresolved. `policy_terminal_separates` uses `Classical.choice`. Store size is monotone (`elems` / `no_return` / `cycle_regime_const`) while a uniform rule can erase a separation (WDP-P000-017, TFQ-0385). | frozen; Boolean reproduction also in active `fm/lean/ProofChecks/Tfqm/UniformRuleErasesSeparation.lean` |
| WDP-P000-024 | implementation defect, filed under E-03 | `NewDatum` emits an existing token `w1`. | Corrected Rust behavior is a separate claim. | frozen |
| WDP-P000-023 | historical record, filed under E-08 | Seed completion gate unsatisfied at the cited freeze. | Research phase, Alpha readiness, and the completion gate are separate axes. | frozen |
| Reciprocal credit | proved on `BypassContact` terms; routing open | Task: warrant `Answered` for this named peer at this switched sample. Class: wired histories that share the grip's original record. Cost named in `fm/lean/U1/WORK_QUEUE.md`: number of distinct extra values on that record. | `tapped` (motor), `cueStroke` (public cue), `replay` and `earlier_selection_same_tab` (earlier choice), `two_cycles_have_no_occurrence` (disjoint pair). `warrants_license_iff` warrants orbit coverage, not `Answered`. `silentReciprocal` accepts two mute instruments under a different `reciprocal_iff`. | active `BypassContact.lean`, `fm/lean/PartnerOrbitCoverage.lean`, `ContextProgram.lean` |

`fm/lean/PartnerOrbitCoverage.lean` does not state the credit. `fm/lean/U1/WORK_QUEUE.md` points at `BypassContact.lean`. Who supplies the routing, the peer's name, and the identity of this selection stays open.

### Pass 4 — S(n), MSS-N, Genesis Ongoing

Five counts, kept as five:

| Count | Formula as stated | Status |
| --- | --- | --- |
| Fresh glyphs | `g(m) = g_0 + Σ k_i` with each `k_i ≥ 1`. `m` is an enlargement index, not the stage index `n`. | open |
| Response items | Minimum 2. Under `μ₂ = (items, new-form arity sum)` the unique minimum is the unary mark `(2,1)`. Endpoint exchange is a further task at `(3,2)`. | proved for the declared item grammar |
| Active demand | `\|W'\| = \|W\| − \|D\| + \|B\|`, `D ⊆ W`, births disjoint from survivors. The sequence `0,1,1,1,0,1,1` is one ledger example (WDP-P001-003). | identity with those hypotheses; the sequence is not a law |
| Carrier cardinality | `carrierCard` through stage six is `0,1,2,2,4,5,6`, then `n` for `n > 6`. | declared table. Not derived from Genesis stage semantics (E-06's open question). |
| Homological degree | One group in a chain complex. | WDP-P001-001: these indices differ. TFQ-0520 refuses a stage-constant Postnikov count. WDP-P001-017's automatic Postnikov claim stays withdrawn. |

MSS-N is the whole Minimal Symbol System. S(0), S(1), … are its witness tower. The stage-05 README states 101 specification rows and licensed depth 0. WDP-P001-014 defines 22 public grammar starts and says they are not 22 completed semantic adapters. Auxiliary tags: within a fixed report, `K = max_y |f(q⁻¹(y))|` is necessary and sufficient on a finite nonempty source, and `ceil(log₂ K)` bits are the fixed-width form of that bound, on the hypotheses the tower states. The S(2)→S(3) item-cost-to-glyph-cost step is the tower's next open bridge. No dossier under `dag/derivations/05_mssn_sn/` proves a fresh-glyph increment.

Cross-domain paragraphs in the tower (Dirichlet mod 12 to mod 4, a GRH twist, MUB(6) seed 2312) were read as the tower's own bounds. They were not recomputed.

Pin `e38945d`, quoted from `atlas/archive/000_genesis/004_genesis_ongoing/pins/e38945d/PIN_DELTA.md`: 1,779 archive-match rows, 123 pin-delta rows, ten fully accounted seeds, fifteen partial seeds. Those file counts are path homes, not seed labels. Fully accounted: eleventh, twelfth, thirteenth, fourteenth, fifteenth, seventeenth, eighteenth, nineteenth, twentieth, twentyfirst. Partial: base (seed 1), second through tenth, sixteenth, twentysecond through twentyfifth. `dag/derivations/integration/h3_completion_2026-11-15/FROZEN.md` keeps the fifteen partial and says the archive gate is not met.

| Seed | What the paper states | Recovery |
| --- | --- | --- |
| 1 | `arb` asserted, `xrx` forbidden. Adding `xrx` is obstructed. | partial |
| 2 | Carrying maps exist for the three changes this seed has. D12's "if" direction when the map merges terms is O3, open. DER-9304's only-if direction is not a theorem of `H3DischargeSecond`. `one_rename_does_not_return` and `two_renames_return` are witnessed on the edge `(0,1)` only. | partial |
| 3–8 | Separate edits of the seed. Each has its own open rows. | partial |
| 9 | Records added terms and assertions. No leftover. | partial |
| 10–14 | Leftover becomes a recorded writing that is not an assertion. | 10 partial; 11–14 full |
| 15 | Reaching a result does not write the admission record. The record sits off the state. | full |
| 16 | The leftover record is in the state and can be admitted as an assertion. | partial |
| 17 | `xrx` is not forbidden, and is still obstructed. Full by the DER-503 refutation of OWE-41 as worded. | full |
| 18–21 | Separate source contexts. Twentieth has no open row in its flat ledger. | full |
| 22 | Two relations, a pair asserted in both and then taken out. | partial |
| 23 | Two relations. Excess `e(u,v) = M_r(u,v) − M_s(u,v)`. Raising moves that excess. The paper's comparison section calls this a coboundary and says the references are from memory and unchecked. Adding a term or identifying can leave a fixed-carrier quotient. | partial |
| 24 | Filled terms. | partial |
| 25 | Loops permitted. Five changes: identify, remove an assertion, add a term, add an assertion, fill three different terms. Balance is `e(x,y)+e(y,z)+e(z,x) = 0` on filled triples. The symbols `D_F`, `C¹`, `im(d₀)`, `ker(D_F)`, `AddTerm`, `AddAssertion`, `Remove`, `Identify`, and `Fill` do not occur in that paper. | partial |

Seeds are separate source contexts. A later seed is an edit of an earlier one and re-checks what it cites. `meta/` is not an input. The programme route named `PGW-WDP-BRIDGE-ONGOING-TO-WINDOW` is `GAP_NO_DERIVATION`.

## 3. Six questions, on Passes 0–4 only

**Single actor.** An actor establishes a verdict only after a comparison, a zero predicate, and an offer are supplied. Diagonal zero turns `NoSameness` into inequality of the two inputs. A zero report under a coverage hypothesis excludes the target predicate and does not identify which covered case produced the zero. Writing `0` for an unwritten "I am" already adds a comparison. Awareness and presence stay open. The machinery that would authorize an actor, as distinct from evaluating a supplied record, is not in these passes.

**Institution.** Two parties share a verdict when both sheets carry the same supplied rows. A shared affirmative transcript does not warrant that both parties are present. Mutual compatibility can accept two counterparts. Occasion-bound credit, in `BypassContact`, holds when every history that shares the grip's record and extra reading satisfies `Answered`: the stroke is the named peer's hand, at this switched sample, released by this port's selection, with a matched opposing correction and a quiet bypass. A motor on the same strand, a live stroke on a public cue, an earlier-choice reply, and an invisible disjoint partner pair fail that warrant on the theorems named above. Routing, the name binding, and which selection this is remain open. The 13 verified histories and 36 write-disagreements show a shared `Verified` label with different write facts.

**Artificial systems, at any scale.** The object these passes can talk about is a declared report `q : X → R`, a finite grammar, and a handoff of records. An answer factors uniquely on the realized image exactly when equal reports give equal answers (E-02, `history_report_criterion`, `no_decoder_of_collision`). Off the image the answer is free unless a further section is supplied. A uniform rule can erase a separation while the stored regime grows (WDP-P000-017, WDP-P000-018). Stale joint bits and lost citations are the `DecisionMemory` theorems, which are a different collision from the 13/36 census. Observation and authorization stay separate architectural obligations (PGM-015, PGM-016). Nothing here depends on a parameter count. Operational license evidence for a running system waits for the witnessed-difference programme.

**Limits from one mark to the cosmological boundary.** `<>` is two bytes, or an opaque token, or a raw glyph string, according to the grammar supplied. It does not by itself force a pair, an inside, an order, or an occurrence (OWE-05 open). The first pair separation over the declared item grammar has minimum item cost 2, with a unique unary class at refined cost `(2,1)`. Closure has a round bound and an R2L stall. Homology: a chain retraction forces injectivity, and an extension can kill a class while every old name is retained. Presentation indices drop exactly when the declared translations round-trip. At the cosmological boundary, E-08 says a record can be tested for a specified difference once both sides, their comparison, and the handover terms are supplied. The open question on that row is that no derivation here produces the parties, a metric, a physical scale, or an aeon crossover. One CHSH orientation on signs `(1,1,-1,1)` misses the orientation that yields 4.

**Witnessed difference and Bell.** Question-indexed images can agree while the grounded histories and the relational description remain distinct (`π_Q`). A coherent record and a mixture can share restricted statistics and separate on an enlarged test at probabilities 1 and 1/2. Classical communication protocols at `S = 8/3` and `S = 4` show that fair local marginals do not certify Bell-local causality. Support non-gluing and probabilistic non-gluing are separate controls in the rounds 30–49 review. The live finite statement is WDP-P001-016. The identification of that scalar with Čech cohomology is the withdrawn part of PGM-024. The fuller witnessed-difference calculus, including GEN-WDP-01..75, was not in this pass.

**Genesis layers and the handoff.** U0 supplies comparison, coverage, non-transitive tolerance, and the contextuality controls. Pregenesis supplies the four host states, image factorization, language non-isomorphism, and homological erasure. Finite genesis supplies the five-field regime, the item-cost minimum, and the closure traps. U1 supplies occasion-bound credit on `BypassContact` terms, separate from orbit coverage. S(n) is the witness tower inside MSS-N, with licensed depth 0 and an open glyph tally. Genesis Ongoing is 25 separate seeds at a frozen pin, 10 fully accounted and 15 partial. The clean handoffs already written are the E-register dispositions, image factorization, `old_image_base` on `BasePresentation`, and the split between coverage and `Answered`. The open joints are the glyph bridge, the underived carrier table, OWE-05, DER-9304, and the fifteen partial seeds. Passes 5–7 have to check those joints against the witnessed-difference programme. This pass did not read that tree.

## 4. Change-design blueprint

Killed proposals are recorded so a later slice does not rebuild them. Surviving proposals are specification only. No patch is included.

### Killed, and why

| Proposal | Verdict | Why it does not become a slice |
| --- | --- | --- |
| New theorems in `DifferenceVocabulary`, `WitnessedComparison`, `PrimitiveVocabulary`, `PresentationDescent`, `PrimitiveDifference` for the wall story | KILL | The pairwise fact is `nothingness_pairwise_of_symm_trans`. The decoder fact is `no_decoder_of_collision`. The transcript fact is `transcript_cannot_witness_both`. A "does not produce a predicate" sentence is not a type, and naming the predicate would add the truth predicate `PresentationDescent` refuses. |
| Compile the zero-exclusion biconditional | KILL | Intuitionistic contraposition. It needs no Genesis term. The reports `1,0,0` are an instance of `no_decoder_of_collision` only when the task separates the two zero cases. |
| New bridge files for PGM-012, PGM-024, SN-C08, or a glossary of "admitted carrier" | KILL | The ledger already has two rows for each split. TFQ-0336 and TFQ-0341 already cite the live IDs. |
| New S(2)→S(3) glyph dossier, and pasting the five tower formulas into it | KILL | `dag/derivations/05_mssn_sn/README.md` and TFQ-0514 already leave the item-to-glyph step open. A second note is not a witnessed `k`. |
| Extend `first_separation_cost_two_floor` or add a glyph conclusion beside it | KILL as an edit | The theorem does not mention glyphs. The restraint stands: do not add one, and do not rewrite `snPi0` as `carrierCard`. |
| Replace "admission" or "internal operation" inside the trial spine or the frozen ledger | KILL | Those are historical labels. `AdmitDatum` is an event name. Terms are a different notion. |

### Bucket A — terminology and ledgers (what survives)

**A1. NARROW.** Target: `education/001_pregenesis/05_method_lessons.md` and `education/001_pregenesis/curriculum/README.md` (the education README marks the chapters active). Defect: `paper.md` lists mention, supply, designate, accept, retain, operate. WDP-P000-003 lists admission as the fourth item. The curriculum answer key lists "internal operation" as the sixth. Spec: quote the paper's six verbs and quote the ledger's historical list beside them. Do not overwrite the answer key with a single list, and do not edit the archive. Risk: medium, because one word would hide which act a trial failed. Falsifier: the page displays both lists and says they are not one verb. A page that shows only "accept" fails.

**B2. NARROW.** Target: `dag/derivations/05_mssn_sn/README.md` only. Defect: 101 rows and licensed depth 0 are already there. The token split is not: `unlicensed` on 0–81, `unproved` on 82–99, `not_applicable` on 100, and the insert is not row 101. Spec: one sentence. Leave TFQ-0528's imported `C(100)` sentence. Do not read `unproved` as a failed proof, and do not read level 00's Lean flag as a licensed lift. Risk: low. Falsifier: a level file whose `lift_status` is `licensed`, or a lift with exhausted repairs, a minimized extension, a verified retraction, and a passing host replay.

**Pass 3 citation retarget. SURVIVES as a check, then a pointer edit.** Target: `dag/derivations/02_genesis/genesis_proofs.md`. Defect: it cites `fm/lean/U1/Archive/Tfqm/Imported/GenesisDerivation/...`. That directory is absent. The imported tree that is present is `GenesisOngoing`, `GenesisOngoingCore`, and `PreGenesisToMssn`. Spec: retarget each citation only after the declaration text is found in the frozen `003_u1_genesis` file or in a file that is still on disk. Do not retarget to `fm/lean/U1/19L57G1`. Risk: high if an adapted landing is treated as the source of `mu2_unique`. Falsifier: the cited path exists and its declaration matches the frozen theorem.

**TFQ-0385 and TFQ-0461 path notes. SURVIVES as pointer edits.** Target: `dag/derivations/02_genesis/tfq_0385_rule_can_erase_separation.md` and `tfq_0461_genesis_three_axis_verdict.md`. Defect: they cite missing `lean4/UniformRuleErasesSeparation.lean` and a missing `atlas/finite_obstruction_calculus/...` path. The Boolean theorem is in `fm/lean/ProofChecks/Tfqm/UniformRuleErasesSeparation.lean`. The batch declarations the note wants are under `atlas/archive/001_witnessed_difference_programme/` and `fm/lean/WitnessedDifference/`. Spec: cite those files and leave TFQ-0385 open until a `Regime` theorem shows the unary instance separating and the following uniform rule not separating, with `elems` not falling. Record `Classical.choice` on `policy_terminal_separates` (`axiom_report.txt`, proof by contradiction in frozen `Paper.lean`). Risk: closing TFQ-0385 on the Boolean model, or describing `Classical.choice` as part of the response construction. Falsifier: an axiom report for `policy_terminal_separates` that lists only `propext` and `Quot.sound`, or a `Regime` theorem that already has the two successive states.

**U1 README and the queue cell. NARROW.** Target: `fm/lean/U1/README.md` and the counterexample cell in `fm/lean/U1/WORK_QUEUE.md`. One comment sentence on `fm/lean/PartnerOrbitCoverage.lean`. Defect: the README still says the next construction must name what distinguishes the replay, while `BypassContact` already names `tapped`, `cueStroke`, `replay`, `earlier_selection_same_tab`, and `rival_defeats`. Spec: name those declarations and keep `warrants_license_iff` on coverage. Leave open only routing, the peer's name, and the identity of this selection. Risk: the comment is read as a new theorem. Falsifier: the type of `warrants_license_iff` mentions `Answered`. It does not.

**Dead links. NARROW, not a slice.** `paper.md` and the genesis README link to `lean4/OmegaCodexEschaton/`, which is absent. Education pages use the same missing prefix. Do not guess which `Observation.lean` is the target. Record the miss next to an existing active note if a sentence is ever added.

### Bucket B — mathematical gaps inside Genesis

**L3. SURVIVES.** Target: a new declaration under `fm/lean/U0`, registered with the existing U0 root. Defect: the 10/11/12 cm tolerance is only in frozen `U0_CURRENT.md`. `PrimitiveWitness.nontransitive_complement` is a different relation on `Fin 3`. Spec: `near a b` means absolute difference at most 1 on `{10,11,12}`. Prove reflexive and symmetric, `near 10 11`, `near 11 12`, not `near 10 12`, and that no function into a type with decidable equality reproduces all three verdicts by label equality. Risk: filing this as a Bell obstruction or as Q12. Falsifier: a label function with `label 10 = label 11`, `label 11 = label 12`, and `label 10 ≠ label 12`.

**L4. SURVIVES.** Target: one note under `dag/derivations/`, not under the archive and not inside `DecisionMemory.lean`. Spec: 16 histories, write predicate `APPLIED` or `ACK_MISSING`, 13 verified, 4 writes, 36 disagreeing unordered pairs. Say `joint_loses_next_decision` is a different collision. Risk: the note drifting from the JSON. Falsifier: a recount other than 13, 4, and 36, or a reclassification of `ACK_MISSING` as "not a write."

**L5. SURVIVES.** Target: one active client under `fm/lean` that imports `U0Beginning` and the module exporting `ne_of_local_refusal`. Spec: `i ≠ you` from the local hypothesis, plus the Boolean countermodel `R x y` iff `y = true`, with `a = false` and `b = true`. Global `noSelf` fails because `R true true` holds. Risk: the client silently uses the stronger global hypothesis. Falsifier: the Boolean example fails the local theorem, or it satisfies `∀ name, ¬ R name name`.

**L6. NARROW.** Target: `fm/lean/U0/ThreePointMapInvalidation.lean`. Spec: exactly six functions `Fin 3 → Fin 3` that separate 1 from 2 and preserve `g` as `refutations.py` defines those words, each bijective, all six kernels equal to equality. Keep `Equivalence r` visible on the existing theorem. Do not say "six equivalences." Risk: counting functions into `Nat` and "correcting" 6. Falsifier: a seventh `Fin 3 → Fin 3` map, or a non-bijective one, that meets the Python definition.

**L2. NARROW.** Target: `fm/lean/U0/README.md` only. Point at `difference`, `binary_difference_swap_invariant`, and `identified_witness_violates_irrefl` in `fm/lean/PrimitiveDifference.lean`. Say the quiet "I am" cut is not a theorem of those declarations. Do not add a sentence that quantifies over every occurrence.

**Carrier table. Restraint, already witnessed.** `SnCarrierPfp.table_ne_base_stage_zero` and `no_alphabet_matches_stages_one_two` separate the declared sequence from the base-presentation count. A later claim that `Carrier n` is a Genesis stage has to supply the stage, the alphabet, and the function. Do not treat `carrierCard 0 = 0` as that derivation.

**OWE-05. Restraint.** Leave `dag/derivations/owe_05_occurrence_license/README.md` open. `unique_occurrence_of_reaches` is not a performed encounter. Any presentation-only rule has to be checked against `inscription_underdetermines_floor` and `no_indexed_observation_license` before a status change.

**Factorization and homology. Citation repair only if a note still points at `lean4/`.** Image uniqueness (`history_factor_unique`, `factor_unique_on_image`) and off-image freedom (`factor_not_unique_off_image`) are already split. `Classical.choice` on the existence direction stays named. `chain_retraction_cannot_kill` is the abstract injection. `attachment_kills_h1` kills a class and is not itself a retraction. The active Mathlib file is not a replay of the archive kernel census.

**Glyph bridge. Open, with no new file.** A later slice that earns a change must name the inherited alphabet, the permitted constructions, and the readings that survive, then exhibit either a spelling with `k = 0` fresh glyph types or a witnessed `k ≥ 1` with every cheaper permitted response excluded. Cost measure: fresh glyph types, not items and not `carrierCard`. A concrete spelling with `k = 0` that the parties can still read falsifies any lemma that infers `k ≥ 1` from item cost 2 alone.

### Bucket C — interface the witnessed-difference passes have to check

These objects are what Passes 0–4 actually hand across. GEN-WDP-01..75 and GEN-WDP-O01..O05 were not read. Part II checks the programme against this list.

| Object | Where it is fixed | What Part II must not collapse |
| --- | --- | --- |
| `(X, D, Z)`, `Sameness`, `Nothingness`, `against` | `fm/lean/DifferenceVocabulary.lean` | Diagonal zero, symmetry, and transitivity are extra terms. |
| Report `q` and task `a` | E-02, `no_decoder_of_collision` | Unique factor on the image. Free off the image. |
| Five fields `data, forms, insts, rules, reqs` | frozen `Derivation/Basic.lean` | The monograph letters are names for these fields. |
| Item-cost minimum `(2,1)` and the separate exchange task `(3,2)` | `mu2_unique`, the tower | Item cost, glyph tally, carrier cardinality, demand balance, homological degree. |
| `BasePresentation` section and retraction | `old_image_base`, `ground_carrier_empty`, WDP-P001-019 | Unrestricted recovery stays refused. |
| `BypassContact.Terms` and `Answered` | `local_warrant`, `reading_iff` | Orbit coverage and `warrants_license_iff`. |
| Seed 23 excess `e = M_r − M_s` | `paper/twentythird/paper.md` | The unchecked coboundary comparison in that paper's §11. |
| Seed 25 balance on filled triples | `paper/twentyfifth/paper.md` | The symbols that paper does not define. |
| U0 census | decision-memory JSON | `DecisionMemory.lean`'s joint-bit theorems. |
| Pin recovery | `ARCHIVE_GATE.md` | `recovery=full` is not "every historical declaration was restated." |

### Bucket D — do not touch

- The whole of `atlas/archive/000_genesis/`, including `paper/`, `001_pregenesis_mssn/`, `002_sn_mssn/`, `003_u1_genesis/`, `004_genesis_ongoing/`, `docs/sn_mssn_witness_tower.md`, and the U0 reviews and JSON receipts.
- Pin `e38945d`, `PIN_DELTA.md`, `SHA256SUMS`, and `MANIFEST.sha256` under the genesis deposits.
- `dag/derivations/integration/h3_completion_2026-11-15/FROZEN.md`. It already says the fifteen partial seeds stay partial, owed on OWE-5000 through OWE-5022, and that the archive gate is not met.
- Withdrawn rows: WDP-P001-017, PGM-012 as a live proof, PGM-023, PGM-024's Čech sentence, PGM-027's pentagon and bisimulation clauses, PGM-028, PGM-030, PGM-031, PGM-032, PGM-033, PGM-036, PGM-038.
- Historical protocol words inside those frozen rows: admission, `AdmitDatum`, admitted ground.

### Surviving H3 documentation edits

**S1. SURVIVES.** Target: `dag/derivations/integration/h3_completion_2026-11-15/README.md` lines 68 and 75. Line 75 says thirteenth, fourteenth, fifteenth, and nineteenth have no live Lean home. Discharge files for those seeds were found by the seed reader. Line 68 says DER-147 has the only-if half of the carrying map. `ARCHIVE_GATE.md` says the only-if direction is not a theorem of DER-9304. Spec: point the four seeds at the discharge files and stop line 68 from being read as a closure of DER-9304. Do not rewrite the declaration-level inventory score further down that README. Do not mark a partial seed full. Risk: medium. Falsifier: the named discharge file is absent, or it is read as `recovery=full` for a seed `ARCHIVE_GATE.md` marks partial.

**S2. NARROW.** Target: `accounts/open_seed_remainder.md`. One pointer to `accounts/der_9304_second.md`. Do not paste the clause list or a second list of the fifteen seeds. The account and the archive gate already hold the clauses: only-if carrying map, general merge converse, `Second/Cost.lean` and `Second/Rename.lean` lemma by lemma, `full_recovery_honest: no`.

**S3. SURVIVES as a comment defect.** Target: the header of `fm/lean/WitnessedDifference/H3DischargeSecond.lean`. It says `carrying_converse` and `two_renames_return` are not restated in that file. The file states them, on the edge `(0,1)` only. Fixing the comment does not witness the only-if direction. `H3AccountSecond.lean` stays off the DAG.

**S4. SURVIVES.** Extend the existing "Live DAG carriers" table in that same README with `recovery` and the discharge path. Do not add a new bridge-index file. Adding a row is an index edit, not a proof, and it must not be read as `recovery=full` for a partial seed.

**S5. SURVIVES as custody.** Do not edit `FROZEN.md`.

Dependency order for a later authorized slice: A1 and the pointer repairs (genesis proofs, TFQ-0385, TFQ-0461, S1, S2, S4, L2, U1 README) can proceed as documentation. L3, L4, L5, and L6 are independent Lean or census checks and should follow the documentation so the write-up does not call the sandcastle failure a failure of `xor` or a failure of Q12. The glyph bridge, OWE-05, and DER-9304 stay open until a witness of the kind named above exists. Nothing in Bucket D moves.

## 5. Readiness gate

**What Passes 0–4 support, on the terms named above.** A supplied comparison and zero predicate give sameness, exclusion, and an offer-sensitive verdict. Diagonal zero yields inequality from a nonzero comparison. Symmetry and transitivity yield pairwise sameness from `Nothingness`. A report factors on its realized image exactly when the answer is constant on fibers, and a colliding fiber has no total decoder. The declared item grammar has first-separation minimum 2, with a unique unary class at refined cost `(2,1)`. A chain retraction forces homology injectivity, and named extensions kill a class while names remain. `BasePresentation` recovers on the repaired section, and stage 0 of the declared carrier is empty. Occasion-bound credit has a compiled warrant on `BypassContact` terms and compiled defeats for the motor, the public cue, the earlier selection, and the disjoint pair. The pin splits 1,779 / 123 and 10 full / 15 partial as `PIN_DELTA.md` states them. One CHSH orientation on `(1,1,-1,1)` misses the orientation that yields 4.

**What they do not support.** They do not produce the parties, a glyph tally `g(m)`, a carrier table derived from Genesis stages, an occurrence from the bytes `<>`, or a cosmological crossover. They do not identify which zero-case a covered zero report came from. They do not make 13 and 36 into theorems of `DecisionMemory.lean`. They do not make `(3,2)` a theorem of WDP-P000-008. They do not make the sum over form arities a compiled theorem. They do not make `policy_terminal_separates` free of `Classical.choice`. They do not license any of the 101 MSS-N rows. They do not close DER-9304, OWE-05, or the fifteen partial seeds. They do not reactivate WDP-P001-017, PGM-023, the Čech half of PGM-024, or the pentagon and bisimulation clauses of PGM-027. Passes 5–7 of `atlas/archive/001_witnessed_difference_programme/` were not read.

**Narrowest claim.** On the terms supplied in the frozen Genesis monograph and the active primitive spine, a comparison with a zero predicate supports sameness, exclusion, fiber-constant descent on the realized image, a two-item first separation, and named obstructions to retraction, unguarded closure, and unrestricted old-image recovery. The same body of work leaves the parties, the glyph tally, the stage meaning of the carrier table, the occurrence of `<>`, and any cosmological handover explicitly open.

**Preconditions before Part II changes a line.** Part II answers these before any implementation, including before the documentation edits above if those edits would be justified by the witnessed-difference tree:

1. Which GEN-WDP rows consume `(X, D, Z)`, the image-factorization criterion, and `no_decoder_of_collision`, and which extra terms they add.
2. Whether the programme's five-field object is `data, forms, insts, rules, reqs`, or a different five.
3. Whether any programme theorem treats item cost 2, the open tally `g(m)`, `carrierCard`, the demand example, and homological degree as one sequence.
4. Whether the programme's handoff from U1 uses `BypassContact.Answered` or `warrants_license_iff`.
5. Whether seed 23's excess and seed 25's balance record are inputs to a programme construction, and whether that construction uses only the words those papers define.
6. Which of the fifteen partial seeds, and which clauses of DER-9304, the programme already cites as discharged. `FROZEN.md` says none of those discharges live in the pin.
7. The `Classical.choice` dependencies on `history_report_criterion`, `policy_terminal_separates`, `old_image_base`, and the alphabet and component-count theorems, against whatever axiom bound the programme states.

Until those seven have answers from `001_witnessed_difference_programme/`, the Genesis estate stays as inventoried here.
