# Losing ideas register

**AuthorityEffect:** None.
**authorized_by:** None.

**Terms:** This register `holds_on` the lines reopened for the rows below, after a search of `experiments/anomalon/MASTER_FILE_LIST.tsv`. It `supplies_terms` for later `woland_swarm` work. It is not a `Receipt` of a Lean build, a pytest run, or a 2622-file walk.

**Dedup:** B2-19 and B3-L01 are one Signal-2 row. B2-18 and B3-L10 are one `f64` row. The other survey items stay separate because the witnesses differ. Glyph-packet files under `03_glyph-growth/` were not reopened, so they are not cited. `allostery.rs`, `woland_swarm.py`, and `gluing_wal.rs` were not reopened.

`finding_count`: 43.

## LOSS-001

- **losing_id:** LOSS-001
- **category:** MathematicalRefutation
- **survey:** B1 item 1
- **source_file_and_line:** `experiments/anomalon/omega_engine_v0/_textbooks/002_the_forge.md:327-328` and `:351-357`; `experiments/anomalon/omega_engine_v0/_textbooks/000_grounding_analysis.md:31`, `:37`, `:63-66`, `:77`, `:90-95`; `experiments/anomalon/omega_engine_v0/_textbooks/textbook.md:266-268` and `:787-788`; `experiments/anomalon/omega_engine_v0/_textbooks/textbook_sbe_density_matrix.md:457-461`; `experiments/anomalon/omega_engine_v0/_textbooks/textbook_sbe_density_matrix_demo_worked_example.py:44` and `:108-135`; `experiments/anomalon/omega_engine_v0/unified_trace_system.md:27-37` and `:69-78`
- **claim_or_mechanism:** Theorem 3A.1 says each healing step raises purity because entropy falls. The same texts grade purity and entropy with `f64`, `np.float64`, and non-integer display literals. The grounding note withholds validation and then says the Layer B constructions are sound and the paper is grounded.
- **why_it_lost_witness:** On a trace-1 diagonal of length 3, weights `(1/2, 1/2, 0)` have purity `1/2` and Shannon entropy `1` bit. Weights `(7/10, 3/20, 3/20)` have purity `107/200`. `107/200 - 1/2 = 7/200 > 0`. Entropy of the second state is above `1` bit because `5^10 * 8 = 78125000` and `7^7 * 27 = 22235661`, and `78125000 > 22235661`. A step from the second state to the first lowers entropy and lowers purity. The forge warning branch already treats a purity drop as reachable. The continuity inequality cited there bounds an entropy gap. It does not supply `P_{k+1} >= P_k`.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. An exact `fractions.Fraction` spectrum on a declared finite carrier, with no `f64` in the grade, and no monotone-purity step unless a separate exact check accepts it.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-002

- **losing_id:** LOSS-002
- **category:** ScopeOverclaim
- **survey:** B1 item 2
- **source_file_and_line:** `experiments/anomalon/omega_engine_v0/_textbooks/002_the_forge.md:97-122`; `experiments/anomalon/omega_engine_v0/_textbooks/000_grounding_analysis.md:31` and `:63`; `experiments/anomalon/omega_engine_v0/_textbooks/textbook.md:776-808`; `experiments/anomalon/omega_engine_v0/unified_trace_system.md:113`; `experiments/anomalon/omega_engine_v0/unified_narrative_system.md:109`; `experiments/anomalon/omega_engine_v0/_textbooks/004_the_tower.md:756`
- **claim_or_mechanism:** One acronym is used as an L1 distance to `round`, as a `Vec<f64>` entropy phase (`Crystallizing` after three falling samples, disrupted above a non-integer cutoff), and as a purity checkpoint with no formula.
- **why_it_lost_witness:** The forge definition, the textbook phase rule, and the trace checkpoint do not fix one score. No threshold in `int` or `fractions.Fraction` is declared. The grounding row still asks for validation.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. One definition, exact arithmetic, and a negative case that refuses rather than flags by a display cutoff.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-003

- **losing_id:** LOSS-003
- **category:** MathematicalRefutation
- **survey:** B1 item 3
- **source_file_and_line:** `experiments/anomalon/omega_engine_v0/_textbooks/001_the_omega_engine.md:255-271` and `:299-309`; `experiments/anomalon/omega_engine_v0/_textbooks/002_the_forge.md:158-168`; `experiments/anomalon/omega_engine_v0/_textbooks/000_grounding_analysis.md:29-30`
- **claim_or_mechanism:** `P: Text -> Presheaf(G)` is said to have a left adjoint `F`, and the hom-set line writes `Hom_Presheaf(F(s), t)` congruent to `Hom_Text(s, P(t))`. The forge text says `P` has left adjoint `F` and then writes `P ⊣ F`, and states `P(F(s))` recovers `s` by an external model call.
- **why_it_lost_witness:** If `F` sends a section to text and `P` sends text to a section, the left hom-set asks for `F(s)` as a presheaf object and the right hom-set asks for `s` as a text object. Both sides disagree with Definitions 2.1 and 2.2 on lines 255-263. `F ⊣ P` and `P ⊣ F` are not the same order. The free monoid on a one-element set has underlying word-set larger than that one-element set, so the forgetful composite is not the identity. No Lean name for this functor was opened.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. A finite carrier, a total map both ways, and a counted hom-set equality in `int`, with `AuthorityEffect: None`.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-004

- **losing_id:** LOSS-004
- **category:** ArchitecturalConflict
- **survey:** B1 item 4
- **source_file_and_line:** `experiments/anomalon/omega_engine_v0/_textbooks/003_the_sieve.md:642-667` and `:679-688`; `experiments/anomalon/omega_engine_v0/_textbooks/textbook.md:106-107`; `experiments/anomalon/omega_engine_v0/unified_trace_system.md:61` and `:132-138`; `experiments/anomalon/omega_engine_v0/unified_narrative_system.md:133-150`
- **claim_or_mechanism:** The `CRYSTALLIZED` branch is treated as promotion into immutable tower knowledge. The algorithm requires defect below a cutoff and irreducible defect `0`. The prose at 642-645 omits that zero conjunct. Lines 682-686 add trap severity and a novelty check the algorithm block does not apply. No `authorized_by` field is in the opened schema.
- **why_it_lost_witness:** Promotion is the verdict token itself. Under these Terms, `AuthorityEffect` stays `None` and `authorized_by` stays `None`. A machine label does not mint immutable knowledge. The trace uses the same token as the DPO chosen class.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Store the label as data only. An offline human `Receipt` is required before any tower write. That rule is not in the opened files.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-005

- **losing_id:** LOSS-005
- **category:** ScopeOverclaim
- **survey:** B1 item 5
- **source_file_and_line:** `experiments/anomalon/architecture_review/099_project_anomalon/self_derivation_sigma_omega.md:253-261`; `experiments/anomalon/architecture_review/099_project_anomalon/README.md:45`
- **claim_or_mechanism:** ENC-1252, ENC-1253, and ENC-1254 are printed with a carried high status. The same block says none of the three identifiers exists in `omega_engine/research/encyclopedia/`, that a repository search had zero hits, and that no ENC status may be cited from the section until the entries are minted or the section is retracted.
- **why_it_lost_witness:** The three bullets remain in the file. A search of `experiments/anomalon/MASTER_FILE_LIST.tsv` returned no row for `ENC-1252`. The encyclopedia directory was not opened. The monograph's own lines are enough on these Terms.
- **winning_replacement_in_woland_swarm:** Retract the three bullets, or add real entries. This register does not mint them. A replacement entry is PROPOSED_NEW_ARTIFACT.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-006

- **losing_id:** LOSS-006
- **category:** ScopeOverclaim
- **survey:** B1 item 6
- **source_file_and_line:** `experiments/anomalon/architecture_review/099_project_anomalon/self_derivation_sigma_omega.md:7`, `:12-21`, `:70-76`, `:116`, `:173-176`, `:211-216`, `:224-237`
- **claim_or_mechanism:** Status is `RELEASED` and the blue-team box states lawful growth as an if-and-only-if. Theorem 7.1 is retyped as a definition of `CanGrow`. Nilpotency of `d` and stop-list exhaustiveness are marked `OPEN` (`PL-OE003-4`, `PL-OE003-5`). The bridge text says only one direction is mechanized and names Lean paths that are not TSV rows.
- **why_it_lost_witness:** A search of `MASTER_FILE_LIST.tsv` returned no row for `008_omega_engine_master`, `_tables_of_contents`, or `GttcQBridge`. Those Lean files were not opened, so the names stay citations. The growth heading does not discharge nilpotency, stop-list exhaustiveness, or the biconditional as a theorem. `AuthorityEffect: None` on lines 100-104 does not lose.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Either retitle Theorem 7.1 as a definition and drop the if-and-only-if thesis, or supply a carrier where `PL-OE003-4` and `PL-OE003-5` are closed.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-007

- **losing_id:** LOSS-007
- **category:** ArchitecturalConflict
- **survey:** B2-01
- **source_file_and_line:** `experiments/anomalon/WOLAND_RETINUE_V01_OUTLINE.md:70-71` and `:99-100`; `experiments/anomalon/PHASE2_RESEARCH_DESIGN.md:63`; `experiments/anomalon/GROK_WOLAND_SWARM_CONSOLIDATION_PROMPT.md:81`; `experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md:159`; `experiments/anomalon/woland/tests/test_wave1_woland.py:410-414`; `experiments/anomalon/architecture_review/non_woland_swarm_design.md:9` and `:15-20`
- **claim_or_mechanism:** One `DeterministicScheduler` with `max_parallelism == 1` is drawn over `WF_RESEARCH_PFP`, `OEARS`, and `Teamwork`. PHASE2 assigns `7-act`, `8-stage`, and `11/12-stage` in that order. The consolidation prompt assigns `WF_RESEARCH_PFP` `8-stage` and `OEARS` `7-stage`. P5 assigns Symbol Game `11`, `WF_RESEARCH_PFP` `8`, and `SwarmSpecialization` `7` acts. The wave-1 test accepts four envelopes, including both Teamwork `11` and Teamwork `12`.
- **why_it_lost_witness:** The opened lines do not share one transition table. A clean merge under `max_parallelism == 1` is not established. The non-Woland note is a separate five-seat controller. It does not repair this cardinality clash.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. One named stage alphabet and one transition table per stack, checked before any shared scheduler is treated as feasible (`RQ-WOL-04`).
- **test_or_theorem_ref:** `experiments/anomalon/woland/tests/test_wave1_woland.py:410-423` records the four-envelope acceptance. A single-table refusal test is PROPOSED_NEW_ARTIFACT.

## LOSS-008

- **losing_id:** LOSS-008
- **category:** ArchitecturalConflict
- **survey:** B2-02
- **source_file_and_line:** `experiments/anomalon/WOLAND_CRATE_BOUNDARY_REVIEW.md:69-72` and `:87`; `code/rust/core/wire_primitives/refusal.rs:45-51`
- **claim_or_mechanism:** The review states `223` scaffolds and `84` `BoundaryRecord` structs with an eight-hex suffix in `omega_woland/src/`, with `0` cross-file production callers, and names one generic `BoundedAdmitter` as the replacement. `code/rust/anomalon/crates_rs` is not a directory on this checkout.
- **why_it_lost_witness:** `BoundaryRecord29844fd0` is marked `dead_code` and carries `admitted_items` and `capacity_bound`. A search found further `BoundaryRecord` structs with eight-hex suffixes under `code/rust/`. A search for `BoundedAdmitter` in `*.rs` returned no matches. The `84` and `223` figures stay review claims. This seat did not re-count them.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. One shared bound type. The name `BoundedAdmitter` is not on disk.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-009

- **losing_id:** LOSS-009
- **category:** ArchitecturalConflict
- **survey:** B2-03
- **source_file_and_line:** `experiments/pfp/pfp/use_cases/pfp_prompt.py:22-51`; `experiments/anomalon/pfp/contracts.py:7-8` and `:37-47`
- **claim_or_mechanism:** `stimulus()` strips a fixed denylist (`held_out_terms`, `test_databases`, `ground_truth`, `optimal_cost`, `solution`, `category`, `note`, `oracle_answer`, `host_diagnostics`, `judge_diagnostics`, `checker_diagnostics`, `expected`, plus `expected_*` and `*_expected`). Keys outside that set stay. `StimulusProjectionV1` defines `ALLOWED_STIMULUS_KEYS` in a contract file that does not replace `stimulus()`.
- **why_it_lost_witness:** A denylist that omits a synonym still projects the synonym. The allowlist contract is a separate module.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Wire `ALLOWED_STIMULUS_KEYS` as the projection used by `stimulus()`, and refuse unknown keys.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-010

- **losing_id:** LOSS-010
- **category:** UncompiledOrFloatDefect
- **survey:** B2-04
- **source_file_and_line:** `experiments/pfp/ops/adversary/use_cases/software_dev_bout_use_case.py:542` and `:600-601`; `experiments/pfp/ops/adversary/use_cases/base_swarm/adversary_swarm.py:113-141`; `experiments/anomalon/PHASE2_RESEARCH_DESIGN.md:61`; `experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md:123`
- **claim_or_mechanism:** PHASE2 still says `adversary_swarm.py` lines 113-116 use `json.dumps(..., default=str)`. Those opened lines now refuse `float` inside `_canonicalize_omega_v1` and call `json.dumps` without `default`. The same coercion remains in the software-dev evidence digest. The summary stores `float(valuation.phi_1)` and `float(valuation.gamma_2)`. P5 still pins `OBS-02` to `woland_swarm.py` and `gluing_wal.rs`. Those two files were not opened.
- **why_it_lost_witness:** Line 542 is `json.dumps(evidence_payload, sort_keys=True, ensure_ascii=False, default=str)` hashed as the evidence digest. `default=str` coerces values the canonical path refuses. The `float` casts are not `fractions.Fraction` grades.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Reuse the float-refusing digest already present in `adversary_swarm.py` `_digest` for this evidence payload, and store masses as exact rationals.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-011

- **losing_id:** LOSS-011
- **category:** MathematicalRefutation
- **survey:** B2-05
- **source_file_and_line:** `experiments/anomalon/architecture_review/swarm3/review_293.md:59-65`, `:90-92`, `:126-127`, and `:146-155`; `experiments/anomalon/architecture_review/swarm3/problems/phase_kernels_place_cost.md:36-48`; `experiments/anomalon/architecture_review/non_woland_swarm_design.md:123`
- **claim_or_mechanism:** The completed census is `p=5`: `144` dephased tables, `90000` canonical cases, `480` accepted representatives. Mixed differences along `x=0` for `Wxy=(sigma(y)-sigma(x))^2 mod 5` with `sigma=(0,2,1,3,4)` are recorded as `(2,4,2,1,1)`, while `a(y-x)^2+b(y-x)+f(y)-f(x)+g(x)` has constant mixed difference `-2a`. At `p=7`, `Wxy=xy+2y^2` gives `K^2=G(2)K'` with `W'xy=6x^2+5xy+y^2` and `(K')^2=7J`, so the square leaves the all-entry-phase class.
- **why_it_lost_witness:** The review says the `p=7` question does not inherit completeness from `p=5`. The phase-kernel note repeats that no `p=7` completeness follows. The non-Woland controller tells a replay of the `p=5` counterexample and does not state this `p=7` exit. Treating the `p=5` census as a classification of the `p=7` family loses.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Keep the `p=5` census as a `p=5` `Receipt`. A `p=7` family claim needs its own exact integer census.
- **test_or_theorem_ref:** The census text is the witness. A replay harness in `woland_swarm` is PROPOSED_NEW_ARTIFACT. The review says the committed Rust test was not compiled in that note.

## LOSS-012

- **losing_id:** LOSS-012
- **category:** ScopeOverclaim
- **survey:** B2-06
- **source_file_and_line:** `experiments/anomalon/005_oewoland/00_index.md:40`; `experiments/pfp/ops/adversary/use_cases/software_dev_bout_use_case.py:217-225`, `:522`, and `:593-594`
- **claim_or_mechanism:** The index says `software_dev_bout_use_case.py:587` writes `techne_skills_invoked` from `mapped_skills`, and that one label is `.agents/quarantine` at `:220`.
- **why_it_lost_witness:** Lines 217-225 still put `".agents/quarantine"` in `mapped_skills`. Line 522 sets `skills_executed` to `[]`. Lines 593-594 copy labels into `techne_skills_declared` and set `techne_skills_invoked` to `[]`. The index line number does not match the current write. The labels are not runs.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. A skill id enters an invoked field only with an execution `Receipt`. A directory string is not a run.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-013

- **losing_id:** LOSS-013
- **category:** ScopeOverclaim
- **survey:** B2-07
- **source_file_and_line:** `experiments/anomalon/005_oewoland/00_index.md:41`; `experiments/pfp/ops/adversary/infrastructure/research/stage_routes.py:150-156`; `experiments/pfp/ops/adversary/infrastructure/research/skill_resolution.py:9-18` and `:35`
- **claim_or_mechanism:** The index lists seven ids with no skill folder, including six `paper-*` ids and `omega-old-man-chatgpt-red-team`, at a historical line range. The opened route table still routes the six `paper-*` ids.
- **why_it_lost_witness:** `.agents/skills/paper-redteam-dialogue/SKILL.md` is not on this checkout. A search of `.agents/skills/**/SKILL.md` returned no `paper-redteam-dialogue` hit. `skill_resolution.py` maps those paper ids to other package names and sets `executed` to `False`. Resolution is not a run. The historical `7/18` ratio was not re-counted. The seventh id was not in the opened route window.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Route only ids whose package file is present, and keep `executed` false until a run `Receipt` exists.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-014

- **losing_id:** LOSS-014
- **category:** ScopeOverclaim
- **survey:** B2-08
- **source_file_and_line:** `experiments/anomalon/005_oewoland/00_index.md:30-34` and `:42`; `experiments/pfp/ops/adversary/infrastructure/research/skill_resolution.py:17-18` and `:35`
- **claim_or_mechanism:** The index pins missing `/research` and `/deep-research` skills and a pytest collection failure to revision `201dc8d` under `omega_engine_woland`.
- **why_it_lost_witness:** `skill_resolution.py` maps `research` and `deep-research` to other ids and sets `executed` to `False`. The gate file and `pytest.ini` named by the index were not opened. This row does not restate that pytest stop as a current run result. The losing item is the unexecuted label.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Same execution `Receipt` rule as LOSS-012. `test_swarm_specialization_gate.py` stays outside this checkout.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-015

- **losing_id:** LOSS-015
- **category:** ScopeOverclaim
- **survey:** B2-09
- **source_file_and_line:** `experiments/anomalon/000_oepfp/00_current_source_map.md:9-13`; `experiments/pfp/pfp_core/__init__.py:20`; `experiments/pfp/eis/domain/pharmacy_catalog.py:36-44`; `experiments/pfp/pfp_core/caller_feedback.py:22`; `experiments/pfp/eis/antibodies/pharmacy_catalog.json:1-4`
- **claim_or_mechanism:** The education map says there is no top-level `pfp/` directory, that caller feedback lives at a World C path, and that `eis/antibodies/pharmacy_catalog.json` is not on disk.
- **why_it_lost_witness:** Repo-root `eis/antibodies/pharmacy_catalog.json` was not opened and is not the deposited file. `experiments/pfp/eis/antibodies/pharmacy_catalog.json` opens with an `antibodies` object. `REPO_ROOT` is the parent of `pfp_core`, which is `experiments/pfp`. The catalog resolver returns `repo_root / "eis" / "antibodies" / "pharmacy_catalog.json"` unless a byte source selects `_ic/cdc/antibodies/pharmacy_catalog.json`. `caller_feedback.py` imports that repository. The map still teaches the World C miss and does not name the deposited path.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Point the education map at `experiments/pfp/eis/antibodies/pharmacy_catalog.json` and at `experiments/pfp/pfp_core/caller_feedback.py`.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-016

- **losing_id:** LOSS-016
- **category:** ArchitecturalConflict
- **survey:** B2-10
- **source_file_and_line:** `experiments/anomalon/000_oepfp/00_current_source_map.md:13`; `experiments/pfp/pfp/infrastructure/immune_fence.py:25-30`
- **claim_or_mechanism:** The source map says `NativeImmuneFenceRenderer` reads a v1 `error` field on a v2 refusal envelope and that this is an unfixed report.
- **why_it_lost_witness:** On the opened Python, `render` calls `immune_fence_render` and, when `reply.value["success"]` is false, raises `ImmuneFenceRefusal` from `reply.value["error"]`. The Rust envelope that would show a v2 field name was not opened. Refusal on this path still keys `success` and `error`.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. One refusal record with a named code field shared by the host reply and the Python renderer.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-017

- **losing_id:** LOSS-017
- **category:** ArchitecturalConflict
- **survey:** B2-11
- **source_file_and_line:** `experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md:130`; `code/rust/math/operad_theory/foundation/colour.rs:16-24`
- **claim_or_mechanism:** P5 names `OperadColour::new` as an unvalidated `String` (`OBS-03`).
- **why_it_lost_witness:** `OperadColour::new` accepts any non-empty trimmed string. No closed ten-colour check is in that function.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. A closed colour constructor. The live `new` stays open on these lines.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-018

- **losing_id:** LOSS-018
- **category:** ArchitecturalConflict
- **survey:** B2-12
- **source_file_and_line:** `experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md:131`; `code/rust/protocol/operad_canon/types.rs:528-534`
- **claim_or_mechanism:** P5 flags `operand_ddc_motif: "CP"` (`OBS-04`). The eight DDC letters do not include `P`.
- **why_it_lost_witness:** The opened record lists values `CE`, `CM`, `CP`, `CR`, `EM`, and `ID`, and the decision text says `P` is not a DDC letter. The `OearsV1` trailing-`T` half of that obstruction was not reopened.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Drop `CP` from the motif list, or extend the letter alphabet only by an explicit closed-enum edit.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-019

- **losing_id:** LOSS-019
- **category:** ArchitecturalConflict
- **survey:** B2-13
- **source_file_and_line:** `code/rust/runtime/symbol_host_runtime/operand.rs:109-124` and `:165-175`; `code/rust/runtime/symbol_host_runtime/lib.rs:154-155`
- **claim_or_mechanism:** `select_operands_for_injection_checked` returns `UnpromotedOperandRefused` when status is not `Promoted`. `select_operands_for_injection` still `continue`s on that status. Both functions are exported.
- **why_it_lost_witness:** The checked path does not retire the silent path. A caller of the unchecked export skips an unpromoted operand without a refusal.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Export only the checked function, or make the silent function return the same refusal.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-020

- **losing_id:** LOSS-020
- **category:** ArchitecturalConflict
- **survey:** B2-14
- **source_file_and_line:** `code/rust/runtime/symbol_host_runtime/operand.rs:17-19`; `code/rust/anomalon/omega_engine/crates_rs/omega_woland_bench/src/learn/warm.rs:19-20`
- **claim_or_mechanism:** `MAX_OPERAND_TOKENS` is `400` per operand in `operand.rs`, beside `MAX_TOTAL_INJECTED_TOKENS` `1200`. The same const name is `1200` in `warm.rs`, beside `MAX_OPERANDS` `3`.
- **why_it_lost_witness:** One identifier is a per-operand ceiling in one file and a total ceiling in the other (`OBS-06`).
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Distinct const names for the per-operand cap and the total cap, both exact integers.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-021

- **losing_id:** LOSS-021
- **category:** ArchitecturalConflict
- **survey:** B2-15
- **source_file_and_line:** `code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs:25-26`; `experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md:149`
- **claim_or_mechanism:** P5 contrasts `allostery.rs` `1..=16` with `pfp_turn_loop.rs` `MAX_HILL_COEFFICIENT = 1024` (`OBS-07`).
- **why_it_lost_witness:** The opened loop sets `MAX_HILL_COEFFICIENT` to `1024`. The `1..=16` file was not opened in this pass. The contrast stands as a review sentence plus the live `1024` constant.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. One Hill coefficient bound in `1..=16` on exact rationals, after `allostery.rs` is reopened.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-022

- **losing_id:** LOSS-022
- **category:** ArchitecturalConflict
- **survey:** B2-16
- **source_file_and_line:** `experiments/pfp/pfp/infrastructure/yaml/stages/controller.yaml:3`; `experiments/pfp/pfp/infrastructure/yaml/pfp_data_types.yaml:1668` and `:1716-1726`; `experiments/pfp/pfp/infrastructure/yaml/contracts/pfp_stage_transition_contract.yaml:23-24`; `experiments/anomalon/000_oepfp/_how_to_play/10_eight_stage_pipeline.md:1-8`; `experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md:159`
- **claim_or_mechanism:** `public_stage_count` is `11` in `controller.yaml`. `pfp_data_types.yaml` sets stage `maximum: 8` and describes an 8-stage controller whose `public_stage_count` default is `8`. The transition contract says all 8 stages execute. The how-to page teaches stages 1-8 and points at `pfp/domain/stages/stages.py`, a path that is not the `experiments/pfp` tree. P5 marks this clash (`OBS-08`).
- **why_it_lost_witness:** These schemas do not name one stage count. This row is the stage-schema clash. LOSS-007 is the research-stack cardinality clash. They are not the same table.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. One integer `public_stage_count` shared by the controller, the data-type bound, the transition contract, and the how-to page.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-023

- **losing_id:** LOSS-023
- **category:** UncompiledOrFloatDefect
- **survey:** B2-17
- **source_file_and_line:** `code/rust/runtime/symbol_host_runtime/prompt_artifact.rs:770-777`; `code/rust/runtime/symbol_host_runtime/driver.rs:213-247`
- **claim_or_mechanism:** `float_repr` parses magnitudes that contain `.`, `e`, or `E` with `parse::<f64>()` (`OBS-09`).
- **why_it_lost_witness:** The opened driver window sets `residual_colour` to `Open`, `Closed`, or `Exact` and passes `state.current_phi1` and `state.current_gamma2` without an `as f64` cast on those lines. The colour mismatch named in older notes is not what these driver lines show. The `f64` parse in `float_repr` is the remaining loss.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Refuse a magnitude that is not an integer or an exact rational, and do not parse it as `f64` on a canonical path.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-024

- **losing_id:** LOSS-024
- **category:** UncompiledOrFloatDefect
- **survey:** B2-18 and B3-L10
- **source_file_and_line:** `code/rust/protocol/operads/skill_garden.rs:18`, `:61-66`, `:159`, `:171`, and `:202-204`; `code/rust/math/operad_theory/geometric/little_disks.rs:7-49`; `experiments/qm_reasoner/epic_oe_woland_rust_005_quantum_deliberation_and_density_geometry_plan.md:51-57`
- **claim_or_mechanism:** Skill-garden promotion types `max_candidate_fraction` as `f64`, divides microsecond spans by `as f64`, compares that value to `minimum_ledger_days as f64`, and compares `candidates.len() as f64 / roster.len() as f64` to the `f64` ceiling. Little disks use `Vec<f64>`, `radius: f64`, `sqrt` of summed squares, and `1e-9` slack. The qm plan lists `von_neumann_entropy -> f64`, `fidelity -> f64`, and `Complex<f64>`.
- **why_it_lost_witness:** A finite check that refuses a non-finite `max_candidate_fraction` does not make a finite `f64` ratio an exact grade. Disk containment with `1e-9` slack is not an integer comparison. The qm file is a plan. `qr_finite.py` was not reopened here. P5 line 165 names the same skill-garden and little-disk sites.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT relative to `skill_garden.rs`: integer microseconds and exact rational cross-multiplication. Little-disk `f64` stays off canonical grading. The plan's `f64` methods stay out of the finite checker.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-025

- **losing_id:** LOSS-025
- **category:** ArchitecturalConflict
- **survey:** B2-19 and B3-L01
- **source_file_and_line:** `code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs:1-11` and `:138-152`; `experiments/pfp/pfp/domain/immune/danger_gate.py:1-6` and `:244-261`; `experiments/pfp/eis/domain/danger_gate.py:1-16`, `:142-156`, and `:183-204`
- **claim_or_mechanism:** Both legacy copies say they are not the OEEIS gate. On zero Signal-1 matches and a severe Signal 2, the Rust arm `(false, Some(s))` returns `DEFENSIVE_LOCKDOWN` when `severe` is true. The Python case sets `DEFENSIVE_LOCKDOWN`, `is_refusal` true, and disposition `REFUSE` for `HIGH` or `CRITICAL`. Neither copy calls an independence check. P5 line 166 also names this lockdown. The `Rational64` half of that P5 sentence was not reopened.
- **why_it_lost_witness:** A single Signal 2 with severity `HIGH` or `CRITICAL` and an empty Signal-1 list selects lockdown on the legacy arms. The OEEIS file keeps Signal 2 alone at `DIAGNOSTIC_ONLY` with `is_suppressed` false for every severity, and `evaluate_independent` refuses a derived Signal 2 before `evaluate`.
- **winning_replacement_in_woland_swarm:** Keep the OEEIS branch: Signal 2 alone stays diagnostic, and suppression needs both signals. Quarantine of the two legacy copies is still an open edit. A `woland_swarm` copy of that branch is PROPOSED_NEW_ARTIFACT.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT. The OEEIS function is the pattern. It was not executed in this pass.

## LOSS-026

- **losing_id:** LOSS-026
- **category:** ArchitecturalConflict
- **survey:** B3-L02
- **source_file_and_line:** `code/rust/protocol/pfp_immune/main.rs:83-87` and `:295-343`; `experiments/pfp/pfp_core/immunity.py:7-18`
- **claim_or_mechanism:** `DecideInput` has `signal1_matches`, `danger_score`, and `threshold`. `danger_present` is `danger_score > threshold`. The arm `(false, true)` returns status and disposition `HOLD_OR_REPAIR`. There is no observer field and no `TWO_SIGNAL_COLLAPSE` arm in this function. The Python table uses the same label for host danger with no rule match, and it documents an independence check this Rust wire does not carry.
- **why_it_lost_witness:** Input `signal1_matches: []`, `danger_score` `1/1`, `threshold` `1/2` selects the source arm `HOLD_OR_REPAIR`. That input was not executed in this pass. The shared row is the disposition label for danger-without-match. The files do not agree on independence.
- **winning_replacement_in_woland_swarm:** The OEEIS conjunction in LOSS-025 is the rule. A `DecideInput` that carries observer identity and a collapse refusal is PROPOSED_NEW_ARTIFACT.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-027

- **losing_id:** LOSS-027
- **category:** ArchitecturalConflict
- **survey:** B3-L03
- **source_file_and_line:** `experiments/pfp/operads/domain/anti_skills/research_papers.py:5-6` and `:634-640`; `experiments/pfp/eis/antiskills/admitted/registry.json:1-5`; `experiments/pfp/eis/antiskills/admitted/truth_boundary_v2/verified-registry.json:1`; `experiments/pfp/operads/skill_operad/yaml/op_inventory.yaml:60`, `:100`, `:107`, `:114`, `:156`, `:163`, `:207`, `:214`, and `:249`; `experiments/anomalon/003_oeeis/00_index.md:6-11`
- **claim_or_mechanism:** The research-paper module docstring says 86 active anti-skills. The tuple's last constructor is number 87, `ANTI-MD004-ASTERISK-LIST-STYLE`. The admitted registry has `"specs": []`. The verified-registry file is one JSON line that matches `"status":"PROPOSED"` and `runtime_enforcement`. The YAML lists eight `anti_ops` (`glossa.refuse_missing_claim_envelope`, `sfh.refuse_bare_except`, `sfh.refuse_pass_handler`, `sfh.refuse_rust_unwrap`, `gti.refuse_sys_path_hack`, `gti.refuse_duplicate_test_basename`, `ara.refuse_unrecomputed_hash`, `ara.refuse_undeclared_omission`) and `anti_ops: []` on `meta-no-comments`. The syllabus still names `.agents/antibodies/` and `.agents/antiskills/admitted/registry.json`.
- **why_it_lost_witness:** The top-level listing of `.agents/` does not contain `antibodies/` or `antiskills/`. The docstring count 86 does not match constructor number 87. These stores are not one registry. `resolver.py` was not opened, so this row does not claim what a resolver reads.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. One anti-op type owned by one store.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-028

- **losing_id:** LOSS-028
- **category:** ArchitecturalConflict
- **survey:** B3-L04
- **source_file_and_line:** `code/rust/protocol/epistemic_immune_system/regulation.rs:1-6`, `:27-31`, and `:67-86`; `experiments/pfp/operads/domain/operad/treg.py:1-9`, `:93-108`, and `:149-154`; `experiments/pfp/eis/domain/treg.py:101`, `:194`, `:221-222`, and `:256-263`; `experiments/anomalon/003_oeeis/00_index.md:31`; `experiments/anomalon/002_oeop/levels/level_05_regulatory_treg_supervision_and_antibody_synthesis.md:49-54`
- **claim_or_mechanism:** Rust `TregSupervisor::default` sets `Ratio::new(1, 10)` and `min_samples_for_evaluation: 10`, and suspends when `FP * q > (TP + FP) * p` on `BigUint` after the sample floor, for an admitted id. Operad Python defaults to `Fraction(2, 5)` and `min_suppressions` 3, and downgrades when false-positive count over suppressed count is strictly above that threshold. EIS Python defaults to `Fraction(1, 5)` and synthesizes a record when signal-1-only count over trigger count is at least `tau`, with no sample floor in `synthesize_treg`. The syllabus labels Level 08 with threshold `40%`. The operad level sets `tau = 2/5` and sample floor 3.
- **why_it_lost_witness:** Three predicates. A ratio of `1/10` can sit under both Python cuts and over the Rust cut, depending on the counts. The Rust file states the proportion is `FP/(TP+FP)`, not `FP/(FP+TN)`. None of these rows supplies true negatives.
- **winning_replacement_in_woland_swarm:** One FDP policy, `1/10`, minimum 10 samples, `FP/(TP+FP)` only, as in `regulation.rs`. The other two defaults and the Level 08 `40%` line stay losing drift. A `woland_swarm` copy is PROPOSED_NEW_ARTIFACT.
- **test_or_theorem_ref:** `code/rust/protocol/epistemic_immune_system/regulation.rs:67-86` is the predicate. A shared exact-integer test is PROPOSED_NEW_ARTIFACT.

## LOSS-029

- **losing_id:** LOSS-029
- **category:** ScopeOverclaim
- **survey:** B3-L05
- **source_file_and_line:** `experiments/pfp/pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml:23-64`
- **claim_or_mechanism:** Stored totals are baseline `18162` and compressed `1270` input tokens over denominator 7. The file stores the display string `18162/1270 = 14.3007874016x` and `compressed_stored_lexical_pass_count: 7`. The scope text says the historical lexical classifier can accept empty text and that `pilot_008` records a zero-output seed arm with `passed=true`. `fresh_provider_replay` is false and `general_efficacy_established` is false.
- **why_it_lost_witness:** The same YAML block is the witness. The seven pilot JSON paths are cited inside the YAML. Those JSON files were not opened. The exact stored ratio is the integer pair `18162` and `1270`. The decimal display is not a grade.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Refuse promotion arguments that use this ratio or the `7/7` lexical flags as semantic verification.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-030

- **losing_id:** LOSS-030
- **category:** ScopeOverclaim
- **survey:** B3-L06
- **source_file_and_line:** `experiments/pfp/pciv/use_cases/lamarckian_loop.py:93-117` and `:248-284`
- **claim_or_mechanism:** `extract_cochain_from_ast` is typed `NoReturn`. It builds a dependency complex, calls `PROMPT_COCHAIN_COMPLEX_PROFILE.admit` on integer boundaries `d0` and `d1`, then raises `UnmeasuredCurvatureRefusal` with code `UNMEASURED_CURVATURE`. The exception sets `gamma2` and `xi` to `None` and `published` to false.
- **why_it_lost_witness:** Any `sources` dict that reaches the `raise` does not construct `CochainResidualV1`. A caller that needs `gamma2` and `xi` does not get them from this method. Filling those fields with `0/1` from the AST alone is not present in the opened lines and would be a separate loss.
- **winning_replacement_in_woland_swarm:** Keep the refusal. An exact `gamma2`/`xi` solver `Receipt` wired into this method is PROPOSED_NEW_ARTIFACT.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-031

- **losing_id:** LOSS-031
- **category:** UncompiledOrFloatDefect
- **survey:** B3-L07
- **source_file_and_line:** `experiments/qm_reasoner/lean4/QuantumReasoning.lean:1-11`; `experiments/qm_reasoner/docs/quantum_reasoning_mathlib_sketch.lean:1-12`; `experiments/qm_reasoner/docs/README.md:12`; `experiments/qm_reasoner/evidence/qm_reasoner_verification_receipt.json:3-18`
- **claim_or_mechanism:** Both Lean files `import Mathlib`. Each header says the file has not been compiled. `QuantumReasoning.lean` says it is not a Lake target. The `Receipt` Lean command is only `QuantumReasoningCore.lean` under `leanprover/lean4:v4.33.0` with `-DwarningAsError=true`.
- **why_it_lost_witness:** The `Receipt` `lean.module` field names only `QuantumReasoningCore.lean`. The two Mathlib files are outside that command. This pass did not rerun Lean. Density, entropy, fidelity, POVM, and Majorana statements in the Mathlib files are not covered by that `Receipt`.
- **winning_replacement_in_woland_swarm:** Keep `QuantumReasoningCore.lean` (`import Init`) as the compiled algebraic core named by the `Receipt`. Do not cite the Mathlib files as a Lean `Receipt`. A `woland_swarm` Lean file is PROPOSED_NEW_ARTIFACT.
- **test_or_theorem_ref:** `experiments/qm_reasoner/evidence/qm_reasoner_verification_receipt.json:13-18`

## LOSS-032

- **losing_id:** LOSS-032
- **category:** ScopeOverclaim
- **survey:** B3-L08
- **source_file_and_line:** `experiments/qm_reasoner/lean4/QuantumReasoning.lean:79-92`
- **claim_or_mechanism:** `TrajectoryTelemetry.criticalVelocity` defaults to the real literal `2.0`. `evaluateTrajectoryGuard` returns `triggerSocraticElenchus` when `qfiVelocity > criticalVelocity`, otherwise `nominal`. No derivation of the constant `2` appears in that definition. The identifier in source is `criticalVelocity`, not `v_Q`.
- **why_it_lost_witness:** Changing the field changes the branch. The file is the uncompiled sketch in LOSS-031. The opened definition does not derive the cutoff.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. If a threshold remains, store it as an exact rational parameter on the `Receipt`, not as a derived constant.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-033

- **losing_id:** LOSS-033
- **category:** TautologicalOrVacuousGate
- **survey:** B3-L09
- **source_file_and_line:** `experiments/qm_reasoner/lean4/QuantumReasoning.lean:4` and `:290-317`; `experiments/qm_reasoner/docs/quantum_reasoning_mathlib_sketch.lean:310-317`; `experiments/qm_reasoner/lean4/QuantumReasoningCore.lean:190-210`; `experiments/qm_reasoner/evidence/qm_reasoner_verification_receipt.json:43`
- **claim_or_mechanism:** `executeSwarmBout` returns `SwarmEnvelope _ .none`. `swarm_never_mints_authority` takes `hSwarm : eff = .none` and an unused `_out`, then rewrites and `decide`s `eff ≠ .kernelCertified`. The header says that hypothesis is the claim.
- **why_it_lost_witness:** The hypothesis `eff = .none` is the content of the inequality. `QuantumReasoningCore.lean` defines `boutEnvelope` at `.none` and `certifiedEnvelope` at `.kernelCertified`. `authority_two_constructor_boundary` records that the two tags differ while each payload is returned. The Mathlib theorem was not in the `Receipt` Lean command.
- **winning_replacement_in_woland_swarm:** The two-constructor statement in `QuantumReasoningCore.lean`, not `swarm_never_mints_authority`. A `woland_swarm` copy that keeps a non-vacuous constructor split is PROPOSED_NEW_ARTIFACT.
- **test_or_theorem_ref:** `experiments/qm_reasoner/lean4/QuantumReasoningCore.lean:206` and `Receipt` key `authority_two_constructor_boundary`

## LOSS-034

- **losing_id:** LOSS-034
- **category:** MathematicalRefutation
- **survey:** B4-01
- **source_file_and_line:** `experiments/myasi/myasi.py:68-70` and `:280-287`; `experiments/myasi/test_myasi.py:36-51`; `experiments/myasi/Myasi.lean:39-42`; `experiments/myasi/PROPOSAL.md:34` and `:81`
- **claim_or_mechanism:** Treating the identity lift as a repair that clears an obstruction.
- **why_it_lost_witness:** `identity_obstruction_after` returns the bit it was given. On discharge, repair `"identity"` stores that bit and refuses with `identity_keeps_obstruction` when the bit stays true. The opened test expects that reason, both obstruction bits true, and `authorized` false. `Myasi.lean` defines `obs` as the constant true map on `Unit` and states `obs () = true` and `obs (id ()) = true`. That statement holds because the predicate is constantly true. It does not exhibit a nontrivial section.
- **winning_replacement_in_woland_swarm:** The refusal code in `one_step`. A general section calculus is not in this folder. PROPOSED_NEW_ARTIFACT for a two-point carrier whose identity endomorphism is refused and whose non-identity transport is a separate case.
- **test_or_theorem_ref:** `experiments/myasi/test_myasi.py:36-51`

## LOSS-035

- **losing_id:** LOSS-035
- **category:** MathematicalRefutation
- **survey:** B4-02
- **source_file_and_line:** `experiments/myasi/myasi.py:124-141`; `experiments/myasi/test_myasi.py:66-72`; `experiments/myasi/Myasi.lean:56-63`; `experiments/myasi/PROPOSAL.md:36` and `:77`
- **claim_or_mechanism:** Counting a loop as lowering the number of undirected components.
- **why_it_lost_witness:** `component_count` unites endpoints only when they differ. On vertices `("a", "b")`, the function's empty edge list and the loop `(("a", "a"),)` both leave two roots, and the edge `(("a", "b"),)` joins them. The opened test expects `empty == 2`, `loop == 2`, `edge == 1`. Lean `componentsAfterLoop` is the identity on `Nat`, and `componentsAfterEdge` is subtraction of 1. Those statements do not take a vertex set or an edge.
- **winning_replacement_in_woland_swarm:** `graph_component_report` for the two-vertex fixture. A graph-carrying Lean statement is PROPOSED_NEW_ARTIFACT.
- **test_or_theorem_ref:** `experiments/myasi/test_myasi.py:66-72`

## LOSS-036

- **losing_id:** LOSS-036
- **category:** MathematicalRefutation
- **survey:** B4-03
- **source_file_and_line:** `experiments/myasi/myasi.py:73-103`; `experiments/myasi/test_myasi.py:54-63`; `experiments/myasi/Myasi.lean:44-54`; `experiments/myasi/PROPOSAL.md:34` and `:90`
- **claim_or_mechanism:** Reading a cancelled boundary as an empty fiber, or as the zero cycle.
- **why_it_lost_witness:** The triangle cycle `(1, 1, 1)` has boundary `(0, 0, 0)`. The record sets `zero_sum_is_empty_fiber` to the constant `False` and sets `admits_retraction` by comparing the cycle, not the boundary, to `(0, 0, 0)`. Lean states `triangleBoundary (1, 1, 1) = (0, 0, 0)` and `(1, 1, 1) ≠ (0, 0, 0)`. `triangle_obstruction` never calls `fiber_descent`. The two-point record uses `admits_retraction` for `boundary == (0, 0)` after `edge_boundary(0, 1, 2)` returns `(-1, 1)`. No fiber type appears in `Myasi.lean`.
- **winning_replacement_in_woland_swarm:** The constant flag plus the nonzero cycle. A paired fiber object is PROPOSED_NEW_ARTIFACT.
- **test_or_theorem_ref:** `experiments/myasi/test_myasi.py:54-63`

## LOSS-037

- **losing_id:** LOSS-037
- **category:** ScopeOverclaim
- **survey:** B4-04
- **source_file_and_line:** `experiments/myasi/myasi.py:31-65`; `experiments/myasi/test_myasi.py:13-18`; `experiments/myasi/Myasi.lean:10-27`; `experiments/myasi/PROPOSAL.md:24-26` and `:108`
- **claim_or_mechanism:** Identifying the stage demand count `s_n` with the dimension of a homology group.
- **why_it_lost_witness:** `demand_account` sets `s`, `d`, `b`, and `s_next` to lengths and refuses unless `s_next == s - d + b`. The opened test uses previous `{"a", "b", "c"}`, discharged `{"b"}`, born `{"d"}`, and expects `s_next == 3`. Lean `nextCount` is `previous - discharged + born` on a `Nat` structure. The proposal says `s_n` is not the size of a homology group. Neither `myasi.py` nor `Myasi.lean`, in the ranges opened, defines a homology rank. The ledger `0, 1, 2, 2, 4, 5, 6` is prose in `PROPOSAL.md:26`. The machine does not compute it.
- **winning_replacement_in_woland_swarm:** The set-cardinality account. A homology comparison is PROPOSED_NEW_ARTIFACT and is not required for the demand check.
- **test_or_theorem_ref:** `experiments/myasi/test_myasi.py:13-18`

## LOSS-038

- **losing_id:** LOSS-038
- **category:** ScopeOverclaim
- **survey:** B4-05
- **source_file_and_line:** `experiments/myasi/PROPOSAL.md:26` and `:118`; `experiments/myasi/README.md:19`; `experiments/0_u0_u1_genesis_results/reading_path/01_one_report_two_futures.md:83`, `:85`, and `:98-99`
- **claim_or_mechanism:** Treating the response-item minimum `(2, 1)` as a closed fresh-glyph increment from `S(2)` to `S(3)`.
- **why_it_lost_witness:** The proposal leaves the bridge open: spell the unary mark in the inherited alphabet, or show that every cheaper spelling fails. It says the `S(3)` item minimum of two items is not yet a glyph-count entry. The README records the same open bridge. The reading note says `TFQ-0514` stays open until a spelling and a reader policy are fixed, lists `MSS-2 = S(2)` under refuted labels, and names `mss2_ne_s2_base`. That Lean symbol was not opened. Glyph-packet files were not reopened and are not cited.
- **winning_replacement_in_woland_swarm:** The open-bridge sentences already on disk. A closed glyph spelling is PROPOSED_NEW_ARTIFACT.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-039

- **losing_id:** LOSS-039
- **category:** ArchitecturalConflict
- **survey:** B4-06
- **source_file_and_line:** `experiments/myasi/myasi.py:223`, `:269-270`, `:292`, `:302`, `:316`, and `:320-331`; `experiments/myasi/test_myasi.py:99-109` and `:134-154`; `experiments/myasi/PROPOSAL.md:46-52` and `:118`; `experiments/myasi/README.md:19` and `:46`
- **claim_or_mechanism:** The caller supplies `external_judge`, which unlocks discharge, build, and enlarge, and the caller supplies `joint_witness`, which is copied into `holds_jointly`.
- **why_it_lost_witness:** `external_judge` defaults to false. `_admit` refuses `self_authorization` when `not req.external_judge`. After that gate, the three moves copy `req.joint_witness` into `holds_jointly`. `one_step` then sets `authorized` to false. The opened tests cover `external_judge=False` and `external_judge=True` with `joint_witness=False`. No opened test sets `joint_witness` true, and no opened test passes a non-bool judge flag. The source still keys move acceptance on the caller field. The overwrite of `authorized` does not name the judge. The opened file has no `type(... ) is bool` test on that field.
- **winning_replacement_in_woland_swarm:** The forced `authorized: False` line. A party-identified judge `Receipt`, a non-bool refusal, and a refusal of caller `joint_witness=True` are PROPOSED_NEW_ARTIFACT.
- **test_or_theorem_ref:** `experiments/myasi/test_myasi.py:99-109` and `:134-154`. The non-bool falsifier is PROPOSED_NEW_ARTIFACT.

## LOSS-040

- **losing_id:** LOSS-040
- **category:** ArchitecturalConflict
- **survey:** B4-07
- **source_file_and_line:** `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md:79`; `experiments/myasi/myasi.py:144-164`; `experiments/0_u0_u1_genesis_results/code/five_controls.py:52-54`
- **claim_or_mechanism:** The solver says not to force gluing, temporal or horizon, destructive-policy, and verifier-replay obstructions into one pairwise template without a compatibility adapter (`O017`).
- **why_it_lost_witness:** No countermodel module named `O017` was opened. MYASI's collision check is one report map and one answer map. `five_controls.obstructs` is the same collision shape on a pair of integer pairs: equal report components and unequal need components. That is one template. It is not an adapter across the families named in the solver sentence.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT for a countermodel body that keeps those families on separate carriers.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-041

- **losing_id:** LOSS-041
- **category:** ScopeOverclaim
- **survey:** B4-08
- **source_file_and_line:** `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md:21`; `experiments/myasi/Myasi.lean:10-17`; `experiments/myasi/myasi.py:214` and `:313`
- **claim_or_mechanism:** The solver says host `Nat`, equality, or finite enumeration is not structure generated by the object, and a host index of a tower is not a derivation of the natural numbers (`O018`).
- **why_it_lost_witness:** No separate countermodel file under that name was opened. `Demand.previous` is host `Nat`. `StepRequest.stage_n` is a caller `int` defaulting to 0, and enlarge writes `stage_n + 1`. The folder does not derive `Nat` from glyphs. It also does not contain a host-assumption record under the name `O018`.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. A `Receipt` field that lists host `Nat` as a host assumption, distinct from the glyph inventory.
- **test_or_theorem_ref:** PROPOSED_NEW_ARTIFACT

## LOSS-042

- **losing_id:** LOSS-042
- **category:** ArchitecturalConflict
- **survey:** B4-09
- **source_file_and_line:** `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md:90`; `experiments/myasi/myasi.py:144-164` and `:272-275`; `experiments/myasi/test_myasi.py:75-80`; `experiments/myasi/Myasi.lean:29-37`; `experiments/myasi/PROPOSAL.md:52`
- **claim_or_mechanism:** The solver says fiber constancy (`Resolves`: a total decoder on the realized image) is not executable total decoding (`Eliminable`) (`O030`).
- **why_it_lost_witness:** No separate countermodel file under that name was opened. `fiber_descent` returns a dict on the image when answers agree on equal reports, and returns no decoder when they split. The opened test expects `{"r": "a"}` in the constant case and `None` in the split case. The machine has no flag named `Resolves` and no flag named `Eliminable`. `one_step` keeps `authorized` false. Lean records that equal reports and unequal answers leave no function of the report that reproduces the answers. That statement does not mention `Eliminable`.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Two `Receipt` fields, one for a decoder on the realized image and one for executable elimination, with a case where the first is present and the second is absent.
- **test_or_theorem_ref:** `experiments/myasi/test_myasi.py:75-80`. The two-field `Receipt` is PROPOSED_NEW_ARTIFACT.

## LOSS-043

- **losing_id:** LOSS-043
- **category:** ScopeOverclaim
- **survey:** B4-10
- **source_file_and_line:** `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md:33`; `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/OpenTerms.lean:180-186`, `:192-210`, and `:264-269`
- **claim_or_mechanism:** The solver says a silent prefix or an incomplete search does not certify absence unless the search is complete for the class under the declared terms (`O047`).
- **why_it_lost_witness:** No file that carries the label `O047` as its body was opened. `cannot_certify_exhaustion` states that a policy which returns true only on exhausted modes does not return true on the sealed source at any finite fuel. `opposite_futures` records agreement for `D` calls between the sealed source and a live source that still recovers. Those statements were not rebuilt in this pass. `inspect` can return true on the sealed source when a bound `D` is part of the policy. That is a different terms package. It does not turn an unbounded silent prefix into a certificate. The `#print axioms` lines later in the file were not executed.
- **winning_replacement_in_woland_swarm:** PROPOSED_NEW_ARTIFACT. Either attach the label `O047` to `cannot_certify_exhaustion` on a new record, or keep the label unmatched. Do not treat the theorem as the body of `O047` until that record exists.
- **test_or_theorem_ref:** `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/OpenTerms.lean:180`. The axiom print was not run.

## Claim hygiene

1. **What this supports:** Forty-three losing rows. Each cited line in `source_file_and_line` was opened with `read_file` or, for the two verified-registry substrings and the TSV absences, with `grep`. `AuthorityEffect` stays `None`. `authorized_by` stays `None`.
2. **What this does not support:** That a pytest or Lean command was rerun, that `BoundedAdmitter` or a wired stimulus allowlist already replaces the live paths, that the `84` and `223` scaffold counts were repeated, that the glyph packet was reread, or that a `woland_swarm` test exists for every row.
3. **Narrowest defensible claim:** On these Terms, each `LOSS-*` row is a losing mechanism relative to one exact, non-coercing host check, or relative to a sentence the opened file already marks open or absent.
4. **Next test needed:** A single exact-integer replay that refuses the witnesses in LOSS-001, LOSS-010, LOSS-011, LOSS-019, LOSS-024, LOSS-025, LOSS-026, LOSS-028, and LOSS-039, and records a `Receipt` with `AuthorityEffect: None`.
