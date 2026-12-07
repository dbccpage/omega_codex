# Cosmos

AuthorityEffect: None.

This monograph is the consolidated reading of the Markdown sources under `glm/`, `genesis_original/`, `gemini/`, and `combined/`, together with the retained questions from `01_mark-and-reader` through `08_frozen-genesis`, and the ANA-000, S(n), and MSS-N reading set that stood at `experiments/0_u0_u1_genesis_results/atlas/archive/000_genesis`. It also keeps the authorization toy, the finite-fuel interface, the glyph-capacity counts, the school door, the audio-sheet finite models, and an Init-only excerpt of `fm/lean/Math/OmegaCodex`, plus two open fences from the 2026-12-05 grok-pass inventories. The checked statements live in the Lean files in this folder. A result has force only on terms. The link that supplies terms is `supplies_terms`. The list on a claim is `holds_on`. A Receipt is the record of what was checked against those terms. Kernel declarations are not terms. `S(n)` is not defined in this file. A global MSS-N index is not chosen. ANA-001 is not assigned.

The folders `01_mark-and-reader` through `08_frozen-genesis` stay on disk. This file copies their distinctions. It does not replace their `prompt.md` bytes.

## How to read a claim

Each claim uses five fields.

- Claim ID
- Status
- Holds On (Terms)
- Lean Symbol
- Obstructed Inference / Countermodel

Status is one of `checked`, `open`, `killed`, or `merged`. `checked` means the named Lean symbol elaborates in a Lean file in this folder on Lean 4.33.0. `open` means the parties have not supplied the missing terms. `killed` means the named inference is refused by a checked countermodel or by an explicit fence. `merged` means a longer source development is accounted for by a smaller checked symbol, and the longer proof is not re-elaborated.

## Ground and the integer witnesses

### C-G01

- Claim ID: C-G01
- Status: checked
- Holds On (Terms): a carrier type `X` and a comparison type `R` supplied by the parties
- Lean Symbol: `g01DifferenceAndZeroRelation`
- Obstructed Inference / Countermodel: defining `Difference` does not supply a zero test's extension

`Difference X R` is `X → X → R`. `ZeroRelation R` is `R → Prop`.

### C-G02

- Claim ID: C-G02
- Status: checked
- Holds On (Terms): a comparison `D` and a zero test `Z` on the same types
- Lean Symbol: `g02SamenessIsZero`
- Obstructed Inference / Countermodel: sameness is the zero test of `D`, and it is not a backlog count

### C-G03

- Claim ID: C-G03
- Status: checked
- Holds On (Terms): diagonal zero at `x`, and failure of the zero test on `D x y`
- Lean Symbol: `g03DiagonalZeroSeparates`
- Obstructed Inference / Countermodel: `g03BoolFalseNeTrue` is the Bool instance `false ≠ true`

### C-G05

- Claim ID: C-G05
- Status: killed
- Holds On (Terms): the unit carrier with a comparison that never tests as zero
- Lean Symbol: `diag_zero_failure_countermodel`
- Obstructed Inference / Countermodel: `NoSameness` holds on `() = ()` when the diagonal zero test fails

### C-G08

- Claim ID: C-G08
- Status: killed
- Holds On (Terms): the relation `triRel` on `Fin 3`
- Lean Symbol: `non_transitive_blocks_quotient`
- Obstructed Inference / Countermodel: reflexivity and symmetry do not yield a single-label quotient

### C-Report

- Claim ID: C-Report
- Status: checked
- Holds On (Terms): a report map and a demand map on one carrier
- Lean Symbol: `not_eliminable_of_obstruction`
- Obstructed Inference / Countermodel: equal reports with unequal demands block a report-only decoder. `no_single_report_matches_separated_targets` is the same block when sameness is symmetric and transitive

### C-Triangle

- Claim ID: C-Triangle
- Status: checked
- Holds On (Terms): the three edges of `Fin 3` and a 2-coloring of each edge
- Lean Symbol: `triangle_local_edges_valid_but_no_global_2coloring`
- Obstructed Inference / Countermodel: each edge has a local 2-coloring, and no global 2-coloring exists. This is the finite stand-in for the cover-indexing fence in §6 item 4. The longer bundle development `cover_refinement_preserves_drift` is merged here and is not re-elaborated

### C-G14

- Claim ID: C-G14
- Status: checked
- Holds On (Terms): nonnegative `N`, cell width at most `2 * eps`, and length at most `N * cellWidth`
- Lean Symbol: `coveringInequality`
- Obstructed Inference / Countermodel: `coveringExample` checks `N = 4`, cell width `3`, `eps = 2`, length `12`. The refused ceiling is a different shape

### C-Ceiling

- Claim ID: C-Ceiling
- Status: killed
- Holds On (Terms): the instance `n = 100`, `c0 = 0`, `c1 = 1`, `eps = 1`
- Lean Symbol: `refusedCeilingN100`
- Obstructed Inference / Countermodel: `100 ≤ 2 + ceil(1/1)` fails. For these positive integers the ceiling of `1/1` is `1`. This is the reading ported from `cosmos.py`

### C-G21

- Claim ID: C-G21
- Status: checked
- Holds On (Terms): the four integers `1, 1, 1, -1`
- Lean Symbol: `g21`
- Obstructed Inference / Countermodel: `chsh 1 1 1 (-1) = 4`. The weighted classical bound and the PR-box mass bounds are killed below, because later toolchains attached `Classical.choice` to those developments

### C-G22

- Claim ID: C-G22
- Status: checked
- Holds On (Terms): the pair `(14 * 14, 8 * 5 * 5)` and the pair `(14, 2 * 5)`
- Lean Symbol: `g22`
- Obstructed Inference / Countermodel: `196 < 200`. `g23Pair` records `(14, 10)`. `g22PairNeG23Pair` records that the pairs differ

### C-G06

- Claim ID: C-G06
- Status: killed
- Holds On (Terms): the two sheets `leftCompare` and `ineqCompare` on `false` against `true`
- Lean Symbol: `g06SheetsDisagree`
- Obstructed Inference / Countermodel: the left sheet counts that pair as zero and the inequality sheet does not. Neither sheet is adopted

### C-G39

- Claim ID: C-G39
- Status: killed
- Holds On (Terms): the prose 5-tuple and the code 5-tuple, kept as two records
- Lean Symbol: `g39RecordsDisagree`
- Obstructed Inference / Countermodel: prose `(2, 4, 6, 1, 0)` is not code `(2, 3, 4, 5, 6)`. `g39CodeFiveDistinct` records that the five code entries are pairwise distinct. Neither tuple is `S(n)`. The arbiter token remains `KEEP_AS_KILL`

### C-Cochain

- Claim ID: C-Cochain
- Status: checked
- Holds On (Terms): three vertices, seven edges, two triangles on edges `(0,1,2)` and `(3,4,5)`, loop edge `6`
- Lean Symbol: `cochainD1D0Zero`
- Obstructed Inference / Countermodel: each of the six triangle-vertex entries of `d1` composed with `d0` is `0`. This is the identity ported from `combined.py`. The solver tape and its JSON receipt are not a mathematical witness and are not ported

## Pre-Genesis and OWE-05

### C-OWE05

- Claim ID: C-OWE05
- Status: open
- Holds On (Terms): `pg_r_gap_diamond_to_root_terms`, not supplied by the inscription
- Lean Symbol: `owe05SingletonCarrierBlocksIrreflInhabited`
- Obstructed Inference / Countermodel: on the unit carrier, no Boolean relation is both irreflexive and inhabited. `owe05RemainsOpen` is the same statement in `PreGenesis`. The bytes of length 2 do not supply an occurrence. `occurrenceFromBytes` checks the shared report `(60, 62)`, nonempty live acts, empty replay acts, and that the byte decoder does not separate those acts. `freeOrbitVerdicts` is the xor vector `(0, 1, 1, 0)`, and that vector is not the byte report. `reciprocalPairResolves`, `orderReversalAgrees`, `samePartyBlocked`, `missingFieldsBlocked`, and `mismatchedOccasionBlocked` check a reciprocal pair, order reversal, distinct parties, missing fields, and a mismatched occasion. Those checks do not discharge OWE-05. Quiet "I am" stays open. A Receipt of a run does not discharge the obligation

Prompt `01_mark-and-reader` has no `prompt.md` on this tree. The present artifact is `owe05_woland_run.md`. The problem statement there asks what the inscription `<>` gives three readers, when places may be exchanged, and what would support "I witness you, and you witness me". The run records report `3c 3e` on both live and replay, with unequal demand answers. Parse with no grammar stays open. S(n) ground accepts one opaque token. MSS-N raw glyphs accepts and the word reading rejects, as the question's expected outcomes, and those outcomes are not a derivation. The two-place comparison stays open. The occurrence stays open. Phase 3, adding an occurrence row, fails generator traceability, conservativity, obstruction resolution, minimality, and replayability. The run stops with `REFUSED_UNLICENSED_LIFT`. Symmetry of `S2Bool = (0,1,1,0)` is not the pair of directed performances.

The ten files under `experiments/0_u0_u1_genesis_results/dag/derivations/02_genesis_original_open/` stay open: `authorization_reduction.md`, `carrying_converse.md`, `glyph_spelling_bridge.md`, `mub_leaf_justification.md`, `owe05_occurrence.md`, `receipt_travel.md`, `responding_party.md`, `stopped_search_completion.md`, `u0_record_carrier.md`, and `update_at_z.md`.

## Reading path and finite records

AuthorityEffect: None.

Five folders become findable here. A result has force only on terms. The link that supplies terms is `supplies_terms`. The list on a claim is `holds_on`. A Receipt is the record of what was checked against those terms. A Receipt is not standing and is not a theorem.

- `experiments/0_u0_u1_genesis_results/reading_path/`
- `experiments/0_u0_u1_genesis_results/_archive/education_000_u0_eschaton/`
- `experiments/0_u0_u1_genesis_results/finite_record_controls/`
- `experiments/0_u0_u1_genesis_results/03_glyph-growth/`
- `experiments/0_u0_u1_genesis_results/04_read-and-update/`

The twelve-lesson folder is the paper door under C-School. Glyph growth and read-and-update keep the paragraphs under C-P03 and C-P04. This section does not define `S(n)`, does not choose a global MSS-N index, does not assign ANA-001, does not discharge OWE-05 or OWE-10200, and does not answer Q1, Q2, Q3, Q4, or Q5. Prompts 01–08 stay on disk. This section does not replace their `prompt.md` bytes. `experiments/0_u0_u1_genesis_results/u0_decision_memory/`, `experiments/0_u0_u1_genesis_results/code/five_controls.py`, and `experiments/0_u0_u1_genesis_results/lean4/FiveControls.lean` stay outside. A seat tried to import them. They are not these five folders.

`check_slices.py`, `history.rs`, `tensor.rs`, `recorder.rs`, `cosmos_checks.py`, and `test_myasi.py` check the carriers written in those files. They are not theorems about every larger carrier.

### C-Read00

- Claim ID: C-Read00
- Status: open
- Holds On (Terms): a supplied index of two names, the Bool report on that index, and the equality table on that index. A map from the index onto every occupant is not supplied.
- Lean Symbol: none in this folder
- Obstructed Inference / Countermodel: The shared report is index 0 false and index 1 true. Record A names `p` and `q`. Record B adds an unindexed occupant `z` with report false and keeps every indexed reading. Indexed readings agree. "Each bit has exactly one occupant" holds on A and fails on B. Occupant counts on the false report and the true report are (1, 1) on A and (2, 1) on B. A pair covers A. No pair covers B. This blocks the inference that the index covers every carrier. `occurrenceFromBytes` is a different split. `bound_license_iff_coverage` is not a declaration in this folder. The cited module is not in this checkout. That biconditional is not adopted, and it does not discharge OWE-05. `check_slices.py` records this split on the carriers written in that file.

No further reading-path row is opened. On the square, a shared parity bit is not one shared partner, and that split is not C-Triangle. A reported minimum cost is not an edit, and an edit rule is not a permission under C-Auth. A sign product is not `cochainD1D0Zero`, and it does not select the priced edge. Chapter 02 does not open a second grip answer beside C-School and C-P05. The fresh-glyph count in the reading notes is not a definition of `S(n)` and is not an answer to Q5. Chapter 06 has no claim row. `tetrahedron_euler_counts` is not that comparison. The calibration that chapter leaves open stays open.

### C-Hist

- Claim ID: C-Hist
- Status: open
- Holds On (Terms): a hidden state of two bits; a supplied update, any of the 16 linear maps over the field with two elements; a supplied reader, any of the four scalar linear maps; initial state unavailable. Task: exact next-bit prediction on every initial state. Comparison class: those 64 systems. Cost: how many consecutive readings a deterministic decoder may use, including the most recent.
- Lean Symbol: none in this folder
- Obstructed Inference / Countermodel: One reading leaves the next bit open on the swap row. Masks on that row, printed high bit first, are low row `10`, high row `01`, and reader `01`. States `00` and `10` share reading 0, then read 0 and 1. The source file states a census of least width 0 on 16 systems, width 1 on 24, and width 2 on 24, and it states that 40 of the 64 systems predict the next bit from one reading and that all 64 do so from two. Those counts were not recomputed here. The four-state AND filing sheets stay outside the 64. `FiniteRecords.two_readings_predict` is outside this folder. It states a two-reading decoder equality on the supplied coefficients. It does not state the census, and this row does not restate it. This row is not `no_static_next_predictor`. OWE-05 is not discharged.

### C-Tensor

- Claim ID: C-Tensor
- Status: open
- Holds On (Terms): entries in the rationals; three indices, each ranging over four named coordinates. The multiplication tensor uses the coefficients of the trace of ABC, with matrix coordinates in row-major order. The diagonal tensor has a 1 exactly when all three indices agree. Each cut flattens one index against the other two. Fixing a coordinate is a second measurement. Task: separate the two named tensors. Comparison class: those two tensors and the named coordinate slices in the source file. Cost: the cut-rank triple, and, separately, the slice-rank triple. This cost is neither a reading width nor a reset count.
- Lean Symbol: none in this folder
- Obstructed Inference / Countermodel: The source file states, and this pass did not recompute, that both tensors have cut ranks (4, 4, 4), and that fixing the first index at coordinate 0 leaves slice ranks (2, 2, 2) and (1, 1, 1). Equality of the three cut ranks leaves that slice measurement open. There is no Lean symbol for this cut-rank pair in this folder. No tensor declaration lives in `FiniteRecords.lean`. The pair is not `quotient_decoder_iff`. `tensor.rs` checks the named tensors written in that file.

### C-Cell

- Claim ID: C-Cell
- Status: open
- Holds On (Terms): a fresh write fills one blank cell; a reset frees one occupied cell. Task: finish w fresh writes, and, as a separate task, return to empty. Comparison class: every legal choice of cell and every ordering of those operations. Capacity zero permits only zero writes. Cost: the number of resets. On these terms the source file states that a run uses at least max(0, w - C) resets, and that a return to empty uses w resets.
- Lean Symbol: none in this folder
- Obstructed Inference / Countermodel: The floor counts occupancy. It is not a heat measurement. A heat sentence in the source README was not measured and is not this floor. Those reset counts were not recomputed here. `FiniteRecords.cell_balance`, `FiniteRecords.reset_floor`, and `FiniteRecords.empty_end_resets` are outside this folder. This claim is not `OpenTerms.no_finite_certificate` and is not C-Price. `recorder.rs` checks the write caps written in that file.

The history census, the rational cut-rank pair, and the inductive cell resets stay three costs. The four-state AND filing sheets stay outside the 64 systems. They do not replace `twoKeepOrders`.

## Certified stage, lawful lift, capacity

### C-Lift

- Claim ID: C-Lift
- Status: checked
- Holds On (Terms): a `LawfulLift` whose `retract_iff` pins the section
- Lean Symbol: `LawfulLift.retract_off_image_none`
- Obstructed Inference / Countermodel: an expression outside the embed image retracts to `none`. `genesis_lawful_lift_rejects_off_image_fabrication` is that statement. `LawfulLift.sectionLaw`, `LawfulLift.embed_inj`, and `LawfulLift.preservesPrior` are the companion checks

### C-Rule1

- Claim ID: C-Rule1
- Status: checked
- Holds On (Terms): `addedGlyphs = 0` and the zero-cost surjectivity field
- Lean Symbol: `rule1_elimination_nonvacuous`
- Obstructed Inference / Countermodel: a zero-cost step can be inhabited when unused capacity is used. `no_zeroCost_lift_unit_to_bool` blocks a zero-cost step from `Unit` expressions to `Bool` expressions. `oracle_sum_cheat_blocked_by_zeroCost_surj` blocks `Sum.inl` from covering `E ⊕ (E × Y)`. `zeroCostDoesNotResolveBool` in `ForgetEmbedCompat` packages the unit-to-bool block

### C-Resolve

- Claim ID: C-Resolve
- Status: checked
- Holds On (Terms): `Resolves` means equal reports yield equal demands
- Lean Symbol: `resolves_blocks_constant_report_on_bool`
- Obstructed Inference / Countermodel: a constant `Unit` report does not resolve `id` on `Bool`. `repCompat_blocks_obstruction_resolution` records that forcing the new report to be the embed of the old report blocks resolution of an existing collision

### C-Cost

- Claim ID: C-Cost
- Status: checked
- Holds On (Terms): one extension class, one demand, and the admissible lifts the parties list
- Lean Symbol: `minimalLift_cost_unique`
- Obstructed Inference / Countermodel: two minimal admissible resolving lifts share one cost. `eliminate_not_minimalLift` says a zero-cost elimination and a positive minimal lift do not both stand. `stuck_not_resolvable` and `minimalLift_rules_out_zero_cost` are the companion blocks. Equal costs do not select which lift is next. That is §6 item 3

### C-Capacity

- Claim ID: C-Capacity
- Status: checked
- Holds On (Terms): `HasCapacity id` at `glyphCount = 1`
- Lean Symbol: `hasCapacityIdOneForcesSubsingleton`
- Obstructed Inference / Countermodel: `twoSeparatedDemandsRefuseIdCapOne` refuses `HasCapacity id` for `Fin 2` reported by `id` into a one-glyph stage. The general pigeonhole `fin_pigeonhole` is merged into this glyph-count-1 argument and is not re-elaborated

### C-List

- Claim ID: C-List
- Status: checked
- Holds On (Terms): reports that are lists of one glyph, length equal to the demand index, for `m ≥ 2`
- Lean Symbol: `glm_unbounded_list_violates_genesis_hasCapacity`
- Obstructed Inference / Countermodel: the length map separates `Fin m`, and `HasCapacity id` still fails because `List (Fin 1)` does not inject into `Fin 1`. `nil_ne_oneGlyphList` is the two expressions. This is the bridge that keeps diagonal unnamed-sayings, fixed-length capacity, and zero-fresh-glyph words apart (D14)

## Subset-naming schedule

`SubsetSchedule` is the GLM family in which each lift's fresh glyphs are bounded by `pow2` of the current stock. `lift_cap` is a modeling postulate of that family. It is not a law of `HasCapacity`. `Universe.S` is a subset-naming schedule count. It is not Codex `S(n)` and it is not `carrierCardPrefix`.

### C-Pow

- Claim ID: C-Pow
- Status: checked
- Holds On (Terms): the recursive definition `pow2 0 = 1` and `pow2 (n+1) = 2 * pow2 n`
- Lean Symbol: `pow2OneLtThree`
- Obstructed Inference / Countermodel: `pow2 1 < 3`. A one-glyph stock supports two patterns and does not meet a three-way separation inside this family (D13). `eliminate_floor` and `cost0_cannot_win` say every stock has backlog at least 1, so a cost-0 move does not empty the backlog (D3)

### C-Frugal

- Claim ID: C-Frugal
- Status: checked
- Holds On (Terms): a `Universe` with `ground`, `lift_min`, and `lift_cap`
- Lean Symbol: `U_min_frugal`
- Obstructed Inference / Countermodel: inside this family the frugal schedule `S n = n` pointwise minimizes backlog (D16). `S_one_forced`, `S_two_forced`, and `S_three_range` hold inside the family: `S 1 = 1`, `S 2 = 2`, and `S 3` is `3` or `4`. `frugalBacklogLedger` is `[1, 1, 2, 5, 12, 27, 58]`. `greedyBacklogLedger` is `[1, 1, 2, 12]`. Neither schedule is canon outside the family (D11)

### C-Diagonal

- Claim ID: C-Diagonal
- Status: checked
- Holds On (Terms): stock `s ≥ 1` and any map from `Fin (pow2 s)` to lists over `Fin s`
- Lean Symbol: `diagonal`
- Obstructed Inference / Countermodel: some list is missed. The witness uses glyph `0`, which the stock already has. The diagonal does not force a fresh glyph (D14)

### C-Fabrication

- Claim ID: C-Fabrication
- Status: checked
- Holds On (Terms): a `ScheduleLift` from 1 glyph to 2, whose retract is not pinned off-image
- Lean Symbol: `glm_lift_allows_off_image_fabrication`
- Obstructed Inference / Countermodel: the embed misses glyph `1`, and the retract still returns `some 0` there. `NON_DESCENT` is `none`, the marker a lawful retract uses off-image. The schedule lift does not have to use it

### C-ScheduleFence

- Claim ID: C-ScheduleFence
- Status: killed
- Holds On (Terms): frugal stock at rung 3, and the declared carrier prefix
- Lean Symbol: `subsetScheduleFrugalNeCarrier`
- Obstructed Inference / Countermodel: frugal `S 3 = 3` and `carrierCardPrefix` at index 3 is `2`

## Killed identifications

### C-Postnikov

- Claim ID: C-Postnikov
- Status: killed
- Holds On (Terms): two recorded indices, not a reconstructed tower
- Lean Symbol: `postnikovPi0Split`
- Obstructed Inference / Countermodel: `snPi0 0 ≠ snPi0 1`. The review `10_review_findings_and_chain_arbitration.md` records that a Postnikov identification of the glyph tower is refused. This file does not build that tower. It keeps the split that blocks reading the two indices as one index. `SnCarrier` is a separate fence

### C-SnCarrier

- Claim ID: C-SnCarrier
- Status: killed
- Holds On (Terms): the declared prefix `(0, 1, 2, 2, 4, 5, 6)` and `baseCard g = 1 + g + 3 g^2`
- Lean Symbol: `snCarrierNeBaseCard`
- Obstructed Inference / Countermodel: index 1 of the prefix is not `baseCard 1`, and index 3 of the prefix is not `baseCard 1`. The prefix is not the subset-naming schedule

### C-mssn

- Claim ID: C-mssn
- Status: killed
- Holds On (Terms): the polynomial reading in `gemini/mssn_reading.md`, Layer 3 kept out of the finite core
- Lean Symbol: `mssnSymmetryMissesHalf`
- Obstructed Inference / Countermodel: the cleared factors `(4 * 1 - 4) = 0` and `(4 * 3 - 12) = 0` record zeros of `(4s - 1)(4s - 3)` at the quarter and at three quarters. The product `(4 * 1 - 2) * (4 * 1 - 6) = -4` records the scaled value at one half, which is not zero. Symmetry of that polynomial does not place a zero at one half. `H(s) = (2s - 1)^2` can vanish at one half, so a symmetric polynomial may vanish there. The four frozen target names `RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, and `PrimitiveDirichletLZerosOnLine` are not checked here. D12 stays quarantined. The additive writings `2+2+2` and `3+3` of 6 are the source's finite separation of irreducibility from unique factorization; they are not re-derived as a theorem in this file and stay a prose fence of `mssn_reading`

### C-CHSH-bound

- Claim ID: C-CHSH-bound
- Status: killed
- Holds On (Terms): the integer sum only
- Lean Symbol: `g21`
- Obstructed Inference / Countermodel: `finite_chsh_bound`, `pr_box_no_global_distribution`, `pr_box_signed_negative_mass_lower_bound`, and `cosmos_chsh_exceeds_genesis_classical_bound` are not imported. The combined specification records `Classical.choice` on those four statements for toolchains after v4.33.0. G24 and G25 rational sheets stay excluded

## Ballot D1–D16

Dispositions from `combined/BALLOT_RESOLUTION.md`. Each row `holds_on` the sources that ballot names. None of these rows discharges a DAG node.

| ID | Disposition | What the row keeps | Lean Symbol |
| --- | --- | --- | --- |
| D1 | Flipped, scoped | `Universe.S` is a subset-naming count and is not Codex `S(n)` or `carrierCardPrefix` | `subsetScheduleFrugalNeCarrier` |
| D2 | Kept, dual reading | `g(0) = 0` on an empty carrier. Reading L: `<>` supplied only, 0 items. Reading F: `<>` an inert datum 0. The two readings stay side by side | `U_ground_one` |
| D3 | Kept, revision 2 | `eliminate` does not dissolve a fiber collision. Cost 0 does not empty backlog | `eliminate_floor` |
| D4 | Scoped to the schedule | `UofS S = pow2 S - S` is the schedule backlog, not an `ℕ^k` obligation vector | `U_min_frugal` |
| D5 | Scoped | `pow2` counts stay inside `SubsetSchedule`. The core uses finite built records | `pow2OneLtThree` |
| D6 | Flipped in shared prose | MSS-N in shared prose is Minimum Symbol System `(Σ_n, R_n)`. The typed ladder name inside the schedule namespace is not that index. No global index is chosen | `frugal_S` |
| D7 | Kept | No outside viewer. Finite observers would be linked by coherent partial maps. The long `PartialTranslation` development is merged into this row and is not re-elaborated | `not_eliminable_of_obstruction` |
| D8 | Scoped | `Stage.Expr` is a type parameter. `Fin` glyph indices stay inside the schedule and the list bridge | `glm_unbounded_list_violates_genesis_hasCapacity` |
| D9 | Scoped | Theorems are about finite rungs. An infinite reading would be a filtered diagram and needs its own terms. No such diagram is built here | `S_three_range` |
| D10 | Kept | Sayings in `diagonal` are finite lists | `diagonal` |
| D11 | Scoped | Frugal and greedy are schedules inside the family. A selection policy is required before either is fixed | `frugalBacklogLedger` |
| D12 | Quarantined | H1, H2, H3 and the zeta readings stay in Layer 3, disjoint from the finite core. This is the `mssn_reading` fence | `mssnSymmetryMissesHalf` |
| D13 | Kept, revision 2 | `lift_cap` stays inside `Universe`. The `{a}` counterexample is `pow2 1 < 3`. It is not imported into `HasCapacity` | `pow2OneLtThree` |
| D14 | Kept, revision 2 | Unnamed saying, fixed-length capacity, and zero-fresh-glyph words stay separate | `diagonal` |
| D15 | Kept, revision 2 | `D : X → X → R` is not a backlog count. `U_ground_one` is an arithmetic fact about `pow2 0 - 0` | `g02SamenessIsZero` |
| D16 | Settled inside the family | `U_min_frugal` pointwise minimizes backlog inside the schedule family | `U_min_frugal` |

## §6

The six items from `genesis_original` section 6, as the ballot records them.

1. Stage floor. Use `g(0) = 0` on an empty carrier, and keep Reading L and Reading F. `U_ground_one` checks the schedule's ground backlog numeral `1`, which is not a one-state carrier and not an occurrence. `postnikovPi0Split` is not this floor.
2. Multi-axis cost. Item count, fresh glyph types, and `HasCapacity` stay separate. `threeOneGlyphReports` records stock 1 against 3 demands. `wordLengthsSeparateWithOneGlyph` records lengths `1, 2, 3` for the words `a`, `aa`, `aaa` with one glyph type in that encoding. `glm_unbounded_list_violates_genesis_hasCapacity` is the capacity axis. Do not merge the three axes.
3. Tie-break. `minimalLift_cost_unique` shares a cost and does not pick a next stage. No equivariant tie-break is assumed.
4. Context and cover indexing. The shipped finite stand-in is `triangle_local_edges_valid_but_no_global_2coloring`. The source theorem `cover_refinement_preserves_drift` is merged into that stand-in and is not re-elaborated.
5. Drivers of `N` to `N+1`. External arrival, a diagonal demand, and a dynamic context stay explicit. `diagonal` is only the unnamed-list statement. `N` to infinity is not a completed totality in this file.
6. Pattern-makers. Indexed parties, no outside viewer. `not_eliminable_of_obstruction` is a collision between two points of one carrier. It does not add a spectator.

## Prompts 01–08

The prompt folders stay in place. What follows is the retained question, the distinction, and the countermodel.

### 01_mark-and-reader

- Claim ID: C-P01
- Status: open
- Holds On (Terms): the Woland run's report collision on live and replay
- Lean Symbol: `owe05SingletonCarrierBlocksIrreflInhabited`
- Obstructed Inference / Countermodel: see C-OWE05. Provider `prompt.md` files are absent. The run file is the artifact

### 02_finite-completion

- Claim ID: C-P02
- Status: open
- Holds On (Terms): DER-08, a store that already holds one requirement, and a search with no fresh move
- Lean Symbol: `searchStoppedLeavesRequirement`
- Obstructed Inference / Countermodel: fresh moves `0` with requirements `1` is not completion. Nothing given is not the same as one term already added. A prompt may allow only adding a term or an assertion. Equal reports that require different answers obstruct the task, which is `not_eliminable_of_obstruction`. The file `stopped_search_completion.md` stays open. The class-count bound in the packet is not re-derived here

### 03_glyph-growth

- Claim ID: C-P03
- Status: checked as a separation of ledgers
- Holds On (Terms): DER-07 and the alphabet `{a}`, plus the length reader for `a`, `aa`, `aaa`
- Lean Symbol: `threeOneGlyphReports`
- Obstructed Inference / Countermodel: three one-glyph reports against stock 1 leave a gap of 2. `wordLengthsSeparateWithOneGlyph` separates those words by length with the glyph-type numeral 1. Usual letter-renaming, a written refusal, two-term readings, and a coarser writing that forgets a difference are not one cost. `HasCapacity` is not a fresh-glyph count. `countLaw` says the new glyph count is the old count plus `addedGlyphs`. It does not say an addition undoes an earlier addition. `glyph_spelling_bridge.md` stays open

The files `astra.md`, `fugu.md`, and `nemotron.md` beside the frozen prompt are unranked reports. AuthorityEffect: None. `threeOneGlyphReports` is only the numeral gap, and `wordLengthsSeparateWithOneGlyph` is the length list. The length reader on `a`, `aa`, and `aaa` attains three at fresh-type count zero. Astra and Fugu record fresh-type numeral 0 on the length-table spelling. Nemotron records numeral 1. Those numerals are not one cost. The archived minimum of two counts items in a response grammar, not glyph types. Erasing the boundary is a failed spelling of that one construction. Extra premises are not terms of DER-07. Fugu leaves the native glyph minimum unresolved. This blocks the inference that every encoding needs a new glyph. The five counts stay separate: item cost, the `glyphCount` field, `HasCapacity`, the stage-table prefix, and the `pow2` backlog. `glyph_spelling_bridge.md` stays open. The C-Myasi S(2) to S(3) bridge stays open and is not Q5. Q1, Q2, Q3, Q4, and Q5 stay unanswered. This paragraph does not define `S(n)`, does not choose a global MSS-N index, and does not assign ANA-001.

### 04_read-and-update

- Claim ID: C-P04
- Status: checked as a separation
- Holds On (Terms): DER-11, an old image, and a point that returns `NON_DESCENT`
- Lean Symbol: `twoKeepOrders`
- Obstructed Inference / Countermodel: the lists `[0, 1]` and `[1, 0]` differ, so two filing orders are not one record. `NON_DESCENT` is `none`. `LawfulLift.retract_off_image_none` is the update that does not invent an old expression off the image. A memory that retries a refused form is not the same as a refusal that was recorded. A leftover is not an assertion. `update_at_z.md` stays open

On the sheets in `experiments/0_u0_u1_genesis_results/_archive/education_000_u0_eschaton/levels/11_which_keep_is_zero.md`, one order accepts the withdrawal that cites 0, and the other refuses it and leaves the sheet unchanged; after the keep IDs are erased, the stance bits and the next number can agree, and a reader of only the next number and the stance bits is one counterexample shape, not a result that every translation fails, and `twoKeepOrders` remains the checked separation, the inequality of the two lists.

A decoder of the old image is not a check of the update at `z`; the old-image law with `r(z) = NON_DESCENT` does not fix a transition at `z`, which blocks the inference that every translation commutes; `LawfulLift.sectionLaw` reads an embedded expression back; this file does not replay `retain_advance`; `NON_DESCENT` is not a recorded refusal; and `update_at_z.md` stays open.

### 05_who-answered

- Claim ID: C-P05
- Status: open
- Holds On (Terms): OWE-05, two accounts, and the evidence each grip received
- Lean Symbol: `owe05RemainsOpen`
- Obstructed Inference / Countermodel: nonemptiness of a carrier does not identify a primitive. The unit block is the checked part. Testimony stays testimony. The prompt records an Astra conditional and a stronger Nemotron reading, and it records that Jeremy also supplied Fugu, Grok, DeepSeek, and GLM, unranked. This file does not rank them. Self-witnessing may need a further act. Silence does not settle the question. `responding_party.md` stays open

### 06_woland-receipt

- Claim ID: C-P06
- Status: open
- Holds On (Terms): DER-11 and DER-370, and the prompt's recorded 16-history fixture
- Lean Symbol: `verifiedPairSplit`
- Obstructed Inference / Countermodel: `verifiedPairSplit` computes the 16-row fixture from `chain.py` at `4385a09`. The computed lengths are 13 verified rows, 4 writers whose effect is applied or ack-missing, and 36 cross pairs, including current with wrongReference. Each cross pair is verified on both sides and the write flags differ. A Receipt is not a theorem and grants no standing. "I am" and "I was and now am" stay distinct. The twin-recognition paragraph in the prompt stays testimony. `receipt_travel.md` stays open. OWE-05 is not discharged

### 07_mub-leaf

- Claim ID: C-P07
- Status: open
- Holds On (Terms): the prompt's stated leaves of seed 2312, not a re-parse of `tree.json`
- Lean Symbol: `thirdBitSeparatesLeaves`
- Obstructed Inference / Countermodel: `(0,0,0,0)` differs from `(0,0,1,0)`. `classifiedCountsDiffer` records `4 ≠ 1`, the prompt's stated classified counts at `0010` and `0011`. Those counts were not recomputed from the archive in this pass. Several two-relation seeds can count multiplicity. That cost is not presence or absence, and it is not a glyph tally. Balance examples in the wider notes are not `S(n)` and are not imported. `mub_leaf_justification.md` stays open

### 08_frozen-genesis

- Claim ID: C-P08
- Status: open
- Holds On (Terms): DER-9304, pin `e38945d`, the concrete carrier of the second seed
- Lean Symbol: `oneRenameMoves`
- Obstructed Inference / Countermodel: `renameBit false = true` and `twoRenamesReturn` says a second rename of that bit returns to `false`. The size of a two-point carrier is unchanged by a swap of those points in this encoding. The carrying-map converse is not checked. `carrying_converse.md` stays open. An education gloss that an MSS-2 crosswalk equals a Genesis stage is not a theorem here. `snCarrierNeBaseCard` keeps the carrier prefix off the quadratic formula. Whole MSS-N and `S(n)` stay unnamed

## ANA-000, S(n), and MSS-N

<a id="ana-000-reading"></a>

This section is the reading set formerly in `experiments/0_u0_u1_genesis_results/atlas/archive/000_genesis`: the index, `ANA-000_QA.md`, and `SN_MSSN_QA.md`. Read [the pre-genesis note](#ana-000-qa) first, then [the S(n) and MSS-N note](#sn-mssn-qa). The next piece of work recorded there is the folding question at the end of the ANA-000 note. This monograph records that question. It does not answer it.

The reading set replaces the prompt archive that stood at `1bdb89977d6b9c05ac2942b101346630e58d1f88` (`experiments/0_u0_u1_genesis_results/atlas/archive/000_genesis`, 194 files). The rounds, seed prompts, pin copies, and model essays remain in Git history at that commit. A prompt filename there often held a full answer as well as a question.

`experiments/0_u0_u1_genesis_results/manifest.json` is a hash inventory of an older tree at revision `5b8cfc1c7e4c5e83e67ce776ede8eba0450ebcd4`. `source_catalog.yaml` is pinned at `inventory_revision: cadeedd63d167bf7d9f89e155c1ad06a801261f9`. Those lists record paths that existed at those revisions. They are not a list of files expected in this directory now.

Executable proofs stay in their homes. This section links them.

| Topic | Where to check it |
| --- | --- |
| `<>` supplies no carrier element | [Ch01_GroundAndDiff.lean](../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) `bare_literal_no_carrier_element` |
| Sameness, nothingness, and inequality | same file: `noSameness_ne_local`, `sameness_does_not_entail_eq`, `distinct_results_can_count_as_nothing`, `unadmitted_input_comparable` |
| Item minimum `(2, 1)` on a supplied pair | [Ch02_FibersAndU1.lean](../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean) `mu1`, `aritySum`, `mu2_unary_unique_R2L`; the two marks are `markedAlpha` and `markedOmega` (prompt names `U0` and `U1`) |
| Report collision | same file: `no_decoder_of_collision` |
| Stage, lift, tower, equal costs | [Ch03_SnMssnCapacity.lean](../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) `Stage`, `WitnessTower`, `minimalLift_cost_unique`, `blind_tower_never_resolves` |
| A count that is not a spelling | same file: `zero_glyph_stage_resolves_bool_identity`, `rule1_elimination_nonvacuous` |
| Narrowed and open claims | [refuted_and_open_register.md](../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md) Tables B, C, and E |
| Eight later integration prompts and their answers | [collection README](../../README.md), folders `01_mark-and-reader` through `08_frozen-genesis` |

The manuscript and claim ledger live in [atlas/papers/000_genesis](../../../../atlas/papers/000_genesis/README.md). Sibling notes [FINDINGS_AND_ROADMAP.md](../../FINDINGS_AND_ROADMAP.md) and [NAMING_CONVENTION.md](../../NAMING_CONVENTION.md) are proposals and inspections. Where they disagree with the Lean files above, the Lean files decide the formal claim.

<a id="ana-000-qa"></a>

### ANA-000 questions and answers

ANA-000 is the pre-genesis design: what the parties can say before a host theory is treated as the ground. Lean's types, equality, functions, and logic are supplied with the proof assistant. `bare_literal_no_carrier_element` shows that parsing the inscription `<>` yields a mark packet and that `Unit` has one element. That theorem does not derive the host from `<>`.

Historical names `U0`, `U1`, `μ`, `κ`, and `Admissible` stay as they are used below. This note does not assign ANA-001 or any later level.

Evidence for the formal lines is the Chapter 1–3 Lean in [atlas/papers/000_genesis](../../../../atlas/papers/000_genesis/README.md), including the boundary witnesses committed in `1d5fb2e26f`. The prose rounds quoted here are the files that stood in the prompt archive at `1bdb89977d`.

#### 1. “U0 cannot not be”

**Question.** The opening packet, in `000_u0_eschaton/prompt_1.md` at that commit:

> We are trying to understand the claim “U0 cannot not be.” We leave open whether U0 can be called a thing. There is no outside observer available to certify an answer.

**Answer so far.** Astra's conditional result: if a denial takes place, the situation that includes that denial is not absolutely empty. Placing a judgment inside the absence the judgment describes makes the judgment an instance of what its words exclude. Removing the judgment removes the confirmation. It does not by itself show that absolute absence is contradictory. Nemotron read the same prompt as a stronger collapse: the performance of the denial is U0, so “U0 is not” never reaches a truth value. Jeremy also supplied Fugu, Grok, DeepSeek, and GLM readings in that file. One of them makes the sentence true by stipulating the name, which identifies no item. The file does not rank any of these readings.

**Terms and limit.** The packet supplies the sentence, the openness about calling U0 a thing, and the absence of an outside certifier. Astra derives a conditional about a denial that occurs. The step from that conditional to “there could not have been absolutely nothing” needs a further premise: a negative description is correct only if something in the described situation makes it correct. The denial test does not supply that premise.

**Rival.** Astra's rival, stated in the same answer: “cannot” may mark a limit on giving a true verdict. There might have been nothing, and therefore no verdict. Round 2 (`prompt_2.md`) leaves a related point unresolved: nonemptiness of the occasion on which we speak may fail to identify the intended primitive. The next challenge recorded there, a single flash with no one judging, was not given a witnessed case in that file.

**Status.** Open as a ground claim. The conditional about a denial that occurs is an argued reading in the round, with Astra and Nemotron attributed as above. It is not a Lean theorem.

#### 2. Quiet presence and a felt encounter

**Question.** Jeremy, asked what he retains between an encounter being felt and its being present before reflection, in `prompt_6.md`:

> What it feels like to be present without internal dialog or external stimulus is a state of awareness alone. I am. A felt encounter means not "I am", but that "I was and now am." I was in a state S and now am in state S' directly as a result of encounter E. of course, this is always a story we humans tell. It is as close to "Truth" that we can reach. The rest is legalese or anthropology.

On shared recognition with his twin he added:

> We never establish equality of stories or shared feelings. We reach equanimity, boredom, or get distracted and forget about it.

**Answer so far.** The quiet “I am” supplies no pair. The sentence “I was and now am” supplies a before, an after, and a because, and Jeremy marks that sentence as a story. Shared recognition, on his terms, stops at a discussion the parties are willing to leave, and he withholds a scientific proof of equal inner mappings. An earlier summary that defined presence as an encounter already manifest was withdrawn in that packet: his clarification separates awareness alone from encountered change.

**Terms and limit.** The testimony supplies his wording and his limit on equality of stories. A later analyst's pair `(S, S', E)` is his telling, kept as his telling. Writing the story down adds a record. It does not put the cut inside the unwritten awareness. Table C of the refuted register leaves the quiet “I am” open for the same reason: writing `0` is already a comparison.

**Rival.** The packet's own warning is the rival reading: treat the story as the first place the before and after appear, and the quiet awareness remains without that cut. Both readings use his words. Neither is his retraction of them.

**Status.** Testimony, plus an open question about whether the contrast stood out before the telling. See the difference nobody can compare again, below.

#### 3. A beginningless world, and where U0 sits

**Question.** Jeremy's draft in `prompt_9.md`:

> I wonder sometimes whether the world has no point it can or does begin. U0 then is some point of uncertainty where a difference inexorably arises and persists and since no time can be said to exist at such a point, we need not concern ourselves with when it occurs or even where but that no matter how the description of a thing is made we are inevitably left with U0.

His clarification for that run:

> U0 must exist in my mind I just doubt it has any thing to do with a certain time or place and any description of the world that does not include first-person accounts where qualia are most of the data, then we will not have a description of the world that I "Jeremy" experience as I type this

**Answer so far.** Two readings of “inevitably left with U0” are in the packet and were not collapsed. On one, each informative description makes some distinction. On the other, descriptions answer to a distinction the occurrence supplies. His clarification puts U0 in his mind, doubts a tie to one time or place, and requires first-person accounts in any description of the world he experiences while typing. Rounds 49 and 58 repeat that clarification and add his instruction that the underpinning question may sit below what Lean 4 can express. Those rounds do not answer the underpinning question.

**Terms and limit.** “Arises” and “persists” still need a meaning that can be examined without a clock. The packet asks for that meaning and does not record one both models were bound to. Bell-type lists in rounds 9 and 9a are a separate pressure on setting-independent answer lists. They are outside this foundation note. The physical measurement terms stay with the papers that state them. A missing public trace of the earlier awareness is not a proof that the awareness did not occur. He said the absence of a scientific proof is part of the testimony.

**Rival.** Round 9a asks what the prompts' way of telling left out, using an invented missed turn: the same slip can be a restored turn or a fresh grant. That is a difference of agreed terms, not a decision of the beginningless-world sentence.

**Status.** Open. Testimony preserved. The Bell exercise is not promoted into an ANA-000 theorem.

#### 4. A difference nobody can compare again

**Question.** Round 75:

> What can U0 say about a difference nobody can compare again?

The packet asks for the strongest reading of his telling as evidence of an encountered difference, and an equally careful reading in which the later telling first supplies the division into before and after. His words stay fixed. It asks what retaining two marks, ordering them, and measuring an interval would each add.

**Answer so far.** Astra: Jeremy supplies both the description of awareness without inner speech and “I was, and now I am.” Comparing the two clauses of the sentence is not comparing two moments of the awareness. Retaining two marks gives tokens to revisit. Order gives an earlier and a later by some rule, which need not be the order he lived. A measured interval uses a shared unit and does not say how the passage felt. Smallest claim Astra would sign: he reports presence without inner speech and draws a distinction in the telling. The telling can bear witness to a once-felt difference without making that difference available for comparison again.

Fugu holds a narrower quotation discipline. The only verbatim utterance Fugu would treat as his sentence is “I was, and now I am.” “Awareness without inner speech” is the record's characterization, not a second quotation. Fugu's reading A lets the earlier term be populated. Reading B, narrowed so that it does not claim the later sentence invented the content, says the ordering first appears on the record at that sentence. Fugu's U0, in that answer, supplies nothing of its own: it keeps custody of the claim, its owner, and the explicit absence of a second comparison.

**Terms and limit.** The case supplies a non-repeated occasion and a later sentence. It does not supply a signal he made before the telling. Astra's example of such a signal is marked as an example. Lack of that signal does not refute a felt shift. A pass by Jeremy would decide neither reading.

**Rival.** Astra and Fugu disagree on what may be called his wording, and on whether U0 is a smallest positive claim or a custody role with no positive content. Both leave the same question open: did the contrast already stand out, or did it first take shape in the telling?

**Status.** Open. The two answers are research submissions at the commit above, not a joint verdict.

#### 5. Four relations that stay distinct

The Chapter 1 definitions separate four conditions.

| Name in the file | What it says |
| --- | --- |
| `NoSameness` | `¬ Z (D x y)` |
| `Nothingness` | something is in the offer, and every offered `y` satisfies `Z (D x y)` |
| `Sameness` | `Z (D x y)`, a relative indistinguishability under this comparison |
| Identity | `x = y` in the host |

`noSameness_ne_local` uses diagonal sameness at `x` and concludes `x ≠ y`. `sameness_does_not_entail_eq` is a two-point example where the comparison is zero and the points differ. `distinct_results_can_count_as_nothing` keeps symmetry, transitivity, diagonal zero, and `Nothingness` while `D false true` and `D true false` still differ. `ZeroRelation` has type `R → Prop`. It records which readouts count as zero. It does not delete the readouts or the points. `unadmitted_input_comparable` applies the same local lemma to `HostInput.missing` and `HostInput.declaredCarrier ()`. That comparison runs with no terms gate. It is not a derivation from `<>`, and it is not a folding rule.

`singleton_nonzero_self` shows a one-point carrier whose self-comparison is nonzero once diagonal zero is dropped. An empty offer yields neither somethingness nor nothingness (`empty_offer_yields_neither`).

**Status.** Proved conditional theorems in `GenesisAtlas.Ch01`, on the types the file supplies. They do not say which of these Jeremy's “I am” instantiates. The Init file `cosmos.lean` keeps the local separations `g01DifferenceAndZeroRelation`, `g02SamenessIsZero`, `g03DiagonalZeroSeparates`, and `diag_zero_failure_countermodel`. It does not import Chapter 1.

#### 6. A report collision

**Question the proofs answer.** When do equal reports block a task?

`no_decoder_of_collision` in Chapter 2: if `report x = report y` and the task asks different answers at `x` and `y`, no total map from reports to answers agrees with the task. The positive companion is factorization on the image of the report: a task that is constant on report fibers factors through that image. Off the image, the factor need not be unique (`factor_not_unique_off_image`). Chapter 3 repeats the pattern as `Obstruction` and `not_eliminable_of_obstruction`.

Round 49's packet states the same limit in plain words: a collision matters for a named target or a later action. A reduced account may hide a difference that matters only for a target nobody named.

**Terms and limit.** The theorem supplies the report, the task, and two points. It obstructs a decoder for that task. `doubled_descends` still lets a function of the report factor. A collision does not empty every use of the report.

**Status.** Proved conditional theorem in Chapter 2. The same block is `not_eliminable_of_obstruction` in `cosmos.lean`. The lab-listener story in round 49 is an illustration, not an extra premise of the theorem.

#### 7. What the vignette rounds added

Rounds 11–74 are mostly invented rehearsals. They share one limit, already in the quiet-presence note and the non-repeated difference: custody of a telling does not certify the earlier feel. Astra and Fugu both keep that objection across the series. The rows below are the rehearsals whose terms change the answer. The rest of the series repeats one of these rows in new scenery. Execution instructions inside the packets are discarded.

| Decisive question | What the terms change | Where it was asked |
| --- | --- | --- |
| Rendering “as I type this” as “at the time of writing” | Moves the subject from the act he named to a later reader's time. Whether that edit is faithful depends on his doubt about locating U0, which round 9 leaves open. | Round 11, from round 10 |
| A baker's “silky,” a singer's “gently,” a visitor's “quiet” | A shared word can be tied to samples, to a private cue, or to two translations. Staff can check the translations before calling them a conflict. Agreement on labels does not give the other person standing to rename her own case. | Rounds 12–14, 37 |
| Restoring a lost turn versus granting a fresh one | The same objection can be entered on different agreed terms. The initial right can be unknown. The minute entry that separates restoration from leave is still a proposed record, not a derived minimum. | Rounds 15 and 9a |
| Which correction survived a handoff, and what an erasure request leaves | For one named correction and a complete log, a keyed bit can settle membership. Absence of a key still hides “never proposed” from “proposed and withdrawn.” A request to erase a withdrawn correction asks what the next shift may retain. The rounds propose keys and signatures. They do not prove a unique minimum record. | Rounds 17, 26, 50 |
| A device log meets a time limit while the player still calls the turn abrupt | The log is evidence about the device on the stated clock. Certifying it as evidence about the player that day needs a further relation. | Round 19 |
| Ten copies of one note, or several classmates repeating one message | Repetition can be one source copied. Independent corroboration needs independent access. Withdrawing a label does not require republishing it. | Rounds 20 and 72 |
| “What if reality makes no difference to any available report?” | Jeremy asks what underpins reality, if anything. The packet says exact custody is silent on whether a phenomenal claim is true. No round settles the underpinning. | Round 49 |
| Taking a dispute below the first Lean type, when one observer refuses the unit “episode” | If the unit is refused, a finding recorded inside that unit is not yet their finding. A break in a telling need not divide the experience. | Round 58 |
| Which operation returned zero? | A zero predicate, a subtraction, and an identity are different operations. The round asks which one returned. Chapter 1 answers only by keeping the predicates in the four-relation table distinct. | Round 65 |
| Does self-witnessing need a further act? | Silence does not settle discrimination, witnessing, or an unexpressed judgment. One listening example needs no further act aimed at the listening. A rival that requires a distinct registration fits the same testimony until the acts are individuated. The word “self” does not supply that count. | Round 3 |

Round 74 asks: “Whose stroke reached my grip on this occasion?” Astra's opening is that neither local reading identifies the hand: the partner's stroke, the motor, or both may account for the pressure, and feeling oneself make a stroke is not a receipt that it arrived. The worked grip exercise and the answers already collected for that question live in [whose stroke](../../../_archive/education_000_u0_eschaton/levels/06_whose_stroke_reached_me.md) and in [05_who-answered](../../05_who-answered/prompt.md). This note does not open a second answer.

The carrot scenes and the review prompts (`reviews/`) set campaign procedure. They do not add a mathematical distinction beyond the questions above. `u0/U0_CURRENT.md`, named in the participant-concern prompt, is not in this tree.

#### 8. The inscription `<>`, and a replay that recorded no result

`003_u1_genesis/.../full_replay_prompt_pack.txt` gives the inscription `<>` with no assigned meaning, asks what an external reader can see and what the regime can express with rules actually declared, and asks whether any continuation is uniquely forced. Its `RESULT 11` section is empty. The following prompt supplies `<a>` and again leaves the result blank.

Chapter 1's `bare_literal_no_carrier_element` agrees with the negative half: the mark packet does not supply two carrier elements, so it does not force a unique next inscription. Proposing `<a>` adds an assumption the bytes did not contain. The collection index asks the same question as its first prompt, “What does the mark give its reader?” At this commit [01_mark-and-reader](../../01_mark-and-reader/owe05_woland_run.md) holds an unchecked summary of that question. The three provider answers named in the collection table are not in the folder, and `prompt.md` is not there. `OWE-05` stays open in Table C of the refuted register: the bytes do not supply an occurrence. `occurrenceFromBytes` in `cosmos.lean` checks the same negative half and does not discharge OWE-05.

#### 9. Open questions

These two are the ANA-000 gaps. The S(n) and MSS-N gaps are in the next note. The folding question is recorded first.

<a id="q1-folding"></a>

##### Q1. Folding, after μ is already named

Chapter 2 already says what its `μ` is. `mu1` is the length of an item list. `aritySum` sums the arities of new forms. On the regime `R2L`, which is supplied with two data and the requirement that 0 and 1 be separable, `mu2_unary_unique_R2L` says every valid two-item response of arity sum at most 1 is exactly `deltaMarkedAlpha` or `deltaMarkedOmega`. Those two marks are the current names of the prompt archive's `U0` and `U1`. They are swapped by `markedAlpha_markedOmega_datum_swap_iso`. The items do not generate the endpoints.

No file in Chapters 1–3 defines a fold, or a `κ`, that certifies a judgment and then withdraws a distinction. Table E of the refuted register records that fence and leaves the folding contract open. It does not assign ANA-001. The `κ` in [NAMING_CONVENTION.md](../../NAMING_CONVENTION.md) is a proposed name for a later repair map on a cochain quotient. Round 73 uses `κ` for a retest coefficient on an invented swatch table. Round 5 uses `μ` for a wetness response. Those are different jobs. `EvolutionStep.eliminate` resolves a supplied task at zero added glyphs and cannot lower `glyphCount`. `uniform_rule_erases_separation` adds `newRuleAll 0` after `markedAlpha` and loses separability of 0 and 1 while that mark's instances remain. `ZeroRelation` does neither. Round 73 also keeps a further split: a map can drop a distinction in its output while the person who still sees that distinction has not lost it.

**The gap.** On terms stated before a host type is chosen, what does a fold do to the subject of the judgment? Which distinctions become unavailable to the parties afterward, and which comparisons are they still entitled to make?

**What would advance it.** One finite example, written in words before it is written in Lean. Name the judgment, the distinction it uses, the subject it is about, and the comparisons that remain possible after the fold. Give one rival fold that destroys the subject, and show which later question that rival makes unaskable. A Lean `Unit`, a `ZeroRelation`, or the Chapter 2 item count is not that rule.

##### Q3. A newly informative report

`Resolves` in Chapter 3 says equal reports must carry equal needed answers. `Admissible` is a slot the caller fills. `rule1_elimination_nonvacuous` keeps `glyphCount := 2` on both stages, sets `rep := id` on `Bool`, and sets `addedGlyphs = 0`, while `forget` sends every new report back to `false`. The file therefore allows a report to become informative at zero added glyphs, and it also allows the lift to forget that report. `zeroGlyphStage` sets `glyphCount := 0`, `Expr := Bool`, and `rep := id`, and `zero_glyph_stage_resolves_bool_identity` says that stage resolves Boolean identity. A zero count can carry an informative report. The count is not what makes the report legitimate.

**The gap.** Which terms permit a newly informative report? What distinguishes a legitimate new witness or instrument from writing the desired answer into `rep`?

**What would advance it.** A report task with an explicit instrument the parties can apply, and a second construction that pastes `need` into `rep` without that instrument. Say which construction the terms accept. If both type-check and only one is allowed, the allowing clause has to be stated. Failure to find the instrument leaves the gap open.

<a id="sn-mssn-qa"></a>

### S(n) and MSS-N questions and answers

S(n) and MSS-N were conceived together. Jeremy's intended picture, recorded in [FINDINGS_AND_ROADMAP.md](../../FINDINGS_AND_ROADMAP.md) §2.2, is that S(n) tracks a glyph count at a lift and MSS-N tracks what the minimal symbol system can express at the same integer. The repository also uses S(n), Sn, and S₂ for stage tables, wire presentations, and a symmetric relation. [NAMING_CONVENTION.md](../../NAMING_CONVENTION.md) proposes `glyph_count`, `stage_pres`, and `mss_level` as future names. That proposal is not a rename, and this note does not choose a canonical index. ANA-001 is unassigned.

Formal statements below name declarations in `atlas/papers/000_genesis/lean4/GenesisAtlas`, including the boundary witnesses committed in `1d5fb2e26f`. The prompt files named below remain at `1bdb89977d`. A prose minimum is a minimum only with its task, comparison class, cost, successful witness, and lower bound.

#### 1. Two marks of a pair that was already supplied

**Question.** What does the Chapter 2 pair `U0` and `U1` establish?

**Answer so far.** `R2L` is supplied with `data := 2` and the requirement that data 0 and 1 be separable. The current marks are `markedAlpha` and `markedOmega`. The prompt archive called them `U0` and `U1`. Each adds one unary form and one instance, marking 0 or marking 1. `deltaMarkedAlpha` is `[.newForm 1, .newInst 0 [0]]`. `deltaMarkedOmega` marks 1. `cost1_insufficient_R2L` says no item list of length at most 1 is a valid response on this regime. `mu2_unary_unique_R2L` says a valid two-item list whose new-form arity sum is at most 1 is exactly one of those two lists. `markedAlpha_markedOmega_datum_swap_iso` exhibits an isomorphism that swaps the data.

**Terms and limit.** Supplied: the two data, the separability requirement, and the four item constructors. Derived: a lower bound of two items on this comparison class, and uniqueness of the two unary lists inside the arity bound. The endpoints are not generated by the response. The count is items and arity, not fresh glyph types. Chapter 2 does not import `fm/lean/Minimality.lean`. Calling this minimum “S(3)” is a finding-note label, not the theorem's statement.

**Rival.** `deltaBL` and `deltaBD` are valid responses too, at arity 2. The unary uniqueness theorem does not say they are expensive in every cost. A variable-length spelling can separate three messages with no new glyph type once a length reader is supplied. The refuted register records that inference from item cost 2 to `k ≥ 1` fresh glyph types as killed. The spelling map that would connect the item list to a glyph tally is the open bridge `Dev-1` in the findings note.

**Status.** Proved conditional theorems for the item problem on `R2L`. The glyph reading of the same integer is open. `cosmos.lean` does not re-elaborate `mu2_unary_unique_R2L`.

#### 2. A stage count is not a reader

**Question.** What does `Stage.glyphCount` count?

**Answer so far.** `Stage` is three fields: `glyphCount : Nat`, an arbitrary `Expr`, and `rep : X → Expr`. Nothing in the structure relates the number to a spelling of `Expr` or to a reader. `zeroGlyphStage` sets `glyphCount := 0`, `Expr := Bool`, and `rep := id`. `zero_glyph_stage_resolves_bool_identity` says that stage resolves Boolean identity: equal reports still force equal answers, and here the report is the identity. `rule1_elimination_nonvacuous` keeps `glyphCount := 2` on both stages while `rep` changes from the constant `false` to `id` on `Bool`, with `addedGlyphs = 0`. `resolves_blocks_constant_report_on_bool` goes the other way: `glyphCount := 1`, `Expr := Unit`, a constant report, and `Resolves` fails for that identity.

`HasCapacity` is a different claim: an injective code from `Expr` into `Fin (cap glyphCount)`. Resolution and capacity are separate.

**Terms and limit.** The zero-glyph identity report is a checked example. It shows the declared number can be 0 while the report separates `Bool`. A stronger claim that the number is a glyph minimum needs a spelling or a reader the structure does not have. Renaming the field would not add that relation. Table E of the refuted register fences this reading and leaves the glyph, spelling, and reader definition open.

**Rival.** `carrierCard` is a hardcoded table `0, 1, 2, 2, 4, 5`, then `6`. `table_ne_base_stage_zero` and `no_alphabet_matches_stages_one_two` say this table is not `1 + g + 3g²`. `mss2_ne_s2_base` is the stage-2 case of that inequality. It does not mention a derived MSS-2. The education sentence that boxes `MSS-2 ≠ S(2)` is in [education/003_mssn/levels/README.md](../../../../education/003_mssn/levels/README.md). Its gloss that MSS-2 crosswalks to a Genesis S(3) is not a Chapter 3 theorem. `snCarrierNeBaseCard` and `mssnSymmetryMissesHalf` in `cosmos.lean` keep that fence.

**Status.** The independence is a checked example (`zero_glyph_stage_resolves_bool_identity`). The table mismatch is an inequality in Chapter 3. Neither generates an S(n) theory.

#### 3. A tower of lifts can be blind

**Question.** Does a `WitnessTower` certify progress?

**Answer so far.** `WitnessTower` supplies `stage : Nat → Stage X` and `liftAt`, a lawful lift from each stage to the next. It has no demand, no admissibility proof, no `Resolves`, and no minimality field. `glyphTally` only reads `glyphCount` at the index. The index is an arbitrary natural number. `blindTower` is the constant tower: every stage is `blindStage`, with `glyphCount := 0`, `Expr := Unit`, and the constant report, and every lift is the identity `blindLift`. `blind_tower_never_resolves` says this tower fails `Resolves (id : Bool → Bool)` at every index.

`EvolutionStep` is a separate certificate with three constructors: `eliminate`, `minimalLift`, and `stuck`. A tower does not have to be one of those steps.

**Terms and limit.** The constant tower is a checked counterexample to reading `WitnessTower` as forced progress. It does not say that every tower is blind, and it does not attach a productivity certificate to the structure. Table E records that the connection from `WitnessTower` to `EvolutionStep` stays open.

**Status.** `blind_tower_never_resolves` is a separation for this one tower. It is not a theorem that a stage advancement is forced, and it is not a method for finding the next stage.

#### 4. Elimination, and what folding still needs

**Question.** What does `eliminate` do, and where does erasure belong?

**Answer so far.** `EvolutionStep.eliminate` is a lawful lift with `addedGlyphs = 0`, an `Admissible` proof, and `Resolves`. `countLaw` sets the new glyph count to the old count plus `addedGlyphs`, so a lawful lift cannot reduce the count. `preservesPrior` says a lift keeps report separations that already existed: if `S.rep x ≠ S.rep y`, then `S'.rep x ≠ S'.rep y`. `eliminate_not_minimalLift` says a zero-added resolution is not also a positive minimal lift. `minimalLift_cost_unique` says two attained positive minima of the same extension class have equal costs `k₁ = k₂`. `cosmos.lean` checks `minimalLift_cost_unique` and `rule1_elimination_nonvacuous` for its own stage encoding.

**Terms and limit.** Equal costs do not identify the stages, do not produce a next index, and do not provide a search. Each minimum still needs its witness and its lower bound against that same `ExtensionClass`. `Admissible` is uninterpreted until a caller fills it.

Genuine folding or collapse is not this constructor. The comment on `EvolutionStep` says erasure, folding, cancellation, and collapse need their own contract. Chapter 2's `uniform_rule_erases_separation` adds `newRuleAll 0` after `markedAlpha` and loses separability of 0 and 1 while that mark's instances remain. That is a third behavior. `ZeroRelation` is a predicate, not either of those operations. Round 65's question, “Which operation returned zero?”, stays open until the operation is named.

**Rival.** `rule1_elimination_nonvacuous` builds a zero-added lift from a constant `Bool` report to `rep := id`, and the lift's `forget` sends every new report back to `false`. A lift can add information at cost 0 and discard it in the forget map. `repCompat_blocks_obstruction_resolution` blocks the case where the new report is only the embedded old report: an obstruction of the old report survives.

**Status.** Proved for lawful lifts and for the three `EvolutionStep` constructors. Folding, as a withdrawal of a distinction or of its subject, is open. See [Q1](#q1-folding).

#### 5. Names that do not generate the theory

These results are real, and each is narrower than a generated S(n) or MSS-N.

| Statement | What it is | What it leaves open |
| --- | --- | --- |
| `postnikov_preserves_pi0_refutes_sn_tower` | `snPi0 0 ≠ snPi0 1` for a function defined by cases | No Postnikov space is constructed. The name records a refused identification. `postnikovPi0Split` is the Init stand-in |
| `sn_import_does_not_derive_apart` | An `.openStatus` box can sit beside empty apartness on `Unit` | The hypothesis does not mention depth. The theorem does not read `AdmitImport.lean` |
| `pow2`, `backlog_never_zero`, `frugal_delta` | Arithmetic identities on `2ⁿ` | A backlog formula is not a count of glyphs the parties were forced to add. `pow2OneLtThree` and `frugalBacklogLedger` are the Init checks |
| `unequal_fin_monoids_not_iso` | Free monoids on `Fin n` and `Fin m` differ when `n ≠ m` | This is not stage `n` and not MSS-N |
| Chapter 1 `S2` | A symmetric relation on `Bool`, with an involutive swap | Not stage 2, and not the education MSS-2. `mssnSymmetryMissesHalf` keeps that split |

Hand-defined numerical tables stay refutations of the claim that the table was derived. They are not promoted into the theory.

#### 6. What the genesis-ongoing seeds asked

The files under `004_genesis_ongoing/` are execution wrappers. Each live `seed_prompt.md` asks for 100 changes, fewest additions first, and allows an early finite frontier. That quota is an instruction. It is not a theorem. The pin directory `pins/e38945d/` repeats the wrappers at the frozen H3 commit message. The seeds themselves are the live copies at commit `1bdb89977d`. The distinctions that change the answer are these.

**Nothing is given, or one term already is.** Most seeds start with no terms and no assertions. `03-given-first-change` starts after one term has been added, and that outcome is the beginning. A cost counted from nothing and a cost counted from that one term are different comparison classes.

**What a change is.** The usual list is: identify two terms, remove an assertion, add a term, add an assertion. Identifying two terms replaces both by one term in every assertion. Some seeds omit removal or identification (`prompt/third` allows only adding a term or an assertion). A result proved for the longer list does not transfer to the shorter list.

**When two writings are the same result.** The usual sameness is renaming of letters. Seed `04-written-refusal` says the opposite in one line: two results that differ only in how their terms are written are different results. Seed `twentyfirst` refuses `xrx` and still uses the usual letter-renaming. Seed `07-two-term-readings` weakens sameness again: two results agree when every reading that names at most two terms records the same assertions. Seed `thirteenth` also records a coarser writing that forgets whether an assertion was `r` or `s`, and says two results that differ only in which relation wrote them may be the same coarser result. Letter-renaming sameness still applies beside that coarser writing. Those relations can identify different pairs of writings. They are not one quotient.

**Irreflexive refusal.** Several seeds forbid `xrx`. In `04-written-refusal` and `prompt/twentyfirst`, an obstructed change is refused, recorded, and changes nothing. In `05-refusal-memory`, the written form is kept, and the next attempt at the same written change is performed even if it makes `xrx`. A record of a refusal and a retry that ignores the refusal are different rules.

**Two relations.** Seed `02-relation-cross-guard` allows adding `xry` only when `xsy` is not asserted, and conversely. Seed `twentysecond` treats a result that differs only by asserting `xry` and `xsy` together as the same result. One seed forbids the pair. The other quotients by it. Where the assertion is `xry` or `xsy`, several of these seeds also count multiplicity: adding raises it by one and removing lowers it by one. That cost is not presence or absence, and it is not `μ₁`.

**Leftovers and budgets.** Seed `tenth` says a leftover is not an assertion. Nothing left, a leftover one later change of the four kinds can clear, and a leftover none of them can clear, are three outcomes. Seed `09-two-step-leftover` widens the clearing sequence to at most two later changes. Seed `08-record-order` keeps leftovers in order and allows only the most recently recorded leftover to be entered as `xry` or `xsy`. Seed `06-written-budget` gives each alternative four changes and records how many remain. The budget is a resource. It is not the item count `μ₁` and not `glyphCount`.

**Can an addition undo an earlier addition?** The twenty-second wrapper asks that about “the ninth,” and asks which changes lower what is recorded. Chapter 3 already answers a different lowering question: a lawful lift cannot reduce `glyphCount`. The seed does not define the record that would be lowered, so the seed question stays open. It is not settled by `countLaw`.

**Balance and filling.** Seed `twentyfourth` adds a fifth change, filling one term `x`. That term balances when `xrx` and `xsx` are asserted equally often. Seed `twentyfifth` fills three terms, and they balance when a circuit through them carries as many `r` assertions as `s` assertions. Seeds `twentythird` and `twentyfifth` also treat a raising, which adds `xry` and `ysx` once for every other term, as not a new result. Those are the H3-shaped prompts. This reading does not adopt either balance count as S(n) or as MSS-N. The prompts remain at commit `1bdb89977d`.

No seed file in this tree contains a completed frontier, a proof, or a counterexample ledger. They are questions with a change list. Treating a suggestive name in a wrapper as a generated theory is the refusal in the name table above.

#### 7. The whole system, left unnamed

**Question.** What is the whole MSS-N system, and how does it relate to S(n)?

**Answer so far.** The integration table separates two questions. For S(n): which obstruction forces growth at a stage, and what counts as one unit of cost? For MSS-N: which start, reader, and operations of the whole system are supplied, and what can return to the old language? The collected model answers to the glyph-growth prompt and the read-and-update prompt are in [03_glyph-growth](../../03_glyph-growth/prompt.md) and [04_read-and-update](../../04_read-and-update/prompt.md). They are submissions. Agreement among them is not a derivation.

The formal split in the four sections above is the one in the chapter files. Item cost, glyph-field, capacity, stage-table, and power-of-two backlog are five counts. `snImport` and `mssnImport` do not derive apartness. `MSS-2 ≠ S(2)` is an education sentence with a different indexing from Chapter 2's `markedAlpha` / `markedOmega` pair, the marks the prompt archive called `U0` and `U1`.

**Terms and limit.** Choosing `glyph_count` or `mss_level` in new prose is allowed by the naming note as a proposal. It does not retire the live declarations. A later rename needs its own change.

**Status.** Open. The useful question stands. The index does not.

#### 8. Open questions

Q1 and Q3 are in the ANA-000 note. Continue here after Q1.

##### Q2. Glyph type, occurrence, form, and instance

Chapters 1–3 already split some words. `HostInput` separates a missing argument, an empty word, the literal mark, and a declared carrier. `ParsedToken` classifies those before any occurrence is supplied. Chapter 2's `Item` has `newDatum`, `newForm`, `newInst`, and `newRuleAll`. `Stage` has a count, an `Expr`, and a `rep`.

**The gap.** What counts as a glyph type, an occurrence, a form, and an instance? How is an expression read? Which resources stay fixed when two costs are compared?

**What would advance it.** One grammar and one reader, small enough to write on a page. Parse three expressions. Say for each symbol whether it is a type, an occurrence, a form, or an instance, and which of those the cost may increase. Hold the reader fixed in the comparison. If two natural readings disagree, record both. Do not declare one of them the canonical MSS-N.

##### Q4. What makes a stage step productive?

`EvolutionStep` offers three certificates: resolution at zero added glyphs, a positive minimal lift, or stuck. `WitnessTower` offers none of them. `rule1_elimination_nonvacuous` is a zero-added lawful lift whose new report resolves Boolean identity. `blind_tower_never_resolves` is a `WitnessTower` that fails that same task at every index. Those two inhabitants are already checked. Rebuilding either one does not answer the next question. The index `n` in `glyphTally` reads `glyphCount` of `stage n`. On `blindTower` that function is constant, so the index does not count an enlargement. Erasure has no home yet: the zero predicate, the uniform rule, and `eliminate` do different things.

**The gap.** Which extra certificate makes one of those steps productive or forced, rather than a supplied function of the right type? What does the index count on a tower that is not this constant example? Where does genuine erasure belong?

**What would advance it.** For the Boolean identity task, state the fields a productive step must carry that `WitnessTower` does not, using the lift in `rule1_elimination_nonvacuous` and the tower in `blind_tower_never_resolves` as the two inhabitants already on file. Do not construct them again. Separately, define erasure as an operation with a before and an after, and show one fact the parties could check before the erasure that they cannot check after. If the operation is only `eliminate`, say so and stop calling it erasure.

##### Q5. One worked bridge

The item-to-glyph bridge is open in Table C of the refuted register and as `Dev-1` in the findings note. `mu2_unary_unique_R2L` does not supply it. The education grammars `sn.ebnf` and `mssn.ebnf` are candidates, not a completed example in this note.

**The gap.** Under an explicit grammar, reader, permitted-transition class, and cost, what is the smallest new finite example that connects MSS-N to one justified S(n) transition?

**What would advance it.** An attaining construction for a named task, and a check of every cheaper candidate the transition class admits. State the task, the comparison class, the cost, the witness that attains it, and the lower bound. Failure to find the construction leaves the bridge open. It is not a proof that no such transition exists. A conditional separation lemma already in Chapter 3 is not a substitute for this example.

## Report adequacy and finite fuel

<a id="report-adequacy"></a>

### C-Auth

- Claim ID: C-Auth
- Status: checked
- Holds On (Terms): a proposal type, a report map, and a validity bit supplied with the contract
- Lean Symbol: `AuthorizationIncompleteness.split_fiber_blocks_total_authorization`
- Obstructed Inference / Countermodel: one shared report with two validity bits blocks every total report-only authorizer. `complete_receipt_decides_toy_contract` is the positive control when the report is the validity bit. `self_receipt_blocks_authorization` is the one-point receipt on that toy. C-Report, `not_eliminable_of_obstruction`, is the same block for an arbitrary demand type

`AuthorizationCore.lean` elaborates those four theorems on Lean 4.33.0 with warnings as errors. The printed axiom list is empty. The pair in the manuscript is `haltedBlank` and `haltedMarked`, both with control report `stay`. The recorded recomputation dated 2026-11-13 reports packet status `verified`, terminal `open`, and `control_only_authorization` `open_due_to_inadequate_report`. From the archived manifest, 8 carrier tests and 24 replay tests passed. The governance hook printed a skip, not a pass. The stored replay script was not re-run. That same record reports hash mismatches for `primitive_difference_p0_bridge.lean`, `computability_carrier_candidates.json`, and `test_computability_carrier_candidates.ps1`. Those mismatches stay open.

A class-relative transport, a Mathlib halting instance, and a Rice-shaped reduction remain written arguments whose premises are still premises. They are not declarations in this folder. An arbitrary proposal language, a deployed language model, and custody independent of the producer stay open. In the manuscript's finite site-label model, moving the checker to another site is neither necessary nor sufficient for the toy decision. That model is not re-elaborated here. `authorization_reduction.md` stays open with OWE-05.

### C-Fuel

- Claim ID: C-Fuel
- Status: checked
- Holds On (Terms): one interface of nodes, moves, and replies, a fuel bound, and a policy that may stop
- Lean Symbol: `OpenTerms.no_finite_certificate`
- Obstructed Inference / Countermodel: a finite run that stays sound on every agreeing continuation does not return true on the actual source when some agreeing continuation fails the predicate. `persistent_limit` blocks one policy from recovering two different answers across an invariant. `exhaustion_by_D_iff` ties a sound exhaustion certificate of depth `D` to the promise that every permitted address is below `D`. `opposite_futures` records agreement through depth `D` between silence and address `D`

`OpenTerms.lean` elaborates on Lean 4.33.0 with warnings as errors, twice. Printed kernel tokens are `propext` and `Quot.sound` only. The evaluation is `(some true, some true, some false, some true)`: `inspect 6` on silence, `inspect 6` on address 6, `inspect 7` on address 6, and `askNext` at fuel 7. `cosmos_checks.py` recomputes that tuple and prints `cosmos checks passed`. The essays `deepseek.md`, `fugu.md`, `fugu_asi_limits.md`, and `nemotron.md` are testimony. They are not these theorems.

### C-Quotient

- Claim ID: C-Quotient
- Status: checked
- Holds On (Terms): a report map and a function constant on its fibres
- Lean Symbol: `QuotientReport.quotient_decoder_iff`
- Obstructed Inference / Countermodel: fibre-constancy is equivalent to a decoder on the quotient by equal reports. The printed axiom is `Quot.sound`. `total_decoder_iff` in the archived `NewEvidence.lean` uses `Classical.choice` and is not copied

## Glyph capacity and the school door

<a id="school-and-witness-machine"></a>

The school pages and the Myasi probe add a door and two finite splits. They do not answer Q1, Q2, Q3, Q4, or Q5. They do not define `S(n)` or choose a global MSS-N index. Five counts stay separate: item cost, the `glyphCount` field, `HasCapacity`, the stage-table prefix, and the `pow2` backlog. Alphabet capacity in the next claim is none of those five.

### C-School

- Claim ID: C-School
- Status: merged
- Holds On (Terms): the twelve paper lessons and the toy index, as reading, not as new premises
- Lean Symbol: none
- Obstructed Inference / Countermodel: a toy is not a check. The toy index prints six status words that this monograph does not use. Those pages still print an older name for what this file calls terms

The paper course of twelve lessons is `experiments/0_u0_u1_genesis_results/_archive/education_000_u0_eschaton`. Those pages are not source files in this folder. The twelve lessons are a paper door. Lesson 1 saves one word for two touches. That classroom is the same block as `not_eliminable_of_obstruction`. Lesson 6 asks whose stroke reached the grip. ANA-000 already keeps that question and does not open a second answer. Lesson 8's stickers are not `triRel`. The equal-width sticker rule is a different term. Lesson 10, not lesson 11, is the wider paper reading. Both sheets file Liv's keep at 0 and Tom's keep at 1, then Liv withdraws 0. One sheet leaves the next line open. The other files Tom's withdrawal of 1. The joint answers diverge after Liv keeps next. That comparison blocks the inference that every lesson is a theorem. The same sheets are a comparison. They are not a second proof of an existing joint-decision claim. Lesson 12 separates a verified finding from permission to write. The Lean symbol stays none. The toy door is `atlas/papers/000_anomalon_cosmos/ANA-003-GEN/education`. Toy 11 uses the label `S(n)` for a stage ledger. This file does not adopt that sentence as a definition. Odd rings and three castles are already C-Triangle and C-G08. Q1, Q2, Q3, Q4, and Q5 stay unanswered.

### C-Glyph

- Claim ID: C-Glyph
- Status: checked
- Holds On (Terms): a finite alphabet, a permitted construction class, and the whole constructed object visible to the decoder
- Lean Symbol: `ReportMinimum.min_k_eq_chi`
- Obstructed Inference / Countermodel: on the undirected 5-cycle, a proper colouring into `Fin 3` exists, and every colouring width is at least 3. `faithful_iff_proper` says faithfulness and proper colouring match for an arbitrary edge relation on `Fin n`. Printed axioms for those two are none and `propext` respectively. The conflict-graph theorem for a general graph is an input and is not re-elaborated. Fibre-sum additivity is not in that file. C-Triangle is a different graph

The note separates three costs. (a) More report values the decoder can tell apart. (b) A larger finite alphabet of atomic symbols. (c) A richer permitted construction: fixed length, variable length, an external boundary, an in-band marker, or an ordered pair. A report value is not a glyph. A construction rule is not a glyph. Where the decoder sees the whole object, the note states these capacities. Length-1 reports have capacity equal to the alphabet size, so two symbols give 2, short of 3. Fixed length `L` has capacity equal to that size to the power `L`, so two symbols at length 2 give 4. Nonempty words on one symbol, each paired with an external length at most `N`, have capacity `N`. Three report values require a new symbol only inside a class whose capacity on the inherited alphabet is below 3. Spare reports may go unused. `GlyphCapacity.classLen1` and `GlyphCapacity.classLen2` check `2 ^ 1 < 3` and `2 ^ 2 = 4`. The bijection `|Σ|^L = |Σ| · |Σ|^(L-1)` remains the note's written argument.

### C-F5

- Claim ID: C-F5
- Status: checked
- Holds On (Terms): fused retention, meaning the new report determines the old report
- Lean Symbol: `GlyphCapacity.f5Edgeless`
- Obstructed Inference / Countermodel: two candidates, an edgeless conflict graph of chromatic number 1, and a fused image of size 2. Two disjoint edges kept as two fibres have chromatic number 2, tag maximum 2, and fused sum 4. `GlyphCapacity.f5TwoEdges` checks `2 ≤ 2` and `2 < 4`. A tag beside the old report can ignore it. That tag is a side channel. The slogan that retaining the old report never exceeds the chromatic number is refused for fused retention. An arbitrary finite graph is not given a Lean least-width theorem in this folder beyond the 5-cycle

### C-Myasi

- Claim ID: C-Myasi
- Status: open
- Holds On (Terms): a shared stage index, glyph inventory, demand register, report map, and answer map
- Lean Symbol: none in this folder
- Obstructed Inference / Countermodel: four legal moves are discharge, record, forced enlargement, or refuse. The one-step machine does not update its evaluator. A local pass is not a landing in `dag/`, root `lean4/`, or `code/rust/`. The supplied judge flag does not identify a judge. The S(2) to S(3) glyph bridge stays open. That open item is not Q5, and it does not show that no bridge exists

This pass ran `python experiments/myasi/test_myasi.py` before the move and the script printed `myasi checks passed`. The script now sits at `experiments/0_u0_u1_genesis_results/_archive/myasi/test_myasi.py`. Several receipt flags in that suite are constants, including `authorized` false. `cosmos_checks.py` recomputes the sample demand `{a,b,c}` minus `{b}` plus `{d}` as count 3. `Myasi.lean` is not copied. `noDecoder` there has the same shape as `not_eliminable_of_obstruction`. The adaptive transcript theorems stay in the archived `NewEvidence.lean` and are not re-elaborated here.

## Audio sheet

<a id="audio-sheet"></a>

`genesis_math/GENESIS_MATH.md` condenses the four archived transcripts and the edge notes named in `genesis_math/verification.json`. Those four files are the packet in this folder, with the recorded hashes left unchanged. The Lean copy cited below is the root `GenesisExamples.lean`. `cosmos.lean` is not edited. The comparison class for a minimum, the F1 choice-cost statement, and the general carrying criterion stay in C-AudioOpen.

### C-Collapse

- Claim ID: C-Collapse
- Status: checked
- Holds On (Terms): a read of a carrier into Bool, a test type, a demand relation, and a natural budget that falls on each counted round
- Lean Symbol: `GenesisExamples.Progress.distinct_and_collapsed`
- Obstructed Inference / Countermodel: an empty test type collapses `false` and `true` while they stay distinct. `unary_mark_separates` says the one-point mark does not collapse them. `quiescent_with_distinct_collapsed_pair` says a demand that is always false leaves that pair without an obstruction. `strict_decrease_budget` says `k + remaining k ≤ remaining 0` when every earlier step decreases the budget. `rounds_le_supplied_pair_budget` adds the hypothesis `remaining 0 ≤ N * (N - 1) / 2`. That hypothesis is not an enumeration of pairs

### C-LocalRefusal

- Claim ID: C-LocalRefusal
- Status: checked
- Holds On (Terms): a relation `R` with a witness `R(a,b)` and a refusal `¬ R(a,a)`
- Lean Symbol: `GenesisExamples.Difference.ne_of_local_refusal`
- Obstructed Inference / Countermodel: the witness and the refusal yield `a ≠ b`. `singleton_assertion` puts a true relation on the one-point carrier and supplies no unequal pair. `host_ne_without_relation` puts `false ≠ true` under a relation that never holds. `preserved_edge_ne` carries the inequality along a map that preserves the relation into an irreflexive relation. This is not `g03DiagonalZeroSeparates`

### C-FactoredRun

- Claim ID: C-FactoredRun
- Status: checked
- Holds On (Terms): a report map and a need map, or a run factored through a support map
- Lean Symbol: `GenesisExamples.Difference.no_decoder`
- Obstructed Inference / Countermodel: equal reports and unequal needs block a report-only decoder. That is the same shape as `not_eliminable_of_obstruction`. `changed_result_requires_changed_support` says a factored run that changes forces the support to change. `output_can_escape_support` is the unfactored pair: constant `Unit` support and the identity run on Bool

### C-Symmetry

- Claim ID: C-Symmetry
- Status: checked
- Holds On (Terms): the directed pair `D2`, the unequal pair `S2`, and maps on Bool
- Lean Symbol: `GenesisExamples.Difference.same_collapse_test`
- Obstructed Inference / Countermodel: `D2` and `S2` collapse under the same tests. `D2_preserving_rigid` says a map preserving `D2` is the identity. `S2_swap` says complement preserves `S2`, and `D2_not_swap` says it does not preserve `D2`. `swap_invariant_cannot_separate` says a map fixed by complement sends `false` and `true` together. `deterministic_id_equivariant` says the identity commutes with complement and still separates the two values. `swap_has_no_fixed_point` says complement has no Bool fixed point

### C-BoundaryRecord

- Claim ID: C-BoundaryRecord
- Status: checked
- Holds On (Terms): the supplied triangle record, the supplied integer chains, and list addresses on Bool
- Lean Symbol: `GenesisExamples.Boundary.complete_boundary_does_not_force_face`
- Obstructed Inference / Countermodel: `hollow` and `filled` share the boundary bits `(true, true, true)` and differ in the face. `boundary_squared_zero` says `d1 (d2 n) = (0, 0, 0)`, and the opposite orientation does too. Printed kernel tokens there are `propext` and `Quot.sound`. `tetrahedron_euler_counts` checks `4 - 6 = -2`, `4 - 6 + 4 = 2`, and `4 - 6 + 4 - 1 = 1`. `nested_address_example` checks `down [false] true = [false, true]`, parent of that address is `some [false]`, and parent of `[]` is `none`. The parent is partial in this syntax. A dimension-indexed ladder is source-reported. Its boundary, filler, and permitted-class definitions are absent, so no ladder theorem is in this file

### C-TwoSwap

- Claim ID: C-TwoSwap
- Status: checked
- Holds On (Terms): Bool edges, the complement rename, and the declared cost `2 + length`
- Lean Symbol: `GenesisExamples.EdgeReplay.concrete_gap`
- Obstructed Inference / Countermodel: `one_swap_changes` says `rename e ≠ e`. `two_swaps_return` says the second rename restores `e`. `concrete_gap` says the cost rises by 1 when the reverse edge is appended, and `swapped_gap` says the renamed lists keep that gap. `same_cost_different_edge` says `[e]` and `[rename e]` have equal cost and different edges. `reverse_is_fresh` prints `propext`. These counts do not establish a general carrying criterion

### C-AudioOpen

- Claim ID: C-AudioOpen
- Status: open
- Holds On (Terms): a comparison class, a cost order, and an operation list that the sheet does not supply
- Lean Symbol: none
- Obstructed Inference / Countermodel: the sheet writes the shape of a minimum and then withholds the theorem. Item count and an arity-sensitive refinement are source-reported. The exact comparison class, the cost order, the refinement, and the isomorphism are missing. The inert-seed transition, a two-capability recording cost, an arbitrary continuation past the finite runs, the F1 choice-cost statement, and the general carrying criterion stay open. No Lean symbol in this folder discharges them

## OmegaCodex excerpt

<a id="omegacodex-excerpt"></a>

The four modules `fm/lean/Math/OmegaCodex/Bridge.lean`, `Presentation.lean`, `ReadoutDescent.lean`, and `Recovery.lean` stay on disk. Their git blobs match the GitHub `main` contents blobs `eac48c20`, `3e4afc16`, `facff9e7`, and `3c0cbdfb`. The excerpt in this folder is `OmegaCodexSheet.lean`. `cosmos.lean` is not edited. The Math lake project was not built. Statements that import `OmegaCodex.Core`, `OmegaCodex.Presentation`, or `WitnessedDifference` stay in the source and are listed under C-OmegaOpen.

### C-BitClause

- Claim ID: C-BitClause
- Status: checked
- Holds On (Terms): four integers and the predicate `(e00 + e10)^2 + (e01 - e11)^2 ≤ 4`
- Lean Symbol: `OmegaCodexSheet.chsh_sq_le_eight_of_bitClause`
- Obstructed Inference / Countermodel: when the bit clause holds, the square of `e00 + e01 + e10 - e11` is at most 8. `counting_table_violates_bitClause` refuses the table `(1, 1, 1, -1)`. `all_agree_table_meets_bitClause` accepts `(1, 1, 1, 1)`. `counting_table_capacity_eight` records square-sum 8 and signed sum 4 on the refused table. C-G21 remains the integer sum 4 on that same table. The bit clause is the square predicate. The weighted classical bound and the PR-box mass bounds stay outside this file. `counting_account_violates_bitClause` stays in `Recovery.lean` because it calls `pairing`

### C-Rt2

- Claim ID: C-Rt2
- Status: checked
- Holds On (Terms): the pair type `Rt2` of two integers, addition, multiplication by the rule for `a + b√2`, conjugation, and the integer comparison `rt2pos`
- Lean Symbol: `OmegaCodexSheet.quadratic_readout_conserves`
- Obstructed Inference / Countermodel: `sqrt2_squares_to_two` checks `⟨0, 1⟩ * ⟨0, 1⟩ = ⟨2, 0⟩`. `quartic_rival_not_conserved` records `3*3 + 4*4 = 25`, `3^4 + 4^4 = 337`, and `337 * 10000 ≠ 9608 * 625`. `conjugate_state_divergence` records the numerators on `c1` and `c2` and the midpoint gap `6*6 ≠ 2*34`. `conjugate_readout_reverses_order` records a positive pair whose conjugate readout and midpoint reverse the declared order. `gConj_mul` keeps multiplication. `gMid_not_multiplicative` fails it at `⟨1, 1⟩`. `no_integer_scalar_squares_to_two` says no integer `s` satisfies `s*s = 2`. `shared_part_has_no_integer_normalizer` says no integer `s` satisfies `s*s*2 = 1`. The conservation identity is checked from the expansions in this file. The 625-pair grid and the gram pairing stay in `Bridge.lean`

### C-Descent

- Claim ID: C-Descent
- Status: checked
- Holds On (Terms): a report map and a readout map on one carrier; for the fixtures, remainders on `Fin N`
- Lean Symbol: `OmegaCodexSheet.fixture_twelve_four_three`
- Obstructed Inference / Countermodel: `Descends` says equal reports yield equal readouts. That shape matches the quotient decoder and `GenesisExamples.Difference.no_decoder`. The checked content added here is the remainder fixtures. `fixture_twelve_four_two` says readout mod 2 descends along report mod 4 on `Fin 12`. `fixture_twelve_four_three` says `0` and `4` agree mod 4, disagree mod 3, and descent fails. `mod_descends_without_dvd_N` says readout mod 3 descends along report mod 4 on `Fin 4`, while `3` does not divide `4`. Cyclic compression existence stays in `ReadoutDescent.lean`

### C-Price

- Claim ID: C-Price
- Status: checked
- Holds On (Terms): natural numbers `n`, `m`, and `c`, with `rounds n m = n * m - 1`
- Lean Symbol: `OmegaCodexSheet.price_arith`
- Obstructed Inference / Countermodel: `price_arith` is `a + (a - 1) * (a * (1 + c)) ≤ a * (a * (1 + c))`. `price_written` places `lookupBudget` on the left of that inequality. `rounds_two_three` checks `rounds 2 3 = 5` and `5 < 6`. This is a written bound on those expressions. `decideSame`, the relation tables, and `price_rounds` stay in `Presentation.lean`. The bound supplies no comparison class in which `n * m` would be a minimum

### C-OmegaOpen

- Claim ID: C-OmegaOpen
- Status: open
- Holds On (Terms): `Staging`, `Presentation`, and number families other than the remainder fixtures above
- Lean Symbol: none
- Obstructed Inference / Countermodel: the rewrite normaliser, the behavioral quotient, `decideSame`, and cyclic `Compression` existence stay in the source, including `compression_exists_iff`, `compression_exists_iff_general`, `fixture_six_four_none`, and `fixture_four_four_three`. Capacity conservation on `Staging`, the gram pairing, the 625-pair grid, the counting-account correlators, and `rational_chsh_example_scaled` stay in the source. Other number families stay open under OWE-10200. No minimum theorem and no carrying theorem is imported from this tree

## Grok pass inventories

<a id="grok-pass-inventories"></a>

The notes dated 2026-12-05 under `documentation/grok_passes/` are inventories. They are not claim cards. This folder did not re-elaborate `WdpBatch6.lean`, `FiniteDistinction.lean`, or `EmpiricalModel.lean`. C-G14 and C-Ceiling already separate `coveringInequality` from `refusedCeilingN100`. The slice note's ceiling sentence was not re-checked here. `distinct_results_can_count_as_nothing` keeps symmetry and transitivity. The transitivity drop named `fixed_input_zero_can_separate_alternatives` was not re-elaborated. `history_report_criterion` and `policy_terminal_separates` stay out: opened census receipts name `Classical.choice` on those declarations, and this pass did not reprint axioms.

### C-OrientSplit

- Claim ID: C-OrientSplit
- Status: open
- Holds On (Terms): the four signs `(1, 1, -1, 1)` and two orientations of that list, as recorded on the inventory row E-08
- Lean Symbol: none
- Obstructed Inference / Countermodel: the inventory records one orientation as `0` and the other as `4`, against bound `2`. That split is not `g21` on `(1, 1, 1, -1)`. This folder did not re-check the frozen row. The weighted classical bound and the PR-box mass bounds stay outside this file

### C-RationalSplit

- Claim ID: C-RationalSplit
- Status: open
- Holds On (Terms): five recorded objects that use the numeral `14/5`, kept as separate records
- Lean Symbol: none
- Obstructed Inference / Countermodel: the Q2 correlators `(3/5, 3/5, 4/5, -4/5)`, the constant-loss `isotropic` score, the source monograph §19.11 correlators `(4/5, 4/5, 4/5, -2/5)`, the cleared comparisons in C-G22, and the Wigner tuple `[3/5, 4/5, 4/5, -3/5]` are not one object. C-G22 keeps `196 < 200` and the pair `(14, 10)`. The other four records were not checked in this folder. Equal values of that sum do not identify the five records. Tsirelson attainment and Born uniqueness stay open

An archive note that says "68 … 0 Remaining" and "151 … 0 Remaining" is one scoped census. Those words do not close O01–O05. They are not a live count of 63 derived rows and 88 owed rows. A replay whose recorded terminal is `open` does not discharge OWE-4264. The fifteen partial seeds stay partial. The only-if reading of DER-9304 stays open. The programme route `PGW-WDP-BRIDGE-ONGOING-TO-WINDOW` stays a gap on the inventory. Q1–Q5 stay unanswered. After this extract, `documentation/grok_passes/` is removed.

## Where the 22 Markdown sources went

The tree holds these Markdown files in the four source folders, plus the previous `cosmos/cosmos.md`. The prompt's count of 23 is one higher than this listing. No file from the listing is dropped without a row.

| Source | Disposition |
| --- | --- |
| `glm/jeremys_insanity.md` | Merged into the subset-schedule claims and D1–D16 |
| `glm/jeremys_insanity_cot_incomplete.md` | Kept as an incomplete v1 testimony. It is not a second canon and not a checked proof |
| `genesis_original/01_review_mark_and_reader.md` | Merged into C-OWE05 and C-P01 |
| `genesis_original/02_review_finite_completion.md` | Merged into C-P02 |
| `genesis_original/03_review_glyph_growth.md` | Merged into C-P03 and §6 item 2 |
| `genesis_original/04_review_read_and_update.md` | Merged into C-P04 |
| `genesis_original/05_review_who_answered.md` | Merged into C-P05 |
| `genesis_original/06_review_woland_receipt.md` | Merged into C-P06 |
| `genesis_original/07_review_mub_and_frozen.md` | Merged into C-P07 and C-P08 |
| `genesis_original/08_review_atlas.md` | Custody note. The reading-set path it names is historical. This file does not retarget that review |
| `genesis_original/09_review_authorization_records_reading_u0.md` | Merged as an open fence. `authorization_reduction.md` and `u0_record_carrier.md` stay open |
| `genesis_original/10_review_findings_and_chain_arbitration.md` | Merged into C-Postnikov, C-OWE05, and the four-pillar separation |
| `genesis_original/jeremys_insanity.md` | Merged into the certified-stage claims and §6 |
| `gemini/CHANGELOG.md` | Editorial history. No finite witness beyond the claims above |
| `gemini/compression_result.md` | Merged into C-mssn. Compression of the four zeta targets is not achieved |
| `gemini/debate_record.md` | Testimony of a debate. It does not add a checked theorem |
| `gemini/mssn_reading.md` | Killed as a core identification. See C-mssn and D12 |
| `gemini/jeremys_insanity.md` | Merged with the genesis monograph. Later gemini-only developments (`lookahead_beats_greedy_tie`, certified-stage cap 4, cohomology of the 3-cycle, open-policy witness blindness) are merged by family into C-Cost, C-Capacity, C-Triangle, and C-OWE05, and are not re-elaborated |
| `combined/BALLOT_RESOLUTION.md` | Kept as the D1–D16 and §6 tables in this file |
| `combined/combined_spec.md` | Kept as the kill list for the choice-bearing bounds and as the scope fence |
| `combined/README.md` | Merged into this hygiene section |
| `cosmos/cosmos.md` (previous) | Replaced by this monograph. Its G01–G22 witnesses and the G39 kill are the claims above |
| `atlas/archive/000_genesis/README.md` | Kept as the reading order at the start of the ANA-000 section |
| `atlas/archive/000_genesis/ANA-000_QA.md` | Kept as the ANA-000 questions, including Q1 and Q3 |
| `atlas/archive/000_genesis/SN_MSSN_QA.md` | Kept as the S(n) and MSS-N questions, including Q2, Q4, and Q5 |
| `0_jeremys_insanity/ASI/` | Essays kept as testimony under C-Fuel. `OpenTerms.lean` is copied into this folder and elaborated |
| `authorization_incompleteness/` | Toy split, positive receipt, and the 2026-11-13 replay record kept under C-Auth. Hash mismatches stay open. Mathlib and Rice arguments are not copied |
| `fm/lean/AnomalonCosmos/Authorization/` | `AuthorizationCore.lean` in this folder. The cited path `fm/lean/Authorization/AuthIncompleteness/Core.lean` was already absent |
| `code/rust/auth_incompleteness/` | Executable packet crate at `_archive/auth_incompleteness_crate`. Cargo refused a member above `code/rust`, so the member line was removed. From that archived manifest, 8 carrier tests and 24 replay tests passed. The governance hook printed a skip, not a pass. The stored replay script was not re-run, and its three hash mismatches stay open |
| `experiments/myasi/` | Probe limits under C-Myasi. `ReportMinimum.lean` is copied and elaborated. `NewEvidence.lean` stays archived because `total_decoder_iff` uses `Classical.choice` |
| `experiments/myasi/reports/glyphs.md` | Costs (a), (b), and (c), and the class-relative third symbol, under C-Glyph |
| `experiments/0_u0_u1_genesis_results/_archive/education_000_u0_eschaton/` | Twelve-lesson door under C-School. Archived reading, not source files in this folder. Lesson 6 remains the grip question already in ANA-000 |
| `education/004_u1_genesis/` | Toy index under C-School. Toy 11's stage label is not a definition of `S(n)` |
| `0_jeremys_insanity/cosmos/genesis_math/` | Sheet composed as C-Collapse through C-TwoSwap, with C-AudioOpen left open. The four packet files are this directory. Root `GenesisExamples.lean` is the elaborated copy. Transcripts stay in `_archive/audio_transcripts/` |

Those rows now live under `experiments/0_u0_u1_genesis_results/_archive/` as `ASI`, `authorization_incompleteness`, `AnomalonCosmos_Authorization`, `auth_incompleteness_crate`, `myasi` (with `reports/glyphs.md` inside it), and `education_000_u0_eschaton`. The U1 teaching tree `education_004_u1_genesis` now lives at `atlas/papers/000_anomalon_cosmos/ANA-003-GEN/education`. Prompts 01–08 stay in the collection. Their bytes were not rewritten. `source_catalog.yaml` was not rewritten.

`fm/lean/Math/OmegaCodex/` stays on disk. `OmegaCodexSheet.lean` in this folder is the Init-only excerpt under C-BitClause, C-Rt2, C-Descent, and C-Price, with C-OmegaOpen left open. The Math lake project was not built.

`chain.py`, `test_chain.py`, `open_owe05.py`, and `test_open_owe05.py` are in commit `4385a09`. Commit `28c611b42e` deleted them. They were present before that deletion. The finite checks ported from those files are `verifiedPairSplit`, `occurrenceFromBytes`, `freeOrbitVerdicts`, `reciprocalPairResolves`, `orderReversalAgrees`, `samePartyBlocked`, `missingFieldsBlocked`, and `mismatchedOccasionBlocked`. `combined.py` imported `chain.py` and `open_owe05.py`. `cosmos.py` witnesses that were not already checked are `refusedCeilingN100`, `g39RecordsDisagree`, and `g39CodeFiveDistinct`. Ported from Python into Lean, and named above, are also `cochainD1D0Zero`, `pow2OneLtThree`, `glm_unbounded_list_violates_genesis_hasCapacity`, `glm_lift_allows_off_image_fabrication`, `frugalBacklogLedger`, and `greedyBacklogLedger`. Merged into that schedule family and not copied as separate theorems are GLM `U_grows`, `lift_grows_debt`, `backlog_delta_general`, `frugal_delta`, and `greedy_delta`. `verify_gemini_receipt.py`, `source_inventory.json`, `solver_run.json`, `genesis_obstruction_dag.json`, and `verification_receipt.json` are catalogs and tapes. They are not finite mathematical witnesses.

These theorems from `genesis_original/jeremys_insanity.lean` at `4385a09` are merged by name and are not re-elaborated. `no_static_next_predictor` and `no_static_next_need_decoder` say a map of the current report does not recover the next report or the next need. `sender_view_k2_needs_three_tags` says no `SenderView → Bool` tag map meets the stated view law, while the identity on three tags does. That split is not the `Fin 3` edge coloring. `joint_adequate_while_each_observer_obstructed` says each of two observers has an obstruction and the joint family is adequate. `pairwise_coherent_triple_monodromy_fails` says three pairwise coherent translations on `Fin 3` fail the triple law. The merge of `cover_refinement_preserves_drift` does not replace that triple. `disturb_no_xor_recovery` says no reply tree of the stated disturbance system evaluates to pair xor. `know_without_certify_gap` says the stated verifier is not both sound and complete for the stated send map. `action_coupled_self_certification_blocked` says no bit certifies the coupled post-state of itself. `mirror_pooling_cannot_recover_handedness` says a decoder of the echoed bit does not recover the second component of every mirror state.

Killed as a Python port, and not identified with `cochainD1D0Zero`: the combined report's labels `X0` through `X4` for `(phi_1, gamma_2, branch)`, from `("7/1", "6/1", "ActiveClosureFailure")` through `("0/1", "0/1", "Exact")`. That rational progression was not re-executed.

## Claim hygiene

### What it supports

On the terms named in each claim, `cosmos.lean` checks the ground comparisons, the Bool separation, the two countermodels `diag_zero_failure_countermodel` and `non_transitive_blocks_quotient`, the report-collision block, the triangle coloring split, the covering example, the refused ceiling at 100, the integer CHSH sum 4, the pair separation of G22 from G23, the G06 sheet split, the G39 tuple split, the cochain composition on the six entries, the unit irreflexivity block, the lawful retract, the zero-cost unit-to-bool block, the unique minimal cost, the one-glyph capacity refusal, the unbounded-list bypass, the schedule floor and `U_min_frugal`, the diagonal missed list, the off-image schedule retract, and the three fences `postnikovPi0Split`, `snCarrierNeBaseCard`, and `mssnSymmetryMissesHalf`. `AuthorizationCore.lean` checks the Bool split and the positive toy receipt. `OpenTerms.lean` checks the finite-fuel obstruction. `QuotientReport.lean` checks the quotient decoder. `ReportMinimum.lean` checks faithfulness against proper colouring and the 5-cycle width 3. `GlyphCapacity.lean` checks the two binary capacities and the two F5 integer comparisons. `GenesisExamples.lean` checks the audio-sheet separations: empty-test collapse, local refusal, the factored-run block, the `D2`/`S2` split, the triangle face, the integer boundary square, the address example, and the two-swap cost gap. `OmegaCodexSheet.lean` checks the bit clause, the `Rt2` readout identities, the `Fin 12` remainder obstruction, and the written price inequality. `cosmos_checks.py` recomputes the fuel tuple, the toy authorizers, the sample demand count, those integers, the Euler sums `(-2, 2, 1)`, the edge costs `3` and `4`, one strict budget sample, the bit-clause square-sum 8 and signed sum 4, the pair `25` and `337`, and `rounds 2 3 = 5`.

### What it does not support

It does not define `S(n)`. It does not choose a global MSS-N index. It does not assign ANA-001. It does not discharge OWE-05 or the other nine open files under `02_genesis_original_open`. It does not check the four zeta target names. It does not import the weighted CHSH bound or the PR-box mass bounds. It does not treat a Receipt as standing. The receipt counts 13 and 4 are the lengths computed from the ported 16-row fixture. It does not treat the prompt-07 counts 4 and 1 as a recomputed archive. It does not equate `Universe.S`, `carrierCardPrefix`, `g39Prose`, or `g39Code`. It does not supply an occurrence for `<>`. It does not answer Q1, Q2, Q3, Q4, or Q5. Chapter 1–3 declarations stay in `atlas/papers/000_genesis/lean4/GenesisAtlas`. It does not collapse the five counts into alphabet capacity. It does not copy `total_decoder_iff`. It does not re-run the 2026-11-13 packet. It does not repair the three recorded hash mismatches. It does not land the Myasi probe. It does not turn the school toys into checks. It does not supply a minimum theorem for the audio-sheet costs. It does not check the F1 choice-cost statement. It does not check the general carrying criterion. It does not turn the source-reported dimension ladder into a theorem. It does not identify the bit clause with C-G21, with the weighted classical bound, or with the PR-box mass bounds. It does not import `decideSame`, cyclic compression existence, `Staging` capacity, the gram pairing, the 625-pair grid, or `rational_chsh_example_scaled`. It does not discharge OWE-10200. It does not build the Math lake project. It does not identify the sign list `(1, 1, -1, 1)` with C-G21. It does not treat the five records that use the numeral `14/5` as one object. It does not read an archive count of 151, or the words "0 Remaining," as closure of O01–O05. It does not discharge OWE-4264. It does not re-elaborate the covering bound in `WdpBatch6.lean`.

### Narrowest defensible claim

The Lean files in this folder are an Init-only record of these finite separations and fences, elaborated with no `sorry`, no `Classical.choice`, and no custom axiom. Printed kernel tokens on the new files are `propext` and `Quot.sound` only, and several theorems print an empty axiom list. The monograph is the ballot, the eight prompt distinctions, the ANA-000 and S(n)/MSS-N reading set, the authorization toy, the finite-fuel interface, the glyph-capacity counts, the school door, the audio-sheet finite models, the OmegaCodex excerpt, the two open grok-pass fences, and the kill list for the identifications the sources refused.

### Next test needed

Re-elaborate each Lean file in this folder with `lean -DwarningAsError=true` on `leanprover/lean4:v4.33.0` after any edit, and keep the `#print axioms` census free of `sorryAx`, `Classical.choice`, and any custom axiom. This pass did that twice for `AuthorizationCore.lean`, `OpenTerms.lean`, `QuotientReport.lean`, `ReportMinimum.lean`, and `GlyphCapacity.lean`. `cosmos.lean` was not edited. After the archive move, the provenance comments in `AuthorizationCore.lean`, `OpenTerms.lean`, and `ReportMinimum.lean` were retargeted, and those three files were elaborated once more with warnings as errors. The PDF was rebuilt after this Rust correction, and again after the audio sheet was composed into this file. `GenesisExamples.lean` was elaborated once in this folder with warnings as errors. `OmegaCodexSheet.lean` was elaborated once on the same toolchain with warnings as errors. Its printed kernel tokens are `propext` and `Quot.sound`. Several `decide` theorems print an empty axiom list. That census has no `sorryAx`, no `Classical.choice`, and no custom axiom. Cargo refused a member path above `code/rust`, so the member line was removed from `code/rust/Cargo.toml`. `cargo metadata --offline --no-deps` on that workspace exited 0. `cargo test --offline` on `_archive/auth_incompleteness_crate/Cargo.toml` exited 0: 8 carrier tests and 24 replay tests passed. The governance hook printed a skip, not a pass: `support_exceptions.path` expected a single top-level `lean4/*.lean` module for `finite_proof_example`. The stored replay script was not re-run. It still invokes `cargo run -p tfqm_auth_incompleteness`, and the three recorded hash mismatches stay open. A later pass may re-run that script from the archived manifest, and may re-elaborate one merged family at a time, starting from `fin_pigeonhole` or from `cover_refinement_preserves_drift`, on a stated term list. That pass is not this file.
