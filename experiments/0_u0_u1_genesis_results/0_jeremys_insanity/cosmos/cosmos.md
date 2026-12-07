# Cosmos

AuthorityEffect: None.

This monograph is the consolidated reading of the Markdown sources under `glm/`, `genesis_original/`, `gemini/`, and `combined/`, together with the retained questions from `01_mark-and-reader` through `08_frozen-genesis`. The checked statements live in `cosmos.lean`. A result has force only on terms. The link that supplies terms is `supplies_terms`. The list on a claim is `holds_on`. A Receipt is the record of what was checked against those terms. Kernel declarations are not terms. `S(n)` is not defined in this file. A global MSS-N index is not chosen. ANA-001 is not assigned.

The folders `01_mark-and-reader` through `08_frozen-genesis` stay on disk. This file copies their distinctions. It does not replace their `prompt.md` bytes.

## How to read a claim

Each claim uses five fields.

- Claim ID
- Status
- Holds On (Terms)
- Lean Symbol
- Obstructed Inference / Countermodel

Status is one of `checked`, `open`, `killed`, or `merged`. `checked` means the named Lean symbol elaborates in `cosmos.lean` on Lean 4.33.0. `open` means the parties have not supplied the missing terms. `killed` means the named inference is refused by a checked countermodel or by an explicit fence. `merged` means a longer source development is accounted for by a smaller checked symbol, and the longer proof is not re-elaborated.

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

### 04_read-and-update

- Claim ID: C-P04
- Status: checked as a separation
- Holds On (Terms): DER-11, an old image, and a point that returns `NON_DESCENT`
- Lean Symbol: `twoKeepOrders`
- Obstructed Inference / Countermodel: the lists `[0, 1]` and `[1, 0]` differ, so two filing orders are not one record. `NON_DESCENT` is `none`. `LawfulLift.retract_off_image_none` is the update that does not invent an old expression off the image. A memory that retries a refused form is not the same as a refusal that was recorded. A leftover is not an assertion. `update_at_z.md` stays open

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

`chain.py`, `test_chain.py`, `open_owe05.py`, and `test_open_owe05.py` are in commit `4385a09`. Commit `28c611b42e` deleted them. They were present before that deletion. The finite checks ported from those files are `verifiedPairSplit`, `occurrenceFromBytes`, `freeOrbitVerdicts`, `reciprocalPairResolves`, `orderReversalAgrees`, `samePartyBlocked`, `missingFieldsBlocked`, and `mismatchedOccasionBlocked`. `combined.py` imported `chain.py` and `open_owe05.py`. `cosmos.py` witnesses that were not already checked are `refusedCeilingN100`, `g39RecordsDisagree`, and `g39CodeFiveDistinct`. Ported from Python into Lean, and named above, are also `cochainD1D0Zero`, `pow2OneLtThree`, `glm_unbounded_list_violates_genesis_hasCapacity`, `glm_lift_allows_off_image_fabrication`, `frugalBacklogLedger`, and `greedyBacklogLedger`. Merged into that schedule family and not copied as separate theorems are GLM `U_grows`, `lift_grows_debt`, `backlog_delta_general`, `frugal_delta`, and `greedy_delta`. `verify_gemini_receipt.py`, `source_inventory.json`, `solver_run.json`, `genesis_obstruction_dag.json`, and `verification_receipt.json` are catalogs and tapes. They are not finite mathematical witnesses.

These theorems from `genesis_original/jeremys_insanity.lean` at `4385a09` are merged by name and are not re-elaborated. `no_static_next_predictor` and `no_static_next_need_decoder` say a map of the current report does not recover the next report or the next need. `sender_view_k2_needs_three_tags` says no `SenderView → Bool` tag map meets the stated view law, while the identity on three tags does. That split is not the `Fin 3` edge coloring. `joint_adequate_while_each_observer_obstructed` says each of two observers has an obstruction and the joint family is adequate. `pairwise_coherent_triple_monodromy_fails` says three pairwise coherent translations on `Fin 3` fail the triple law. The merge of `cover_refinement_preserves_drift` does not replace that triple. `disturb_no_xor_recovery` says no reply tree of the stated disturbance system evaluates to pair xor. `know_without_certify_gap` says the stated verifier is not both sound and complete for the stated send map. `action_coupled_self_certification_blocked` says no bit certifies the coupled post-state of itself. `mirror_pooling_cannot_recover_handedness` says a decoder of the echoed bit does not recover the second component of every mirror state.

Killed as a Python port, and not identified with `cochainD1D0Zero`: the combined report's labels `X0` through `X4` for `(phi_1, gamma_2, branch)`, from `("7/1", "6/1", "ActiveClosureFailure")` through `("0/1", "0/1", "Exact")`. That rational progression was not re-executed.

## Claim hygiene

### What it supports

On the terms named in each claim, `cosmos.lean` checks the ground comparisons, the Bool separation, the two countermodels `diag_zero_failure_countermodel` and `non_transitive_blocks_quotient`, the report-collision block, the triangle coloring split, the covering example, the refused ceiling at 100, the integer CHSH sum 4, the pair separation of G22 from G23, the G06 sheet split, the G39 tuple split, the cochain composition on the six entries, the unit irreflexivity block, the lawful retract, the zero-cost unit-to-bool block, the unique minimal cost, the one-glyph capacity refusal, the unbounded-list bypass, the schedule floor and `U_min_frugal`, the diagonal missed list, the off-image schedule retract, and the three fences `postnikovPi0Split`, `snCarrierNeBaseCard`, and `mssnSymmetryMissesHalf`.

### What it does not support

It does not define `S(n)`. It does not choose a global MSS-N index. It does not assign ANA-001. It does not discharge OWE-05 or the other nine open files under `02_genesis_original_open`. It does not check the four zeta target names. It does not import the weighted CHSH bound or the PR-box mass bounds. It does not treat a Receipt as standing. The receipt counts 13 and 4 are the lengths computed from the ported 16-row fixture. It does not treat the prompt-07 counts 4 and 1 as a recomputed archive. It does not equate `Universe.S`, `carrierCardPrefix`, `g39Prose`, or `g39Code`. It does not supply an occurrence for `<>`.

### Narrowest defensible claim

The shipped Lean file is an Init-only record of these finite separations and fences, elaborated with no `sorry`, no `Classical.choice`, and no custom axiom. The monograph is the ballot, the eight prompt distinctions, and the kill list for the identifications the sources refused.

### Next test needed

Re-elaborate `cosmos.lean` with `lean -DwarningAsError=true` on `leanprover/lean4:v4.33.0` after any edit, and keep the `#print axioms` census free of `sorryAx`, `Classical.choice`, and any custom axiom. A later pass may re-elaborate one merged family at a time, starting from `fin_pigeonhole` or from `cover_refinement_preserves_drift`, on a stated term list. That pass is not this file.
