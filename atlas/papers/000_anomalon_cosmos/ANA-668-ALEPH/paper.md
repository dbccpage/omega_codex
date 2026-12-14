---
title: "ANA-668-ALEPH"
author: "Jeremy H. Carroll"
version: "v0.0.0.2"
authority_effect: "None"
---

# ANA-668-ALEPH

**AuthorityEffect:** None.  
**Status:** Draft (`v0.0.0.2`). The Lean layer is surveyed and the first theorems are stated from opened declarations. This pass did not run `lake build`.

**Survey revision:** `42607a7a8c6c53acd568642aa23d3c509e53c6df` on `chore/atlas-ana-666-668-and-cleanup`.

**Claim ledger:** [paper_claim_ledger.md](paper_claim_ledger.md).  
**Change log:** [paper_change_log.md](paper_change_log.md).  
**Development record:** [docs/](docs/).  
**Library:** [`fm/lean/Aleph`](../../../../fm/lean/Aleph/README.md).  
**Alignment register for ANA-000 through ANA-003:** [CANONICAL_ALEPH_ALIGNMENT.md](../CANONICAL_ALEPH_ALIGNMENT.md).

Aleph, in this paper, is the Lean layer. The reusable mathematics for the cosmos papers lives in `fm/lean/Aleph`, and the aggregate import is `fm/lean/Aleph.lean`. This manuscript explains that layer. It does not own a second cosmos. Reading order is not a proof dependency. The earlier papers remain the accounts of their own bands: [cosmos index](../README.md).

Under that Lean layer sit normal forms and intermediate representations. Both have a first seat on disk, and both are unfinished. `fm/lean/Aleph.lean` does not import `fm/lean/NormalForms`. `fm/lean/NormalForms/NormalFormsCore.lean` imports `Aleph.«0.0.0.0.4.Refinement»` and states list-extremum facts with `Aleph.Obstruction.O`. The IR seat is [ANA-667-ALEPH-IR](../ANA-667-ALEPH-IR/paper.md), the Python package `fm/aleph_ir`, and the Rust package `src/aleph/ir`. Further normal-form layers and further IR layers are still part of the stack under Lean. A theorem proved in one of those seats is a theorem of that seat.

## 1. How this draft was checked

The check is a source reading at the survey revision.

- `_aleph_tree.json` was opened. Its schema is `aleph_address_tree_v1`. Its counts are 733 address files, 718 address nodes, 15 shared addresses, 15 named root modules, and 29 discovery redirects.
- A directory walk found 748 Lean files directly under `fm/lean/Aleph` and 133 Lean files in subfolders: `AlephExternal` 99, `Discovery` 29, `Woland` 4, `Education` 1. The 748 flat files are the 733 addressed files plus the 15 named root modules, so the address tree matches the flat filenames.
- A line scan counted 14495 lines in the flat files, and 1861 lines in the nested files, whose first token is `theorem`.
- The word `sorry` occurs 11 times in the flat files. Each occurrence sits in a comment that records an absence. Four comment lines begin with the word `axiom`. The scan found no `axiom` declaration. This is not a printed axiom footprint and not a Lake replay.
- `Education/aleph_dag.json` was loaded and not regenerated. Schema `aleph_dag_v1`, `derived_from` `anomalon_cosmos_dag_v2`. The stored summary says 783 files, 15300 theorems, 8205 defs, 0 `sorry`, 0 custom axioms, 1503 formal internal import edges, 207 external import edges, 1008 section edges, 0 unresolved imports, and 657 files in the aggregate closure. The eight stored rung rows sum to 782 files and to 15300 theorems. This pass does not treat that matrix as a partition of the 881 Lean files now on disk.

`Education/build_aleph_dag.py --check` was not run. The republication gate was not run.

## 2. Terms

A result has force on terms: what must hold between the parties for it to count. The cosmos index uses `Terms`, `holds_on`, `supplies_terms`, and a `Receipt` for what was checked. The library does not have one structure that covers every module. Opened examples include `Aleph.SeparatingLessons.Terms` in `0.3.0.0.0.SeparatingLessons.lean`, whose field `separates` is the term the lesson holds on, and further `Terms` structures in `0.3.1.0.0.MemoryRecall`, `0.3.2.0.0.MemoryConflict`, `0.3.2.3.0.JointReports`, and `0.2.5.0.0.BypassContact`. Each one has its own parameters.

In the moved notes, admission remains the Woland availability event. It is not a synonym for these terms. The criterion order `le` in the uncompiled criterion transcript is a third thing.

`Aleph.Teaching` in `0.0.0.0.6.TeachingInterface.lean` is one comparison and one sameness. The library README records that it does not replace `Aleph.Obstruction.O` or `RelWitness`.

## 3. The address map

Active modules are flat. A dotted stem is one import component, as in `import Aleph.«0.0.0.0.4.Refinement»`. The filename prefix is the reading address. The second component selects a display rung. The tree records this map.

| Second component | Display rung |
| --- | --- |
| 0 | R0 |
| 1 | R1 |
| 2 | R4 |
| 3 | R2 |
| 4 | R5 |
| 5 | R3 |
| 6 | R6 |
| 7 | R4 |
| 8 | R7 |
| 9 | R7 |

Components 2 and 7 share the display id R4. Components 8 and 9 share R7. A rung id is a reading bucket. It is not a dependence proof.

Filename census of the flat modules, by that second component:

| Second | Rung id | Flat files | `theorem` lines |
| --- | --- | ---: | ---: |
| 0 | R0 | 50 | 974 |
| 1 | R1 | 233 | 5655 |
| 2 | R4 | 141 | 2213 |
| 3 | R2 | 43 | 691 |
| 4 | R5 | 199 | 3377 |
| 5 | R3 | 2 | 22 |
| 6 | R6 | 14 | 331 |
| 7 | R4 | 5 | 96 |
| 8 | R7 | 43 | 903 |
| 9 | R7 | 3 | 4 |
| named | — | 15 | 229 |

Stored display names and stored counts from `aleph_dag.json`, left as stored:

| Rung | Stored name | Stored files | Stored theorems |
| --- | --- | ---: | ---: |
| R0 | No-Thing-Ness `<>` and Pre-Genesis | 97 | 1077 |
| R1 | S(n) arithmetic and capacity | 233 | 6079 |
| R2 | MSS-N and obstruction pressure | 43 | 701 |
| R3 | Genesis realization and warrants | 2 | 23 |
| R4 | Witnessed difference | 146 | 2387 |
| R5 | Local-to-global gluing | 201 | 3787 |
| R6 | Cognitive operations | 14 | 331 |
| R7 | Cosmos ladder and kernel | 46 | 915 |

Discovery files are redirects. The tree records 29 of them, and the directory walk found 29 Lean files under `Discovery`, including `Discovery/Cogops` and `Discovery/Pfp`. A redirect imports the numbered owner. It is not a second address node. Fifteen addresses are shared by more than one flat file; the tree lists those files on one leaf.

The named root modules include the `Research*` development, `LggrVIII`, and `WorldLGGRWitness`. The library README states that those modules keep their own assumptions and that their names do not say the results follow from the starting modules alone. The aggregate imports them.

## 4. Theorems opened in this pass

Each claim below uses the five fields of an active claim. Status names in the ledger mean: `OPENED` for a declaration whose text was read and not re-elaborated; `PAPER_READING` for a consequence read off a definition in this manuscript; `LOWER_LAYER` for a declaration outside the Aleph aggregate; `NOTE` for the moved development record; `OPEN` for a row the alignment register already leaves open.

### ALEPH-C01. The Lean layer and the seats under it

1. **Statement.** The Lean layer accounted for here is `fm/lean/Aleph` with aggregate `fm/lean/Aleph.lean`. Normal forms have a first Lean seat at `fm/lean/NormalForms`. IR has a first seat in ANA-667, `fm/aleph_ir`, and `src/aleph/ir`. Further normal-form layers and further IR layers remain to be built under this Lean layer.
2. **Holds On (Terms).** The survey revision, the import line of `NormalFormsCore.lean`, and the absence of a `NormalForms` import in `Aleph.lean`, as checked by search in this pass.
3. **Discharges / Extends.** Replaces the v0.0.0.1 sentence that the package supported no mathematical claim.
4. **Counterexamples / Excluded Scope.** `countermodel:` ANA-667 still records the λ=0 claim that a scorer always minimizes at the quotient as conjectured in that paper. `obstructs:` reading a conjecture of ANA-667, or a theorem of `NormalForms`, as a theorem of the Aleph aggregate.
5. **Lean / Rust / Receipt Pointers.** Paths above. No Lake receipt. No Cargo receipt in this pass.

### ALEPH-C02. The mark and the empty carrier

1. **Statement.** `Aleph.Mark.Presentation` is `Unit`. `Aleph.EmptyCarrier.Presentation` is `Empty`. `presentation_not_empty_carrier` says the two types differ. `no_two_cases` says the mark token does not supply two distinct cases. `no_witness` says the empty carrier supplies no related pair.
2. **Holds On (Terms).** The two presentation types as declared in `0.0.0.0.0.Mark.lean`.
3. **Discharges / Extends.** The alignment register's distinction between mark `Unit` and empty carrier `Empty`.
4. **Counterexamples / Excluded Scope.** `countermodel:` the empty carrier has a report into `Unit` refused by `no_report_in_empty_expr`, because the required map `Unit → Empty` is missing. `obstructs:` treating the inhabited mark and the empty carrier as interchangeable generators of later carriers.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.0.0.0.0.Mark.lean`, `no_two_cases` at the opened declaration, `presentation_not_empty_carrier` immediately after it. No Lake replay.

### ALEPH-C03. An obstruction blocks a decoder

1. **Statement.** For a report `pi : X → R` and a demand `need : X → Q`, `O pi need a b` is `pi a = pi b` and `need a ≠ need b`. `Factors pi need` is a map `d : R → Q` with `d (pi a) = need a` for every source element `a`. `O_blocks_factors` says a witnessed `O` pair rules out `Factors` for that same report and demand. `O_irrefl` and `O_symm` are the two equational laws of that pair.
2. **Holds On (Terms).** The supplied report and the supplied demand, as the module header states.
3. **Discharges / Extends.** The teaching pattern "equal report, unequal need."
4. **Counterexamples / Excluded Scope.** `countermodel:` `subsingleton_source_no_obstruction` refuses an `O` pair on a subsingleton source, and the module header says that refusal does not use the equal-report conjunct. The empty source has no `O` pair and still has no `Factors` witness, because the decoder would be a map into `Empty`. `directed_not_obstruction_relation` keeps a witnessed irreflexive pair that is not the `O` relation of any report and demand. `obstructs:` passing from "there is no `O` pair" to "a decoder exists," and passing from an arbitrary irreflexive witness to `O`.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`: `O` at the abbrev, `Factors` at its abbrev, `O_blocks_factors` at the opened theorem. `Cert` stores the report, the demand, and the pair. `ExistsPair` is only the proposition that a pair exists. The header says no declaration builds a `Cert` from `ExistsPair`.

### ALEPH-C04. Fiber constancy decodes on realized reports

1. **Statement.** `realized_fiber_decode_iff` says a demand factors through the quotient of source elements identified by `pi` if and only if `pi a = pi b` implies `need a = need b`. The decoder in that statement has type `RealizedReportFiber pi → Q`. `Factors` asks for a map `R → Q`.
2. **Holds On (Terms).** The report kernel whose relation is `pi a = pi b`, and the positive fiber-constancy hypothesis.
3. **Discharges / Extends.** ALEPH-C03. The positive half is `demand_descends_to_realized_fibers`, by `Quotient.lift`.
4. **Counterexamples / Excluded Scope.** `countermodel:` a value of `R` that is not `pi a` for any `a` is outside that quotient, so fiber constancy does not choose it. A paper reading of the definition, not a named library theorem: absence of an `O` pair is `pi a = pi b → ¬¬ (need a = need b)`. The biconditional that was opened uses the positive implication. `obstructs:` promoting fiber constancy to a total decoder on all of `R`, and promoting the double-negation reading to a compiled theorem.
5. **Lean / Rust / Receipt Pointers.** Same file, `demand_descends_to_realized_fibers` and `realized_fiber_decode_iff`. No Lake replay.

### ALEPH-C05. The joint report separates what it retains

1. **Statement.** `Joint pi need` sends `a` to `(pi a, need a)`. `joint_adequate` gives a decoder for `pi` and a decoder for `need` through that pair, namely the two projections. `joint_eq_iff` says agreement of the joint report is agreement of both coordinates. `joint_least` says that if another report `refined : X → R'` has decoders for both `pi` and `need`, then `refined` separates every source pair that `Joint` separates.
2. **Holds On (Terms).** The two equations `p (refined a) = pi a` and `d (refined a) = need a` for every source element. The module header says no cost order is used.
3. **Discharges / Extends.** ALEPH-C03 on the occasion example: `rho` separates `.alpha` from `.omega`, and `Factors rho keepCase`. The constant demand `sameToken` factors through the one-valued report `pi`.
4. **Counterexamples / Excluded Scope.** The file states that `joint_least` is the separation consequence and that the file defines no report-kernel preorder. The decoder equations constrain `p` and `d` on the image of `refined`. `joint_has_no_own_obstruction`, in the restriction module, says `Joint report need` has no `O` pair against that same `need`. `obstructs:` reading `joint_least` as an order-theoretic universal property, and reading a repeated copy of `need` as a new distinction against `need`.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.0.0.0.4.Refinement.lean`, theorems `joint_adequate`, `joint_eq_iff`, `joint_least`. Companion: `joint_has_no_own_obstruction` in `0.2.3.3.0.RestrictionTransport.lean`.

### ALEPH-C06. Minimum report width for one edge and for the five-cycle

1. **Statement.** `MinimumReportWidth edge width` says there is a faithful report into `Fin width`, and every faithful report into `Fin k` has `width ≤ k`. The task is the edge relation. The comparison class is maps into `Fin k`. The cost measure is `k`. `single_edge_minimum_two` says one undirected edge between distinct endpoints has minimum width 2. `c5_minimum_three` says the five-cycle `C5Edge` has minimum width 3, witnessed by `color3`.
2. **Holds On (Terms).** `Faithful` and `Proper` for the edge relation. `faithful_iff_proper` is stated under decidable equality on the report codomain. Distinct endpoints for the one-edge bound.
3. **Discharges / Extends.** The cosmos-provenance line for `0.2.1.3.0.FiniteReportWidth`: width 2 for one edge and width 3 for the five-cycle.
4. **Counterexamples / Excluded Scope.** `c5_width_lower_bound` is the lower bound from the five adjacencies. The width counts report labels in `Fin k`. `unaryC5Report` is a separate faithful report by lists of one glyph, and `unaryCode_injective` recovers the length. `obstructs:` reading the width as a glyph-alphabet size, or dropping the distinct-endpoint hypothesis from the one-edge bound.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.2.1.3.0.FiniteReportWidth.lean`: `MinimumReportWidth`, `single_edge_minimum_two`, `c5_minimum_three`. No Lake replay. The historical sentence that Lean 4.33.0 checked 130 public signatures of a former `Anomalon.lean` is the library README's record of an earlier run, and this pass did not repeat it.

### ALEPH-C07. Restriction transports an obstruction on the image

1. **Statement.** If `restrict : Y → X` commutes with both the report and the demand, then `O` for the maps on `X` at `restrict a`, `restrict b` is equivalent to `O` for the maps on `Y` at `a`, `b`.
2. **Holds On (Terms).** The two commutativity equations, for every `y : Y`.
3. **Discharges / Extends.** ALEPH-C03 along a supplied map.
4. **Counterexamples / Excluded Scope.** `countermodel:` `lower_obstruction_need_not_lift` gives a `Bool` report and demand with an `O` pair, a map from `Unit` that hits only `false`, and commutativity, while the obstruction on `Bool` is outside that image. `obstructs:` the inference that every obstruction on a larger carrier lifts along a commuting restriction. The module header says the statement is not a sheaf, a cochain, or an exhaustive search.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.2.3.3.0.RestrictionTransport.lean`, `obstruction_iff_on_image` and `lower_obstruction_need_not_lift`.

### ALEPH-C08. A bounded horizon blocks the first bit

1. **Statement.** For the Ch04 system `horizonSys T`, the report of all unit-action trajectories of length at most `d`, with `d ≤ T`, has an `O` certificate against the demand that reads the first component of the state. `bounded_report_blocks_decoder` says that report does not factor that demand. `next_depth_separates` says Ch04 supplies an adaptive strategy of depth `T + 1` that returns `false` on `(false, 0)` and `true` on `(true, 0)`.
2. **Holds On (Terms).** Ch04's deterministic system, the unit action, and the bound `d ≤ T`. The certificate pair is `(false, 0)` and `(true, 0)`.
3. **Discharges / Extends.** ALEPH-C03 for this report and this demand. The proof calls `cert_blocks`.
4. **Counterexamples / Excluded Scope.** The module header says these finite statements do not supply a sheaf, a repair-cost law, or an arithmetic or physical implementation. `obstructs:` extending the blocked decoder from depths `d ≤ T` to a claim at every depth.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.3.6.0.0.HorizonCertificates.lean`. The file imports `GenesisAtlas.Ch04_HorizonAndEndogenous`. This pass did not rebuild that import.

### ALEPH-C09. Exactness on one three-edge cycle is period zero

1. **Statement.** On the cycle `0 → 1 → 2 → 0`, with integer values on vertices and edges, `d0` is the edge difference and `period` is the sum of the three edge values. `period_comp_d0_zero` says every edge difference has period 0. `exact_iff_period_zero` says `IsExact g ↔ period g = 0` for these maps.
2. **Holds On (Terms).** The oriented edges, `d0`, `period`, and cochain equality, as the file header states.
3. **Discharges / Extends.** The library README's sentence that this file does not state an H¹ class.
4. **Counterexamples / Excluded Scope.** `countermodel:` the README records `nonzero_period_not_exact` for `twistedOneCochain`, a cochain of nonzero period that is not exact. `obstructs:` reading period zero on this one cycle as a cohomology class, or as exactness for a longer cycle. The moved note's argument that an oriented cycle of length `n ≥ 1` is exact exactly when its period is zero stays a note argument. Exactness past one cycle stays open there.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean`, `exact_iff_period_zero`. The note is [docs/aleph_developed.md](docs/aleph_developed.md) §10 and §14.

### ALEPH-C10. One deletion is an obstruction for the scalar maximum

1. **Statement.** In `NormalForms`, `extremum2Cochain` is `Joint` of `maxL` and one `eraseMax`. `scalar_max_fails_quotient_descent_witness_is_O` says `[10, 9]` and `[10, 2]` are an `O` pair for `maxL` and that one-deletion demand. `two_deletion_obstruction` says `[10, 9, 8]` and `[10, 9, 2]` are an `O` pair for the two-coordinate report and `twoDeletionDemand`. `two_deletion_misses_one_deletion_pair` says the two-deletion demand agrees on `[10, 9]` and `[10, 2]` while one deletion does not.
2. **Holds On (Terms).** The list functions `maxL` and `eraseMax` as used in those statements, and `Aleph.Obstruction.O`.
3. **Discharges / Extends.** ALEPH-C03 and ALEPH-C05 on these finite lists. This is the lower-layer seat using the Lean obstruction.
4. **Counterexamples / Excluded Scope.** The one-deletion pair and the two-deletion pair are different pairs. `obstructs:` using the two-deletion demand as a witness for the one-deletion collision. The same file also states relational normal-form tags and other repair laws. Those declarations were not reviewed in this pass, so they are not theorems of this section.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/NormalForms/NormalFormsCore.lean`, the four opened theorems from `extremum2Cochain_is_joint` through `two_deletion_misses_one_deletion_pair`. No Lake replay. This file is outside `fm/lean/Aleph.lean`.

## 5. Bands recorded from the library map

These headlines were read in `fm/lean/Aleph/README.md` and in the address tree. The declaration bodies were not re-opened in this pass. They are library-map rows, not `EXACT` alignment rows. An `EXACT` row still requires the audit token, a statement excerpt, its sha256, and a printed axiom footprint. This draft adds none.

**Projection and gauges.** `0.4.1.3.0.CoordinateWiseGauge` through `0.4.2.9.0.JordanQuaternion`, and the gauge modules `0.4.1.11.*` and `0.4.1.12.*`, are Init cores. The README places the real `Fin k → ℝ` theorem, Hahn–Banach, and the cofinal density step in `fm/lean/Math/ProjectionObstruction`, which imports Mathlib, outside this aggregate. Integer and rational statements that the README names include disjoint-support additivity, the defect bound `(1 + L) * ε`, sign-product agreement on concatenation, a 2-Lipschitz defect transferred with constant 3, and `ij ≠ ji` on integer quaternions with commutator defect 2.

**Conditional density.** `0.4.1.10.0.XiArithmetic`, `0.4.1.10.1.ConditionalDensityLift`, and `0.4.1.10.2.DualWitnessXi` are the integer and rational port. The README says zero mass is refused, no square root is approximated, and the real PSD, rank, idempotence, analytic trace-norm, and general real Xi bound are not claimed as Lean results in that port. `0.4.1.10.3.ConditionalDensityChecks` is outside the public aggregate.

**Supplied local calculus.** `0.6.3.0.0.LocalCalculus`, `0.6.3.0.1.ActivationScore`, and `0.6.3.0.2.SingleCrossing` take a decidably ordered field as supplied. `MeanValueOn` is a hypothesis. The real mean-value theorem stays in the Mathlib host `fm/lean/AnomalonCosmos/ActivationReal.lean`.

**Cosmos provenance owners.** The README names six owners for the former public signatures: `0.0.2.1.4.RelationLabels`, `0.2.1.3.0.FiniteReportWidth`, `0.1.5.5.1.StageCapacityControls`, `0.3.6.1.0.FiniteExhaustion`, `0.4.2.0.1.BoundaryAndEdgeExamples`, and `0.7.2.3.0.QuadraticAndModularReadouts`. Finite exhaustion, as the README states it, holds exactly when every permitted live address is below the depth bound.

**Checker flags.** `Aleph.BilateralRecordChecker` checks stored fields. The README says those flags are not bound there to a report, a demand, a witness, or a repair.

**Left outside the aggregate.** The README's excluded list includes the Mathlib Turing files, `ActivationReal.lean`, `FixedInterpreter.lean`, `ContactBridge` as a module that does not elaborate, and the historical primitive-difference copies. `fm/lean/Aleph/AlephExternal` holds 99 Lean files that this pass counted and did not read.

## 6. The moved development record

The contents of `_ow/aleph` now live in [docs/](docs/). The empty directory `_ow/aleph` was left in place. Relative links of the form `archive/...` still resolve beside `aleph_developed.md`.

| File | Role |
| --- | --- |
| [docs/aleph_developed.md](docs/aleph_developed.md) | §§1–16. Woland solutions, GLM synthesis, criterion algebra read once, responses, and the discipline rule. |
| [docs/glm_developed.md](docs/glm_developed.md) | GLM-only pass. |
| [docs/aleph_prompts.md](docs/aleph_prompts.md), [docs/glm_prompts.md](docs/glm_prompts.md) | Retired prompt ledgers. One prompt still asks for the text of `canonicalLabels_eq_iff`. |
| [docs/responses_aleph.md](docs/responses_aleph.md), [docs/responses_glm.md](docs/responses_glm.md) | Source responses. They were not compiled here. |
| [docs/archive/](docs/archive/) | Manifests, transcripts, the criterion algebra, Lean witnesses, the GLM package, and the historical GLM lake receipt. |

Evidence labels inside those notes stay as written. Excerpt means archived Lean whose build was not rerun. Receipt means the GLM lake receipt text, not a rerun. Argument means a proof written in the note. Supplied means uncompiled text. Cited means an owner that is not in the vendored package. Open stays open.

### ALEPH-C11. The commitment lattice is a note, with an archived witness

1. **Statement.** On frame readings, the note's K1–K7 are reflexivity, symmetry, transitivity, distinctiveness of singletons, separation of the empty frame from a nonempty frame, multiplicity, and `orderRespecting`. K7, as written, says `R(x, y)` implies `x = y` as host lists. The note's argument says K1 and K7 together are list equality, and therefore yield K2, K3, K4a, K5, and K6. Symmetry, transitivity, and distinctiveness have separate countermodels in the note: `directedR`, `nontransR`, and the coarsest reading.
2. **Holds On (Terms).** The predicates as named in `docs/archive/archive_aleph/src-20261213-015-wit-aleph-canonical.lean`, and the frames those predicates quantify over.
3. **Discharges / Extends.** Nothing in the Aleph aggregate. A search of `fm/lean/Aleph` for `orderRespecting` found no match.
4. **Counterexamples / Excluded Scope.** `countermodel:` `directedR` satisfies K1 and K3 and fails K2. `nontransR` satisfies K1 and K2 and fails K3. The coarsest reading satisfies K1–K3 and fails K4a. `obstructs:` treating K7 as mere order preservation, treating the seven rows as independent, and promoting the archived witness to a theorem of `fm/lean/Aleph.lean`.
5. **Lean / Rust / Receipt Pointers.** [docs/aleph_developed.md](docs/aleph_developed.md) §2, label Argument for the collapse and Excerpt for the named countermodels. The witness file was not typechecked in this pass.

### ALEPH-C12. Rows the alignment register leaves open stay open

1. **Statement.** `OWE-05`, `Q-01` through `Q-07`, MSS-N licensed depth `D = 0`, and `GCA-C8-06` stay open. `MSS-2 = S(2)`, the Postnikov identification, and the rejected carrier-card formula stay refuted. `SameReportTree`, `MSS-8`, and `MSS-18` stay `NOT_PORTED`.
2. **Holds On (Terms).** The dispositions in [CANONICAL_ALEPH_ALIGNMENT.md](../CANONICAL_ALEPH_ALIGNMENT.md).
3. **Discharges / Extends.** Nothing. This paper records the register. It does not close a row.
4. **Counterexamples / Excluded Scope.** `obstructs:` marking any of those rows `EXACT` from the census in §1.
5. **Lean / Rust / Receipt Pointers.** The register and `canonical_aleph_claim_crosswalk.tsv`. `check_canonical_aleph_alignment.py` was not run in this pass.

## 7. What the next pass can add

A Lake replay of the modules named in §4, at the pinned toolchain, with the axiom footprint of each named theorem. A regeneration of `aleph_dag.json` if the stored file count is to be cited as current. Normal-form layers beyond `NormalFormsCore`, and IR layers beyond the ANA-667 boundary and the packages already on disk. The prompt for `canonicalLabels_eq_iff` is still unanswered. The match with `kernelPattern_eq_iff` stays open with it.
