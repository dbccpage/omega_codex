# ANA-001: S(n) — Reports, Counting, and Arithmetic Extensions

- **Level ID:** `ANA-001`
- **Status:** `DRAFT / SUITE DOCS & LEAN4 INTEGRATED` ([`lean4/`](lean4/lakefile.lean) houses the integrated 6-module `SnPresentation` Lake package built from former `education/lean4/` + [`SnArithmetic.lean`](lean4/SnArithmetic.lean) under `leanprover/lean4:v4.35.0`, `Init`-only; archived suite modules remain in [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) with `code/` unpacking still pending)
- **Depends On:** None as a proof. The previous paper is [`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md). Reading order is not a proof dependency. `OWE-05` stays `OPEN`. Reusable arithmetic lives in `fm/lean/Aleph`, not in the suite zip.
- **Canonical Reading Path:** [Cosmos Index](../README.md) · Previous: [`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md) · Next: [`ANA-002-MSSN`](../ANA-002-MSSN/paper.md) · Ledger: [`paper_claim_ledger.md`](paper_claim_ledger.md)
- **Holds On (Terms):** The integrated `SnPresentation` library in [`lean4/`](lean4/lakefile.lean) is pinned to `leanprover/lean4:v4.35.0` (`Init`-only for §§1–6; `propext` and `Quot.sound` where noted). The archived suite receipt inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) was compiled with Lean `4.33.0`. Value and expression representations are the declared carriers (`Tally`, `BalInt`, `SnGauss`, `SnGaussRat`), together with the declared `(task, allowed reports, comparison class, cost measure)` policies. Section 7's classical analytic appendix separately uses Lean `4.35.0` + Mathlib `56a005855e`.
- **Source Suite Artifacts:** [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) · [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) · [`docs/sn_definition_and_review_notes.md`](docs/sn_definition_and_review_notes.md) · [`docs/signed_sum_audit.md`](docs/signed_sum_audit.md)
- **Education Strand:** [`education/`](education/README.md) *(relocated from `education/002_sn/`, `166` files)*
- **AuthorityEffect:** None.

---

## 1. Suite Scope, `S(n)` vs. `MSS-N` Boundary, and Four-Layer Separation

`ANA-000` remains Pre-Genesis. **`ANA-001` houses the `S(n)` development**: extending a symbol system across successive reporting demands while keeping three counts strictly separate:

1. **Number of distinct values/distinctions** required by the task.
2. **Number of glyph types** in the permitted alphabet.
3. **Number of glyph occurrences** (word length) in an expression.

**Strict Separation from `MSS-N` (`ANA-002-MSSN`):** Inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip), `Framework.lean` uses the phrase "MSS-N framework" locally for its single-step `HasCapacity`/`LawfulLift` stage bounds. Across the canonical Cosmos ladder, however, **`S(n)`** (`ANA-001-SN`) and **`MSS-N`** (`ANA-002-MSSN`) are strictly distinct tracks: `S(n)` studies stage-indexed capacity, finite counting, report collisions (`ReportBoundary`), and arithmetic carrier extensions (`Tally -> BalInt -> Z[i] -> Q(i)`), whereas `MSS-N` (`ANA-002-MSSN`) is the externally designed 101-row specification atlas (`TFQ-0528..0535`, Ascent Triad, EBNF grammars, `MssnObstructionDetector`, and finite-horizon `SameReportTree`), with `MSS-2 != S(2)`.

### Obstruction-Guided Presentation Formulation (`P_n`, `g_n`, `delta_n`, and `m_{A,c}`)

More broadly, **`S(n)` is an obstruction-guided development of presentations** rather than a single unparametrized numerical recurrence (see [`docs/sn_definition_and_review_notes.md`](docs/sn_definition_and_review_notes.md)):

- Separate the stage presentation $P_n$ (its grammar, operations, readout, and retained commitments), its glyph stock $g_n$, and the extension increment $\delta_n$ (so $g_{n+1} = g_n + \delta_n$ under retention; if a convention writes $S(n) = g(P_n)$ for stock, $P_n$ keeps its own symbol).
- For a fixed starting presentation $P$, demand $\nu : X \to Y$, permitted response class $\mathcal A$, and cost $c$, define the local minimum $m_{\mathcal A, c}(P, \nu) = \inf \{ c(L) : L : P \rightsquigarrow P',\; L \in \mathcal A,\; P' \text{ resolves } \nu \} \in \mathbb N \cup \{\infty\}$. Fixing $P$ avoids replacing an obstructed report with an unobstructed one of the same budget (`a, b, c` 3-case control in [`docs/sn_definition_and_review_notes.md`](docs/sn_definition_and_review_notes.md#c-minimization-must-fix-the-actual-starting-presentation)), and separating glyph, word-length, observation, and tool costs reflects `one_glyph_words_exceed_identity_capacity` and `zeroCost_can_gain_report_information` in [stage capacity controls](../../../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean).
- **Source-version and analytic boundary notes:** The integrated [SnArithmetic module](lean4/SnArithmetic.lean) assigns ANA-001 to S(n) on Lean 4.35.0. The canonical reusable statements are listed in the [Aleph crosswalk](../canonical_aleph_claim_crosswalk.tsv). The [archived suite notes](docs/ANA-001_Sn.md) describe the earlier package. The analytic appendix uses an imported critical-line result. [MirrorWitnessTransport](lean4/MirrorWitnessTransport.lean)

Across `ANA-001` §§1–6, every construction separates four layers:
1. **Formal distinction:** `IsApart`, `Tally`, `BalInt`, `SnGauss`, `SnGaussRat`, `HasCapacity`, and `LawfulLift`.
2. **Structural obstruction:** `cm_fa_drop_report_only_singleton` and `cm_fa_drop_report_empty` in [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean), `ch03_empty_stage_blocks_zero_cost_to_unit`, `{0, 1, 3}` self-counting counterexample, `ReportBoundary` collision theorems, `snGaussRat_no_sqrt_two`, and `heron_step_residual` at `x = 1/10`.
3. **Operational specification:** explicit encoders/decoders across §7 of [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) (delimited 2-glyph vs. fixed-width vs. separator-based policies) and `PacketContracts.LicensedLift`.
4. **Performed witnessing:** `verify.py` finite Python checks (`7` groups in `verification/receipt.json` inside `ANA-001_Sn_Suite.zip`, including singleton omission and `x = 1/10`), plus the local `Init`-only `SnPresentation` Lake build in [`lean4/`](lean4/lakefile.lean).

---

## 2. Stepwise Transitions (`Terms` Stated at First Need)

Every transition below states **(1) old report, (2) failed demand, (3) counterexample exposing failure, (4) proposed change with extra `Terms` at first need, and (5) argument that the change works**.

| Transition | (1) Old Report | (2) Failed Demand | (3) Counterexample Exposing Failure | (4) Proposed Change (`Terms` at First Need) | (5) Argument That the Change Works |
| --- | --- | --- | --- | --- | --- |
| **T1. First Reports & Empty Stage** (`SnArithmetic.FirstAdmission`) | Single report on an empty repertoire (`cZero`) or empty starting expression type `Empty`. | Retain the initial report with its original meaning while simultaneously reporting a renewed count (`cOne`) on the retained repertoire, or lift `Empty` into an inhabited `Expr` via `LawfulLift`. | `cm_fa_drop_report_only_singleton` (one-element carrier fails only `Report`; `Retain`, `Preserve & Distinguish`, and `Renew` hold). `cm_fa_drop_report_empty` (empty carrier fails both `Report` and `Renew`). `cm_fa_drop_retain_external` fails only `Retain` and does not state that `T_report` of the empty carrier equals itself. `ch03_empty_stage_blocks_zero_cost_to_unit` blocks a zero-cost total forgetting map from an inhabited `Expr'` into `Empty`. | **First-need `Terms`:** All four first-admission terms (`Report`, `Retain`, `Preserve & Distinguish`, `Renew`) on a supplied carrier; separate initial-admission contract replacing total `Expr' -> OldExpr` forgetting from `Empty`. | Under all four terms, `first_four_terms_force_second_distinct_report` forces two distinct reports `r1 ≠ r0`, with the retained report still labelled `cZero` and the renewed report labelled `cOne`. |
| **T2. Consecutive Counting Tower** (`Counting`) | Arbitrary finite repertoire `R : List Tally` and its count `repCount R`. | Guarantee that every repertoire's count `repCount R` lies outside `R`, forcing continual growth. | The repertoire `{0, 1, 3}` has `repCount {0, 1, 3} = 3`, which is already a member of `{0, 1, 3}`. | **First-need `Terms`:** Consecutive preserved construction (`tower n` containing `{0, ..., n - 1}`) and natural-number structure (`empty`, `extend`, separation, injectivity, generation). | `repCount_tower`, `tower_mem_iff`, and `not_mem_tower` show `n ∉ tower n` for the consecutive preserved tower while `{0, 1, 3}` remains an explicit boundary witness against unrestricted growth claims. |
| **T3. Stage Capacity & `SubsetSchedule` Fence** (`Framework`, `TowerPolicies`) | Unconstrained numerical field `glyphCount : Nat` or uncapacitated `Expr` with arbitrary schedule counts. | Certify an exact minimum added-glyph cost when resolving `Fin (n + 2)` distinctions from `n + 1` glyphs, or bound arbitrary schedules by `2^S - S`. | `zeroGlyphStage` resolves `Bool` identity at `glyphCount := 0`; `oracle_sum_cheat_blocked_by_zeroCost_surj` shows `E -> E ⊕ (E × Y)` cheats without `zeroCost_surj`; arbitrary schedules fail `2^S - S` outside the subset-naming rule. | **First-need `Terms`:** `(task = Fin (n + 2) separation, allowed reports = injective codes into Fin (cap g), comparison class = LawfulLift with zeroCost_surj & cap(g) = g, cost = addedGlyphs)`; restrict `SubsetSchedule` explicitly to its declared subset-naming family. | `ch03_counting_forces_minimal_lift` attains cost `1` on `Fin (n + 1) -> Fin (n + 2)` under `cap(g) = g` via pigeonhole; `SubsetSchedule` bounds hold cleanly inside its declared subset-naming family (`TowerPolicies.lean`) without overclaiming general `S(n)` schedules. |
| **T4. Arithmetic Carrier Ladder** (`Integers`, `GaussianIntegers`, `GaussianRationals`) | `Tally` (`N`), then `BalInt` (`Z`), then `SnGauss` (`Z[i]`), then `SnGaussRat` (`Q(i)`). | Solve `a + x = b` (`-1` missing from `N`), `x^2 + 1 = 0` (`i` missing from `Z`), `2z = 1` (`1/2` missing from `Z[i]`), or `x^2 = 2` / Heron contraction (`sqrt(2)` missing from `Q(i)`). | `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image`, `snGaussRat_no_sqrt_two`, and Heron `x = 1/10 -> H(x) = 201/20` (residual grows from `199/100` to `39601/400`). | **First-need `Terms`:** Quotient equivalence `(a, b) ~ (c, d) ↔ a + d = c + b` with explicit inverse data in `bInt_sufficient` (rather than `I_inv` alone); chosen root `i^2 + 1 = 0`; nonzero denominators (`SnGauss` integral domain); explicit norm/order/completion terms left outside `Q(i)`. | Each extension supplies the missing algebraic solution while 2-glyph prefix encodings (`Counting`, `Integers`, `GaussianIntegers`, `GaussianRationals`) show that carrier extension alone does not force larger glyph alphabets without a restricted syntax policy. |
| **T5. Report Collisions vs. Witness-Carrying Decoders** (`ReportBoundary`, `TowerPolicies`) | 1-bit colliding report `q : X -> Bool` (`q(x) = q(y) = 0`) while `A(x) != A(y)`. | Recover `A` by post-processing `q` alone (`d ∘ q`), or mistake `SigmaRepImage` for report-only recovery. | Running pair `(x, y)` embedded in `ReportBoundary` (`q(x) = q(y) = 0`, `A(x) != A(y)`); `witness_carrying_image_has_decoder` decodes only because `SigmaRepImage` stores the original input witness. | **First-need `Terms`:** Equality kernel fiber constancy (`∀ x y, q x = q y -> A x = A y`) or an explicit separating coordinate `(q, c)` separating `{x, y}` (`ReportBoundary.lean`). | `ReportBoundary` gives constructive factorization through the equality kernel iff `A` is constant on every `q`-fiber; `witness_carrying_image_has_decoder` is fenced as a stronger input package rather than report-only recovery. |

---

## 3. Running Discriminating Example `(x, y)` at `S(n)`

Transporting the Pre-Genesis pair `(x, y)` from [`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md) into `ANA-001-SN`:

- **Embedding into `ReportBoundary`:** Map `x` (licensed/live) and `y` (unlicensed/servo) to two inputs colliding under a 1-bit report `q(x) = q(y) = 0`, while the protected answer requires `A(x) != A(y)`.
- **Shared Old Report `R`:** `q(x) = q(y) = 0` (also invariant under swapping `{x, y}` in `CarrierBoundary.lean`).
- **Obstruction (`ReportBoundary.lean`):** Any post-processing `d ∘ q` returns `d(0)` on both `x` and `y`, failing `A(x) != A(y)`. Coarsening `q` cannot remove the collision, and storing `(q x, x)` (`SigmaRepImage.witness_carrying_image_has_decoder`) alters the input interface rather than decoding from `q` alone.
- **Required Repair (`Terms`):** Either add a separating coordinate `c` with `c(x) != c(y)` (for `cap(g) = g` and one-glyph-per-answer `g1_exact_threshold`, distinguishing `n` answers requires `>= n` glyph types) or switch to a declared multi-occurrence word policy (`2`-glyph delimited encoding, costing extra word length instead of fresh glyph types).

---

## 4. Explicit `(Task, Allowed Reports, Comparison Class, Cost Measure)` Bounds & Five-Field Claim Cards

Every minimum or lower bound in `ANA-001` carries its full quadruple:

| Bound / Result | Task | Allowed Reports | Comparison Class | Cost Measure |
| --- | --- | --- | --- | --- |
| `first_four_terms_force_second_distinct_report` | Report empty repertoire then retained-repertoire count | Supplied report carrier under the 4 `FirstReports` terms | Carriers satisfying `Report`, `Retain`, `Preserve & Distinguish`, `Renew` | Distinct report elements (`>= 2`) |
| `ch03_counting_forces_minimal_lift` | Separate `Fin (n + 2)` from `Fin (n + 1)` | Injective codes under `HasCapacity cap` (`cap(g) = g`) | Admissible `LawfulLift`s with `zeroCost_surj` & `Resolves` | `addedGlyphs : Nat` (`= 1`, attained) |
| `g1_exact_threshold` (`docs/ANA-001_Sn.md` §7 Policy 1) | Distinguish `n` distinct answers | Exactly one glyph per answer (`word length = 1`) | Total injections `Fin n -> Alphabet` | Alphabet size `|Alphabet| >= n` |
| `g3_binary_width_lower_bound` (`lean4/SnArithmetic.lean`) | Distinguish `n` answers at fixed width `L` | Fixed-width binary words `Fin L -> Bool` (2-glyph alphabet) | Injections `Fin n -> (Fin L -> Bool)` | Word length `L >= ceil(log_2 n)` (lower bound; matching encoder constructs optimum) |
| `listRep_injective` / `one_glyph_words_exceed_identity_capacity` ([StageCapacityControls](../../../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean)) | Distinguish `m` values by length | Length-distinguished 1-glyph words (`a, aa, aaa`) | Unary word encoders (excluded from `HasCapacity id`) | Alphabet size `1` (word length unbounded) |
| `faithful_iff_proper`, `single_edge_minimum_two`, `c5_minimum_three` ([FiniteReportWidth](../../../../fm/lean/Aleph/0.2.1.3.0.FiniteReportWidth.lean)) | Separate demanded pairs `D(x, y)` | Finite proper colorings of demand graph `D` | Report maps satisfying `D(x, y) -> q(x) != q(y)` | Chromatic number (`2` on edge, `3` on 5-cycle `C5`) |
| Canonical coarsest refinement `q*(x) = (q(x), nu(x))` | Preserve fixed start `q` and resolve `nu` | Quotient-factoring reports `r` (`q = f o r`, `nu = g o r`) | Refinements anchored at the actual starting `q` | Realized image size `|im r| >= |im(q, nu)|` |
| 2-glyph prefix encoders (`docs/ANA-001_Sn.md` §7 Policies 2, 5, 7, 9) | Injectively encode `Tally`, `BalInt`, `SnGauss`, `SnGaussRat` | Variable-length delimited words | Prefix-free encoders over `{0, 1}` | Alphabet size `2` (word length unbounded) |
| `SubsetSchedule` (`TowerPolicies.lean`) | Track backlog on subset-naming family | Declared initial seed `S_0` and subset-naming transitions | `SubsetSchedule` family only (fails arbitrary schedules) | Backlog `2^S - S` |

### Five-Field Claim Cards (`ANA001-FR-01`, `ANA001-FRM-01`, `ANA001-CNT-01`, `ANA001-ALG-01`, `ANA001-RB-01`)

#### First-Report Separation & Empty-Stage Lift Obstruction (`ANA001-FR-01`)
- **Statement:** Under all four first-admission terms on a supplied carrier, `first_four_terms_force_second_distinct_report` forces two distinct reports `r1 ≠ r0`, with the retained report still labelled `cZero` and the renewed report labelled `cOne`. The one-element carrier `cm_fa_drop_report_only_singleton` fails only the report term; retain, distinct, and renew hold. The empty carrier `cm_fa_drop_report_empty` fails both the report term and the renew term. The retain omission `cm_fa_drop_retain_external` fails only retain and does not state that `T_report` of the empty carrier equals itself. A zero-cost `LawfulLift` does not carry an empty expression stage to `Unit` (`ch03_empty_stage_blocks_zero_cost_to_unit`).
- **Holds On (Terms):** Supplied report and label carriers with `cZero ≠ cOne`, in [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean) namespace `FirstAdmission`.
- **Extends / Discharges:** Keeps the empty carrier as the double failure of report and renew, and uses the one-element carrier to isolate the report term; hands off initial-admission specification to Open Question 1.
- **Counterexamples / Excluded Scope:** Does not construct the initial carrier from nothing (`ANA-000` `OWE-05` stays `OPEN`) and does not claim the 4-term bundle is globally shortest across alternative formulations.
- **Proof and Receipt Pointers:** `first_four_terms_force_second_distinct_report`, `cm_fa_drop_report_only_singleton`, `cm_fa_drop_report_empty`, `cm_fa_drop_retain_external`, and `ch03_empty_stage_blocks_zero_cost_to_unit` in [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean); [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) §3; [`paper_claim_ledger.md`](paper_claim_ledger.md) (`ANA001-FR`, `ANA001-FRM`).

countermodel: A one-element carrier emitting no initial report satisfies `Retain`, `Preserve & Distinguish`, and `Renew` (`cm_fa_drop_report_only_singleton`). The empty carrier fails both report and renew (`cm_fa_drop_report_empty`). Any inhabited `Expr'` blocks a zero-cost forgetting map into `Empty` (`ch03_empty_stage_blocks_zero_cost_to_unit`).
obstructs: Reading `FirstReports` as constructing a carrier from emptiness, or reusing `LawfulLift`'s total-forgetting map unchanged for initial admission.

#### Attained Cost-One Stage Lift & `SubsetSchedule` Boundary (`ANA001-FRM-01`)
- **Statement:** Under `cap(g) = g` and `zeroCost_surj`, `ch03_counting_forces_minimal_lift` attains exact added glyph cost `1` for lifting `Fin (n + 1)` to `Fin (n + 2)` while preserving prior expressions. Separately, `SubsetSchedule` bounds (`2^S - S`) apply only within the declared subset-naming family (`TowerPolicies.lean`).
- **Holds On (Terms):** Task = resolve `Fin (n + 2)`; allowed reports = `HasCapacity (fun g => g)`; comparison class = admissible `LawfulLift`s with `zeroCost_surj`; cost = `addedGlyphs` (and `SubsetSchedule` assumptions for `2^S - S`).
- **Extends / Discharges:** Separates `Framework.lean` stage capacity from `MSS-N` (`ANA-002-MSSN`) and keeps `ch03_bridge_tower_exact_obstruction`'s arbitrary-to-canonical transport explicitly open (Open Question 2).
- **Counterexamples / Excluded Scope:** `oracle_sum_cheat_blocked_by_zeroCost_surj` blocks smuggled `E ⊕ (E × Y)` capacity; `zeroGlyphStage` resolves `Bool` at `glyphCount = 0` when `HasCapacity` is absent; `SubsetSchedule` fails for arbitrary schedules outside its subset-naming family.
- **Proof and Receipt Pointers:** `Framework.lean`, `TowerPolicies.lean` inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip); [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) §§5, 8.

countermodel: Without `HasCapacity`, `glyphCount = 0` resolves `Bool` (`zeroGlyphStage`); without `zeroCost_surj`, `E ⊕ (E × Y)` resolves demands at cost `0`; outside the subset-naming family, schedules need not follow `2^S - S`.
obstructs: Promoting `ch03_counting_forces_minimal_lift` to arbitrary uncapacitated stages or promoting `SubsetSchedule` (`S(n+1) <= 2^{S(n)}`) to a general law for all symbol systems.

#### Consecutive Counting Tower vs. Arbitrary Repertoires (`ANA001-CNT-01`)
- **Statement:** In the consecutive preserved `Tally` construction (`tower n`), `repCount (tower n) = n` and `n ∉ tower n` (`repCount_tower`, `not_mem_tower`). For arbitrary repertoires, self-membership of the count can already hold (`{0, 1, 3}` has `repCount = 3 ∈ {0, 1, 3}`).
- **Holds On (Terms):** `Tally` inductive type (`empty`, `extend`), `Nodup` repertoire lists, and consecutive preserved admission (`Counting.lean`).
- **Extends / Discharges:** Refutes unrestricted "self-counting always forces growth" claims; establishes `g1_exact_threshold` for 1-glyph-per-answer encodings alongside 2-glyph variable-length encoders.
- **Counterexamples / Excluded Scope:** `{0, 1, 3}` refutes unrestricted non-membership; 2-glyph prefix coding refutes any assumption that growing value domains automatically force larger glyph alphabets.
- **Proof and Receipt Pointers:** `Counting.lean` inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip); [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) §§4, 7.

countermodel: `{0, 1, 3}` has count `3` already inside `{0, 1, 3}`; variable-length unary prefix coding encodes all of `Tally` using only `2` glyph types.
obstructs: Inferring unbounded alphabet growth or forced new distinctions from arbitrary repertoires or value extensions without fixing syntax and capacity policies.

#### Arithmetic Extension Ladder & Heron Non-Contraction (`ANA001-ALG-01`)
- **Statement:** The constructive ladder `Tally -> BalInt -> SnGauss -> SnGaussRat` adjoins additive inverses, `i` (`i^2 + 1 = 0`), and nonzero inverses (`1/2`), with `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image`, and `snGaussRat_no_sqrt_two` witnessing carrier absences, and `heron_step_residual` proving `(H(x))^2 - 2 = (x^2 - 2)^2 / (4 x^2)` for `x != 0`.
- **Holds On (Terms):** Explicit quotient constructions (`Integers.lean`, `GaussianIntegers.lean`, `GaussianRationals.lean`, and [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean)), explicit inverse data in `bInt_sufficient` (separate from `I_inv`), and nonzero `x ∈ Q(i)`.
- **Extends / Discharges:** Replaces overbroad zero-new-glyph impossibility names with exact image-absence theorems; separates algebraic identity from analytic convergence.
- **Counterexamples / Excluded Scope:** At `x = 1/10`, `H(1/10) = 201/20` and `|H(x)^2 - 2|` increases from `199/100` to `39601/400`; `Q(i)` contains no `sqrt(2)` and does not supply `R_Cauchy` or `C`; `TowerProfiles.zetaAt` is an arbitrary integer map with zero analytic/RH content.
- **Proof and Receipt Pointers:** `Integers.lean`, `GaussianIntegers.lean`, `GaussianRationals.lean`, `TowerProfiles.lean` inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip); [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean); [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) §§6, 9.

countermodel: `x = 1/10` yields `H(1/10) = 201/20`, increasing the residual from `199/100` to `39601/400`; 2-glyph prefix encodings represent `BalInt`, `SnGauss`, and `SnGaussRat` without adding glyph types.
obstructs: Reading `heron_step_residual` as convergence, reading `I_inv` as already providing constructive inverse data, or conflating carrier extension with fresh glyph necessity.

#### Report Factorization & Running Pair `(x, y)` Collision (`ANA001-RB-01`)
- **Statement:** On `ReportBoundary.lean`, a decoder `d` with `A = d ∘ q` on the realized image exists iff `A` is constant on every `q`-fiber (`q(x) = q(y) -> A(x) = A(y)`). On the transported running pair `(x, y)` with `q(x) = q(y) = 0` and `A(x) != A(y)`, no post-processing of `q` recovers `A`.
- **Holds On (Terms):** Realized `q`-fibers and equality kernel of `q` (`ReportBoundary.lean`); separated from `SigmaRepImage` (`witness_carrying_image_has_decoder`) and swap-invariant readers (`CarrierBoundary.lean`).
- **Extends / Discharges:** Removes missing legacy shadow-factorization wrappers via six direct self-contained proofs; passes the `(x, y)` collision directly to `ANA-002-MSSN` and `ANA-003-GEN`.
- **Counterexamples / Excluded Scope:** `SigmaRepImage` stores `x` inside the input and therefore does not solve report-only decoding; swap-invariance blocks swap-invariant classifiers (`CarrierBoundary.lean`) while leaving equivariant targets admissible.
- **Proof and Receipt Pointers:** `ReportBoundary.lean`, `CarrierBoundary.lean`, `TowerPolicies.lean` inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip); [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) §8.

countermodel: Running pair `(x, y)` with `q(x) = q(y) = 0` and `A(x) != A(y)` fails every decoder `d ∘ q`; bundling `x` in `SigmaRepImage` bypasses the report-only interface rather than solving it.
obstructs: Recovering dropped distinctions by post-processing `q` or treating `witness_carrying_image_has_decoder` as report-only recovery.

---

## 5. Disposition of Earlier & Suite Results

| Result / Item | Status | Notes |
| --- | --- | --- |
| `OWE-05` external semantic license (`ANA-000`) | `OPEN` | `ANA-001` begins from supplied carriers/terms and does not derive them from `<>`. |
| `DER-04` (`MirrorNonIdentification`) | `QUALIFIED` | Two supplied assignments compared; `CarrierBoundary.lean` keeps invariant vs. equivariant readers distinct. |
| `TFQ-0520` (Postnikov `S(n)` identification) & `SnCarrier` formula | `REFUTED` | `snPi0 0 != snPi0 1` and `SnCarrier` mismatch against `1 + g + 3g^2` (tracked in [`ANA-003-GEN`](../ANA-003-GEN/paper.md) §3.3). |
| `SubsetSchedule` (`2^S - S`) | `QUALIFIED` | Bounded strictly to the declared subset-naming family (`TowerPolicies.lean`); fails for arbitrary schedules. |
| `heron_step_residual` | `QUALIFIED` | Algebraic identity only; `x = 1/10` witnesses non-contraction. |
| `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image` | `QUALIFIED` | Renamed to reflect carrier absence rather than general glyph impossibility (2-glyph prefix codes exist). |
| `cm_fa_drop_report_only_singleton`, `cm_fa_drop_report_empty`, `cm_fa_drop_retain_external` | `PRESERVED` | Integrated in [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean). The one-element carrier fails only the report term. The empty carrier fails both report and renew. The retain omission fails only retain and does not state that `T_report` of the empty carrier equals itself. |
| `ANA-001` Open Questions `Q-01..Q-07` | `OPEN` | Initial admission from `Empty`, arbitrary-stage transport in `ch03_bridge_tower_exact_obstruction`, multi-stage assembly, rival grammar lower bounds, `bInt_sufficient` vs `I_inv`, realized-report representative selection, and analytic completion (`docs/ANA-001_Sn.md` §11). |

---

## 6. Verification Summary & Next Priorities

Inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip), `verification/receipt.json` records a `PASS` run under Lean `4.33.0` (`-DwarningAsError=true`): `14` Lean modules (`12` substantive + `2` aggregates), `416` explicit public theorems (`201` empty axioms, `39` `propext`, `42` `Quot.sound`, `134` both; `0` custom/`sorryAx`/`Classical.choice`), `492` Lean-generated support constants (`908` audited total), and `7` passed finite Python check groups (`verify.py`). Separately, [`lean4/`](lean4/lakefile.lean) integrates the 6-module `SnPresentation` Lake package (`SnSyntax.lean`, `SnCarrier.lean`, `SnTheorems.lean`, `SnOffImage.lean`, `MirrorWitnessTransport.lean`, [`SnArithmetic.lean`](lean4/SnArithmetic.lean)) under `leanprover/lean4:v4.35.0` (`Init`-only, zero `sorryAx`, zero `Classical.choice`, zero custom axioms), while [`code/`](code/.gitkeep) and [`code/test/`](code/test/.gitkeep) await unpacked placement from [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip).

**Next Mathematical Slice Targets** ([`docs/sn_definition_and_review_notes.md` §7](docs/sn_definition_and_review_notes.md#7-source-version-drift-and-next-mathematical-slice)):
1. Keep `(P_n, g_n, delta_n, m_{A,c})` notation aligned with the integrated header of [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean), which assigns `ANA-001` to `S(n)` on `leanprover/lean4:v4.35.0`.
2. Define a single certified demand-response record (starting presentation, demand, permitted responses, preservation terms, resolving witness, and lower-bound certificate).
3. Connect obstructed starting stages directly to their canonical repairs (`Q-02`).
4. Assemble a finite multi-stage development tracking domain transport and retained obligations (`Q-03`), targeting the local optimality form: *"This obstruction, at this presentation, is resolved by this lawful extension, and every cheaper permitted response fails."*

---

## 6.1 Canonical scope for the arithmetic and the grammar

`S(n)` in this paper is the stage presentation: how many distinctions the task demands, how many glyph types the alphabet allows, and how many glyph occurrences a word uses. It is not `MSS-N`. A local minimum fixes the starting presentation, the permitted responses, the comparison, and the cost. An encoder that leaves the need unchanged is not a repair, and a repair is not thereby minimal.

`empty_expr_no_lawful_lift_to_unit` says an `Empty` expression stage has no `LawfulLift` onto a stage whose expression type is `Unit`, because `forget` would have to send `()` into `Empty`. That is the first-admission boundary of this contract. It is not a glyph-cost lower bound.

`ch03_counting_forces_minimal_lift` takes one `n` and one `repS : Fin (n + 2) → Fin (n + 1)` and, under `HasCapacity id`, exhibits one `EvolutionStep.minimalLift` with `k = 1`. It does not say that every policy has added glyph cost 1.

On the declared grammar, `L_item_minimum` and `F_item_minimum` attain item count 2, and `L_lex_minimum` and `F_lex_minimum` attain lex cost `(2, 1)`. `L_tied_minimum` attains item count 2 at every positive form arity, and those regimes are not one isomorphism class. The sealed count of three `L` classes and five `F` classes is a bounded executable result under `max_items = 2` and `max_arity = 2`. It was not replayed in this session. It is not an unrestricted Lean enumeration, and it is not a consequence of the S(n) arithmetic ladder.

`neg_one_not_in_tally_image` says this tally embedding misses minus one. It is not a lower bound over all encoders. `heron_step_residual` is an identity in the constructed `Q(i)`. The source comment denies contraction and convergence. Questions `Q-01` through `Q-07` stay `OPEN`. The signed-prime-sum appendix below is external to the ladder. Its cited replay files are not in this checkout.

The running obstruction pattern is equal report and unequal need. The counting lift above is a different contract. It is not the Pre-Genesis indexed pair.

## 7. A signed prime sum at modulus one

*(Separate classical analytic appendix; does not alter the `0 Classical.choice` scope of §§1–6.)*

**Statement** The centered prime sum at modulus one is uniformly bounded for every real cutoff $u\ge0$. With $G(v)=e^{-v^2/4}/\sqrt{4\pi}$ the result is

$$
D(u)=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}G(u-\log n)
-\int_1^\infty \frac{G(u-\log x)}{\sqrt x}\,dx,
\qquad \sup_{u\ge0}|D(u)|<\infty .
$$

**Holds On (Terms)** We use the zeta specialization of Alpöge’s proof of Dirichlet GRH, in Sernau’s compact edition (Lean `4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, endpoints `riemannHypothesis` and `riemannZeta_eq_zero_re` in `grh-compact/src/Main.lean`, standard axioms `propext`, `Classical.choice`, and `Quot.sound`). This classical analytic scope is separate from the archived §§1–6 `ANA-001` `S(n)` suite (`0 Classical.choice`). The imported conclusion places every nontrivial zeta zero on $\Re s=1/2$. The remaining analytic inputs are the Gaussian explicit formula and the classical zero count with multiplicity.

The arithmetic saving in the imported proof enters earlier. Two estimates of the same Gram covolume cancel a common height and give `star_inequality`, $m\,\mathrm{remainder}\le (\log b)^2\,\mathrm{budget}$. The choice of scale and an estimate on a window turn this into a one-sided bound $x^{-1/2+8\varepsilon}$ for the proof’s normalized `primeError` at all sufficiently large $x$, for its admissible parameters and $0<\varepsilon<1/100$. The analytic criterion converts that bound into nonvanishing to the right of $1/2$. We use its zeta consequence here. [Covolume comparison, scale and nonvanishing in Lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L117-L204)

**Discharges / Extends** Write each distinct nontrivial zero as $\rho=1/2+i\gamma$ with multiplicity $m_\rho$. The explicit formula gives, uniformly for $u\ge0$,

$$
D(u)=-\sum_{\rho}m_\rho e^{-\gamma^2}e^{i\gamma u}+O(e^{-u}).
$$

Each phase has modulus one. The number of zeros up to height $T$, counted with multiplicity at both signs, is $O(T\log(2+T))$ for $T\ge2$. Hence $\sum_\rho m_\rho e^{-\gamma^2}<\infty$, which gives the uniform bound. In particular $\int_N^{N+1}|D(u)|^2\,du=O(1)$ on **every** integer window $N\ge0$. The appendix derives the corresponding bounds for the signed additive shifts and the Möbius sum.

**Counterexamples / Excluded Scope** The laboratory’s independent route asks whether a direct estimate from the prime weights recovers boundedness without invoking the critical-line theorem. A finite divisor test cannot establish such an estimate.

countermodel: Beyond any finite set of probed primes, replace $\log p$ by $2^{-p}\log p$ at each power of $p$. All probed divisor identities survive, while the prime-only mass stays bounded.

obstructs: Agreement on finitely many probes cannot identify the genuine weights throughout an unbounded range of cutoffs.

**Lean / Rust / Receipt Pointers** Separate scope from the §§1–6 `S(n)` archive receipt above; the recorded Rust kernel comparison checks the five public critical-line endpoints against Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The Gaussian formula and its window consequences are derived here in prose. Checked theorem and terms: `experiments/riemann_hypo/docs/grh-replay.md` (not present in this checkout); Rust kernel receipt: `experiments/riemann_hypo/docs/grh-rust-replay.json` (not present in this checkout); [Explicit formula, estimates and counterexamples](docs/signed_sum_audit.md).

---

## 8. Claim-Hygiene Summary

1. **What it supports:** The Aleph statements named in [`../canonical_aleph_claim_crosswalk.tsv`](../canonical_aleph_claim_crosswalk.tsv) for empty-expression refusal, one counting lift under `HasCapacity id`, the declared grammar minima, the tally-image gap, and the Heron identity. `MSS-N` stays a different track. §7 stays an external appendix.
2. **What it does not support:** Derivation of `ANA-000` carriers from emptiness, general positive-glyph lower bounds across unrestricted encodings, `SubsetSchedule` bounds outside its subset-naming family, convergence of Heron iteration, constructive `0 Classical.choice` status for §7, or local unpacked execution inside [`code/`](code/.gitkeep).
3. **Narrowest defensible claim:** The crosswalk gives the canonical Lean statements and their declared terms. The separate `SnPresentation` package proves the first-report countermodels on Lean 4.35.0. Q-01 through Q-07 remain open, and the identification MSS-2 = S(2) remains refuted.
4. **Next test needed:** Unpack [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) into `code/`, run `verify.py --lean <lean>` locally, and address `Q-01` (initial admission without unchanged total forgetting) and `Q-02` (stage-to-canonical repair transport).
