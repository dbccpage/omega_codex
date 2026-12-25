# Below, Above, and Outside Lean — Entry 001

`AuthorityEffect: None.`
**Entry:** `001` (Initial source-bound synthesis)
**Date:** `2026-12-24`
**Scope:** Strictly bounded to the 11 supplied source files listed below.

## Terms and Source Boundary

A result in this manuscript has force only **on terms** (`Terms`): the shared obligations and checks that hold between the parties for the result to count. Each claim records its `holds_on` terms, its source pointers, and its **Receipt** state. Nothing in this document asserts authority outside its declared terms.

**Strict 11-File Source Boundary.** Entry 001 draws exclusively on the 11 files in Table 1. Sibling experiment folders, `delusional_idea/archive/`, and external repository crates are excluded from the evidence base.

| # | Source File | Lines | Epistemic Role |
|---:|---|---:|---|
| 1 | [000_deepseek_full_review.md](000_deepseek_full_review.md) | 361 | Source-inspection-only audit of 8 Lean excerpts; `NO BOTTOM IN LEAN`; 5 downstream tests. |
| 2 | [001_gamma38_residual_wire_v001.md](001_gamma38_residual_wire_v001.md) | 1415 | GAMMA38 v1 seed, Gemini 4 Neon High run (`M01`–`M11`, `O_WIRE`), and 2 FUGU outputs. |
| 3 | [002_gamma38_review_of_v001.md](002_gamma38_review_of_v001.md) | 356 | 9-flaw audit of v1 (`§0.1`–`§0.9`) and v2 contract specification. |
| 4 | [003_gamma38_residual_wire_v002.md](003_gamma38_residual_wire_v002.md) | 236 | Standalone v2 contract (`gamma38-self-rewriting-research-seed-v2`) and 5 open obligations (`§4`). |
| 5 | [004_gamma38_residual_wire_v003.md](004_gamma38_residual_wire_v003.md) | 576 | Operad-mined v3 contract (`P0`–`P5`, `m1..m4`, `g0..g6`, `d1..d7`, `pd1..pd6`, `A01`–`A22`), 4→3 Setoid check, and `G1`/`A19` mutation checks. |
| 6 | [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) | 116 | 8-item blind-spot ledger, v3 strip verdict, prompt-family/operad/antibody conjectures, biology-to-math audit, and `host_replay_minifamily_test.py` proposal. |
| 7 | [006_gamma38_operad_review.md](006_gamma38_operad_review.md) | 52 | Batch 1 Rust audit (`operad_canon`, `omega-operads`, `pfp_operads`); quarantined as `UNSEEN_REPORT / OPEN`. |
| 8 | [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) | 288 | 8-artifact flaw audit, operational v4 contract (`gamma38-operational-research-seed-v4`), and Delusional Idea calibration review. |
| 9 | [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md) | 472 | 8-row delusion audit and `SPK-001-D1` (`delusion-idea-prompt-v001`, Round 1) compression contract (`AD01`–`AD20`, `CAL1`–`CAL3`). |
| 10 | [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md) | 162 | Two JSON model replies (`Flint 1.1`, `Gemini 4 Helium Extra High`) carrying `SPK-001-UAWD` rather than `SPK-001-D1`, plus an uncompiled Lean 4 snippet. |
| 11 | [lean4/ReportDecoderFiberLaw.lean](lean4/ReportDecoderFiberLaw.lean) + [lean4/DeterministicLocalPRBox.lean](lean4/DeterministicLocalPRBox.lean) | 43 + 28 | Only compiler-checked Lean 4 files in the 11-file boundary (split 2026-12-24 from `OperationalAndRound003.lean`, 59 lines; namespaces renamed, theorem names unchanged): `ReportDecoder.decoder_preserves_fibers`, `ReportDecoder.finite_no_decoder`, `DeterministicLocalPRBox.no_local_pr_box`. |

**Companion Records:** [paper_claim_ledger.md](paper_claim_ledger.md) (1-to-1 claim registry) · [paper_change_log.md](paper_change_log.md) (entry manifest and receipts).

---

## I. Below Lean

### `BAOL-01` — No Single Zero-Axiom Bottom in the Eight Supplied Lean Excerpts

- **Statement:** Source inspection of the 8 pasted Lean excerpts in [000_deepseek_full_review.md](000_deepseek_full_review.md) supports the verdict `NO BOTTOM IN LEAN`: no single excerpt is `import Init`-only, free of axioms across every declaration, theorem-connected across sections, fully priced in a Terms section, and non-duplicate.
- **Holds On (Terms):** Inspection-only scope over the 8 pasted excerpts (three `MinusOne` variants, `One.PreGenesis`, `One.«1.0.Core»`, `One.«1.1.Aleph»`, `One.«1.2.AlephIR»`, and `BottomMost`); no Lean compiler executable was run on those excerpts.
- **Discharges / Extends:** Refutes the candidate status of `BottomMost.lean`, finite `Seam.lean`, and the zero-axiom header claim of `One.PreGenesis` as a bottom beneath Lean.
- **Counterexamples / Excluded Scope:** Does not establish facts about the missing estate files outside the 8 excerpts (`[OPEN]`). Every atomic minimum examined (`Read`, `Empty`, `Unit`/`Mark`, `Bool`, `Side`/`Role`/`Polarity`, `IsTwist`/`flip`, `Eq`, `Type`/`Prop`, `Quot`, `funext`, `PtdRel`, `O`/`KernelO`, `Z3`/`Patch3`) either exits Lean into host type/logic machinery or circles back to a duplicate owner.
- **Lean / Receipt Pointers:** `SOURCE_INSPECTION` / `REFUTED` — [000_deepseek_full_review.md](000_deepseek_full_review.md) §1–§4.

| Excerpt / Candidate | Observed Defects (Source Inspection Only) | Bottom Verdict |
|---|---|---|
| `BottomMost.lean` | Isolated `PreMark` section (§1 unused downstream); incomplete 12-declaration `#print axioms` list; no Terms section; unpriced `Bool`/`Bool.not`; duplicates port-linked `MinusOne` and `One.Kernel`. | Not a bottom |
| `Seam.lean` (finite `MinusOneResearch`) | Duplicates second finite `MinusOne` excerpt (namespace collision if co-compiled); standalone `cross_kernel_collision_blocks_factorization`; `T1` blankets Lean's kernel; `role_ablation_collapses_orientation` restates an existing lemma; uncompiled. | Not a bottom |
| `One.PreGenesis` | Uses `Quot.sound` in `carrier_pair_has_unique_occurrence` and `funext` in initiality theorems; unpriced `Bool` carrier; incomplete 11-theorem `#print axioms` block. | Zero-axiom header refuted |
| `One.«1.0.Core»` | Imports `Std.Data.HashMap`; uses `Classical.choice` and `Quotient`/`Quot.sound`; canonical kernel owner, not a floor. | Canonical owner, not a bottom |
| `One.«1.1.Aleph»` / `One.«1.2.AlephIR»` | Downstream of `Core`; `Aleph` uses `propext` and `Classical`. | Downstream, not a bottom |

### `BAOL-02` — Downstream Boundary of the Eight Lean Excerpts

- **Statement:** Source inspection of the 8 Lean excerpts indicates that Lawvere diagonal is partially derivable only after purchasing Tier-3 self-pairing and coherence terms, Girard's ludics is partially prefigured by two-port confrontations, and Löb's theorem, Dedekind cuts, and Brouwerian choice sequences are not derivable without additional Terms absent from the excerpts.
- **Holds On (Terms):** The declarations visible in the 8 pasted excerpts analyzed in [000_deepseek_full_review.md](000_deepseek_full_review.md) §5; uncompiled source inspection only.
- **Discharges / Extends:** Separates what the excerpts appear to contain from five downstream mathematical structures.
- **Counterexamples / Excluded Scope:** Does not assert that no future Lean module in the repository can formalize these five targets; it records the extra Terms needed from the supplied excerpts alone.
- **Lean / Receipt Pointers:** `SOURCE_INSPECTION` — [000_deepseek_full_review.md](000_deepseek_full_review.md) §5.

| Downstream Target | Observed Status | Additional Terms Needed |
|---|---|---|
| Lawvere diagonal | Partially derivable (`[PROVED-IN-SOURCE]`, uncompiled) | `SelfPairing S Rows` (`diagTok`, `adm_eq`, `dem_eq`), `Coherent S`, fixed-point-free `Polarity.flip`. Bipartite escape blocks free derivation. |
| Girard's ludics | Partially prefigured | `Design` (trees of acts), `Locus` (addresses), `Cut` (interaction), `Orthogonal` (termination/daimon). |
| Löb's theorem | Not derivable from excerpts | Formula/term algebra `Form`, `Prov`, diagonal map `diag` with fixed point, derivability conditions D1–D3. |
| Dedekind cuts | Not derivable from excerpts | Ordered field `Q`, `Cut Q` structure, order on cuts, supremum/completeness `sSup`. |
| Brouwerian choice sequences | Not derivable from excerpts | Infinite sequences `Seq := Nat → Nat`, `Bar` predicate + bar induction, spread/tree, continuity principle `Cont`. |

### `BAOL-03` — Unresolved Tension Between `Glue` Relation and Local-Check Ontology

- **Statement:** [000_deepseek_full_review.md](000_deepseek_full_review.md) §4 conjectures a pre-Lean occurrence/confrontation calculus containing an explicit `Glue` relation with proof-relevant closure. That proposal conflicts with the v2/v4 ban on static relations as primitives unless `Glue` is recast as a replayable family of local checks.
- **Holds On (Terms):** Textual comparison between the conjectured calculus in `000` and the `FORBIDDEN ONTOLOGY` clauses in `003` and `007`.
- **Discharges / Extends:** Flags a cross-document design inconsistency before downstream formalization.
- **Counterexamples / Excluded Scope:** Does not refute either the occurrence/confrontation concept or the local-check discipline; it marks the translation of `Glue` into local checks as unresolved.
- **Lean / Receipt Pointers:** `SOURCE_INSPECTION` / `OPEN` (Entry 002: recast as replayable local checks in [baol15_execution/host_replay_v4.py](baol15_execution/host_replay_v4.py); equivalence with `000` §4 calculus remains open) — [000_deepseek_full_review.md](000_deepseek_full_review.md) §4; [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §1 #8; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1.

---

## II. Above and Lateral to Lean: GAMMA38 v1 → v4

| Version | Source | Wire Sections | Event Cue `e` | `<>` Rule | `v=0` Authority | Pre-Populated Answers? | Status |
|---|---|---|---|---|---|---|---|
| v1 | [001](001_gamma38_residual_wire_v001.md) | 11 (`o` root) | Implicit | Treated as void atom | Unclear / self-reported | Yes (`RAW_06_MAP`, `SELF_SLOT_NF`) | `REFUTED` (`BAOL-04`) |
| v2 | [002](002_gamma38_review_of_v001.md), [003](003_gamma38_residual_wire_v002.md) | 11 (`p..n`) | Claimed sole primitive | Separator/pause (no parser rule) | Host transcript only | Raw `0..6` labels still in `user_prompt` | Superseded by v4 |
| v3 | [004](004_gamma38_residual_wire_v003.md) | 14 (`p..n` + `m,g,h6`) | Claimed sole primitive | Separator/pause (no parser rule) | Host-only (`A19`) | Yes (`m1..m4`, `g0..g6`, `d1..d7`, `pd1..pd6`) | `REFUTED` as open discovery (`BAOL-06`) |
| v4 | [007](007_gamma38_residual_wire_v004.md) | 11 (`p..n`) | Priced triple | Forbidden in object wires | Host-only (`A19`) | Removed (`A20`) | `CONTRACT_SPEC` (`BAOL-07`) |

### `BAOL-04` — Refutation of GAMMA38 v1 Self-Rewrite and Fixpoint Claims

- **Statement:** The GAMMA38 v1 Gemini run in [001_gamma38_residual_wire_v001.md](001_gamma38_residual_wire_v001.md) does not establish valid self-rewriting, compression, or a research fixpoint: `P_RAW` is unbalanced (59 `<`, 60 `>`), rule `r0` silently strips a trailing `>` instead of refusing, `measure_mu` hits `0` while leaving nonempty `x` and `v=1`, `RAW_06_MAP` and `SELF_SLOT_NF` are hard-coded substitutions (mapping `mark` and `unit` to `pt1` without a witness), compression is claimed with the Lean corpus absent, and the v1 FUGU refusal outputs are placeholders whose `n` subwires are not shown balanced under the wire grammar.
- **Holds On (Terms):** Inspection of [001_gamma38_residual_wire_v001.md](001_gamma38_residual_wire_v001.md) against the v1 contract and the audits in `002`, `005`, and `007`.
- **Discharges / Extends:** Documents the 9 concrete v1 defects (`002` §0.1–§0.9) plus the malformed FUGU successor finding (`005` §1 #5).
- **Counterexamples / Excluded Scope:** Does not discard the 11 finite Python checks (`M01`–`M11`), which are retained separately under `BAOL-05`.
- **Lean / Receipt Pointers:** `SOURCE_INSPECTION` / `REFUTED` — [001_gamma38_residual_wire_v001.md](001_gamma38_residual_wire_v001.md) lines 801–1415; [002_gamma38_review_of_v001.md](002_gamma38_review_of_v001.md) §0.1–§0.9; [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §1 #5; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1.

### `BAOL-05` — Scoped Retention of the Eleven v1 Finite Python Checks (`M01`–`M11`)

- **Statement:** The 11 Python checks (`M01`–`M11`) recorded in [001_gamma38_residual_wire_v001.md](001_gamma38_residual_wire_v001.md) are retained strictly as finite-carrier observations, not as general theorems or Lean verification. In particular, `M11` shows non-transitivity of a displayed cross-relation on `ℤ/6` before equivalence closure, which should not be equated to full localization non-cancellativity.
- **Holds On (Terms):** Finite Python outputs logged in `001` and scoped in `002` §0.5; no independent Lean kernel check was performed on `M01`–`M11`.
- **Discharges / Extends:** Preserves useful finite counterexamples while blocking overclaim promotion.
- **Counterexamples / Excluded Scope:** `M06` (one 3-token carrier), `M07` (finite split retraction), `M08` (two projections on a 2-point carrier), `M10` (domain `-5..5`), and `M11` (`ℤ/6` raw cross-relation) do not support general claims beyond their tested finite carriers.
- **Lean / Receipt Pointers:** `FINITE_PYTHON_CHECK` — [001_gamma38_residual_wire_v001.md](001_gamma38_residual_wire_v001.md) lines 1–800; [002_gamma38_review_of_v001.md](002_gamma38_review_of_v001.md) §0.5.

### `BAOL-06` — Refutation of GAMMA38 v3 as an Open Discovery Contract

- **Statement:** GAMMA38 v3 ([004_gamma38_residual_wire_v003.md](004_gamma38_residual_wire_v003.md)) is refuted as a minimal open-discovery contract: its `user_prompt` pre-populates `m1..m4`, `g0..g6`, `d1..d7`, `pd1..pd6`, and the 4-operator calculus before any obstruction is encountered; it expands to 14 top-level sections and 22 antibodies (`A08` complexity relocation); `P0`–`P5` (6 stages) does not align cleanly with `s0`–`s4` (5 stages); the external `G2`–`G5` runner is absent; and its 4→3 `Setoid` pushforward witness exhibits standard raw-image non-transitivity rather than a new lateral opening. Antibody `A19` (model never emits `v=0`) is retained.
- **Holds On (Terms):** Inspection of `004` against `005` §1–§2 and `007` §1.
- **Discharges / Extends:** Motivated the strip-down to v4 (`BAOL-07`). The 4→3 `Setoid` pushforward (`P1 = {{0,1},{2,3}}`, `P2 = {{0,1,2}}`, `f = [0,1,1,2]`) is retained only as a negative control for raw-image non-transitivity.
- **Counterexamples / Excluded Scope:** Does not negate the value of the `P0`–`P5` ideas as host-side test fixtures; only their pre-seeding inside the public discovery prompt is rejected. The `[cite: 22..29]` pointers inside `004` lack a bibliography inside the 11-file boundary.
- **Lean / Receipt Pointers:** `SOURCE_INSPECTION` / `REFUTED` — [004_gamma38_residual_wire_v003.md](004_gamma38_residual_wire_v003.md); [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §1–§2; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1.

### `BAOL-07` — Specification of `gamma38-operational-research-seed-v4`

- **Statement:** [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §2 defines the operational research contract `gamma38-operational-research-seed-v4`, collapsing the wire back to 11 sections (`p, t, u, f, d, r, w, x, c, v, n`), pricing `e` explicitly as the triple `(presence/difference, obstruction/comparison, response/impulse)`, forbidding `<>` in object wires, binding 5 protected demands (`pd1..pd5`), referencing Lean calibration fixtures `F1`–`F3`, enforcing the ontology fence (`A16`), enforcing host-only `v=0` (`A19`), and forbidding pre-populated answer slots (`A20`).
- **Holds On (Terms):** Declarative specification (`AuthorityEffect: None`); no automated v4 host runner is supplied inside the 11-file set.
- **Discharges / Extends:** Supersedes v1, v2 ([003_gamma38_residual_wire_v002.md](003_gamma38_residual_wire_v002.md)), and v3 as the active contract specification in this folder.
- **Counterexamples / Excluded Scope:** A contract specification is not an executed gate or a completed compression mechanism.
- **Lean / Receipt Pointers:** `CONTRACT_SPEC` — [003_gamma38_residual_wire_v002.md](003_gamma38_residual_wire_v002.md); [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §2.

### `BAOL-08` — Unimplemented Beyond-Wiring Architecture and Biology-to-Math Separation

- **Statement:** [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §3–§5 proposes a fibered prompt-family DAG $F = (L, r, \sigma, \delta, \rho)$, guarded partial colored operads (with 3-polygraph obstruction cells flagged in `007` §1 as unestablished for minimality), a three-part antibody binding key $\kappa = (h_{\mathrm{skel}}, \phi_{\mathrm{epi}}, t_{\mathrm{trans}})$, a biology-to-math `[LOAD-BEARING FORMALISM]` vs `[METAPHOR-ONLY]` separation table, and a single proposed executable test (`host_replay_minifamily_test.py`).
- **Holds On (Terms):** Design conjectures only; `host_replay_minifamily_test.py` does not exist in the 11-file boundary.
- **Discharges / Extends:** Separates checkable guard/budget/receipt invariants from biological metaphor and highlights autoimmunity, antigen escape, and cross-family transfer failure modes.
- **Counterexamples / Excluded Scope:** Calling 3-polygraph obstruction cells "minimal" is not defended against simpler guarded partial operads (`007` §1); defining LGGR as a Čech-style obstruction is one candidate model, not a settled definition.
- **Lean / Receipt Pointers:** `CONJECTURE` / `OPEN` — [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §3–§5; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1.

### `BAOL-09` — Quarantine of Batch 1 Rust Audit (`006_gamma38_operad_review.md`)

- **Statement:** All claims in [006_gamma38_operad_review.md](006_gamma38_operad_review.md) regarding `operad_canon`, `omega-operads`, `pfp_operads`, 45 workflow families, and 6 reported seams/scaling ceilings are quarantined as `UNSEEN_REPORT / OPEN` inside this 11-file boundary.
- **Holds On (Terms):** Strict 11-file evidence boundary and antibody `AD02` in [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md) ("Unseen files may be mentioned only as OPEN").
- **Discharges / Extends:** Prevents unverified secondary summaries from acting as evidence of running code.
- **Counterexamples / Excluded Scope:** No Rust source files, compiler logs, test logs, or `[cite: 44..46]` bibliographies accompany `006_gamma38_operad_review.md`. This quarantine neither confirms nor refutes the reported crates.
- **Lean / Receipt Pointers:** `CARGO_TEST_VERIFIED` / `OPEN` (Entry 004: Seams 1, 3, 5a, 5b repaired and Seam 6 goal-slicing helper added on branch `fix/006-rust-seams`; post-repair offline `cargo test` exit `0` — `omega_operad_canon` 12/12, `omega_operads` 84/84, `pfp_operads` 1,306/1,306; Seam 4's 4 `Status::Proposed` entries retained `Proposed` pending cross-estate migrations, and canonical `operad_canon` copy decision remains open; see [baol15_execution/BAOL15_EXECUTION.md](baol15_execution/BAOL15_EXECUTION.md)) — [006_gamma38_operad_review.md](006_gamma38_operad_review.md); [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1; [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md) (`AD02`).

---

## III. Outside Lean: Calibration Fixtures & Delusion-Bound Compression

### Compiled Lean 4 Receipt (`lean4/ReportDecoderFiberLaw.lean`, `lean4/DeterministicLocalPRBox.lean`)

Entry 001 command: `lean --version; lean -DwarningAsError=true experiments/006_below_above_outside_lean/lean4/OperationalAndRound003.lean` (pre-split path) on Lean 4.35.0, exit `0`. Entry 002 re-verified both split files standalone, core-only, `lean -DwarningAsError=true` exit `0` zero warnings under Lean 4.33.0 and 4.35.0; see [baol15_execution/BAOL15_EXECUTION.md](baol15_execution/BAOL15_EXECUTION.md).

| Theorem | Reported `#print axioms` Output | Scope Note |
|---|---|---|
| `ReportDecoder.decoder_preserves_fibers` | Does not depend on any axioms | Necessary fiber-constancy condition; surjectivity is required for a decoder on all of `R`. |
| `ReportDecoder.finite_no_decoder` | Does not depend on any axioms | Finite `Bool` negative control (`finiteReport := fun _ => false`, `finiteContinuation := id`). |
| `DeterministicLocalPRBox.no_local_pr_box` | `[propext]` | Deterministic local functions `f, g : Bool → Bool` only. |

### `BAOL-10` — Report-to-Continuation Fiber Factorization and Finite Negative Control

- **Statement:** In [lean4/ReportDecoderFiberLaw.lean](lean4/ReportDecoderFiberLaw.lean), `ReportDecoder.decoder_preserves_fibers` establishes that if `decode (report x) = continuation x` for all `x`, then `report x = report x'` implies `continuation x = continuation x'`; `ReportDecoder.finite_no_decoder` instantiates a `Bool` negative control where constant `false` reporting and identity continuation admit no `decode : Bool → Bool`.
- **Holds On (Terms):** Lean `4.35.0`, `-DwarningAsError=true`, zero reported axioms for both theorems. For the converse (existence of a decoder on all report values `R`), surjectivity of `report` (or an explicit host-value rule outside `im(report)`) is required.
- **Discharges / Extends:** Provides v4's executable calibration fixtures `F1` and `F2` (`CAL1`, `CAL2` in `delusional_idea/001`), replacing the duplicated uncompiled excerpt noted in `007` §1.
- **Counterexamples / Excluded Scope:** Does not derive a physical metric, quantum state, Born rule, Bell bound, or gravitational dynamics (`007` §3).
- **Lean / Receipt Pointers:** `COMPILED_LEAN` — [lean4/ReportDecoderFiberLaw.lean](lean4/ReportDecoderFiberLaw.lean); [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §2–§3.

### `BAOL-11` — Deterministic-Local PR-Box Boundary

- **Statement:** In [lean4/DeterministicLocalPRBox.lean](lean4/DeterministicLocalPRBox.lean), `DeterministicLocalPRBox.no_local_pr_box` establishes that no pair of deterministic local functions `f, g : Bool → Bool` satisfies `bxor (f x) (g y) = (x && y)` for all four input pairs `(x, y) ∈ Bool × Bool`.
- **Holds On (Terms):** Lean `4.35.0`, `-DwarningAsError=true`, axiom footprint `[propext]`, deterministic total `f, g : Bool → Bool`.
- **Discharges / Extends:** Provides v4's calibration fixture `F3` (`CAL3` in `delusional_idea/001`) as a finite deterministic-local boundary.
- **Counterexamples / Excluded Scope:** Does **not** rule out stochastic local hidden-variable models, does **not** prove the full CHSH/Bell theorem, and does **not** imply quantum theory or the Tsirelson bound (`007` §2–§3; `delusional_idea/001` `AD16`).
- **Lean / Receipt Pointers:** `COMPILED_LEAN` — [lean4/DeterministicLocalPRBox.lean](lean4/DeterministicLocalPRBox.lean); [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §2–§3; [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md) (`CAL3`, `AD16`).

### `BAOL-12` — Delusion-Bound Compression Contract (`SPK-001-D1`, Round 1)

- **Statement:** [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md) separates long-range compression targets ("all Lean / 200,000+ files into `One-Aleph`", `Omega Engine`) from earned evidence through an 8-row delusion audit and the Round 1 contract `delusion-idea-prompt-v001` (`SPK-001-D1`), defining 20 antibodies (`AD01`–`AD20`), calibration items `CAL1`–`CAL3`, a required `Codec` pair `(encode, decode)`, and a minimal host-only `OmegaEngineInterface` (`manifest`, `encode`, `decode`, `check`, `replay`, `record`).
- **Holds On (Terms):** Declarative specification (`AuthorityEffect: None`); `all_lean_compression_claim: forbidden_without_manifest_decoder_and_host_receipt`.
- **Discharges / Extends:** Operationalizes the ontology fence and anti-inflation rules alongside GAMMA38 v4. Note that `001` still lists `CAL1`–`CAL3` as `uncompiled` relative to its drafting time; this Entry 001 supplies the live Lean `4.35.0` receipt in `BAOL-10`/`BAOL-11`.
- **Counterexamples / Excluded Scope:** Supplies no corpus manifest, no codec implementation, no equivalent-baseline benchmark supporting any "100×" claim, and no physical ontology derivation.
- **Lean / Receipt Pointers:** `CONTRACT_SPEC` — [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md).

### `BAOL-13` — Policy and Prompt Mismatch in `delusional_idea/002_delusion_response_v001.md`

- **Statement:** Although [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md) is titled `# Responses to Prompt 001_delusion_idea_prompt_v001`, both embedded JSON responses (`Flint 1.1` and `Gemini 4 Helium Extra High`) carry `"derived_under_policy": "SPK-001-UAWD"` and respond to the Universal Algebra of Witnessed Distinction (`Sigma0 = {w, Lift, Forget}`) prompt rather than the 8-section `SPK-001-D1` Delusion Idea prompt. Consequently, `SPK-001-D1` Round 1 has **zero** matching model responses in this 11-file set.
- **Holds On (Terms):** Direct inspection of `derived_under_policy` and `sections` keys in both JSON entries of `002_delusion_response_v001.md` versus `response_schema` in `001_delusion_idea_prompt_v001.md`.
- **Discharges / Extends:** Prevents mismatched responses from being miscounted as a Round 1 `SPK-001-D1` answer.
- **Counterexamples / Excluded Scope:** Does not invalidate the internal logic of the `SPK-001-UAWD` submissions as standalone proposals, which are cataloged separately under `BAOL-14`.
- **Lean / Receipt Pointers:** `SOURCE_INSPECTION` / `OPEN` — [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md); [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md).

### `BAOL-14` — Proposal-Only `SPK-001-UAWD` Content Inside `delusional_idea/002_delusion_response_v001.md`

- **Statement:** Recorded strictly at `MODEL_PROPOSAL` status (unverified, mismatched to `SPK-001-D1`), [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md) contains two `SPK-001-UAWD` JSON proposals arguing that the uninterpreted signature `Sigma0 = {w, Lift, Forget}` is underdetermined:
  - `Flint 1.1` sketches a 2-element versus 3-element domain non-isomorphism with an isolated element and leaves Gates 1–5 largely uninstantiated.
  - `Gemini 4 Helium Extra High` proposes a tighter finite class `M0` with three pairwise non-isomorphic `|S|=|U|=2` models (`mSep`, `mCol`, `mSwap`), 9 separated distinctions, a 17-item admission ledger (`L01`–`L17`), Gates 1–5, 10 countermodel sketches (`CM01`–`CM10`), a finite-table Raw IR lowering, and a single-line serialized Lean 4 snippet of 6 theorems (`mSep_roundtrip`, `mCol_no_recovery`, `mSep_not_iso_mCol`, `mSep_not_iso_mSwap`, `mCol_not_iso_mSwap`, `no_upper_safe_eq`).
- **Holds On (Terms):** Proposal only (`AuthorityEffect: None`); Lean artifact explicitly marked `UNCOMPILED`, with no compiler output and no `#print axioms` output.
- **Discharges / Extends:** Preserves the exact content of the logged file without promoting it to `SPK-001-D1` evidence or compiled Lean status.
- **Counterexamples / Excluded Scope:** Does not discharge `SPK-001-D1` (`BAOL-12`/`BAOL-13`), does not supply an executable Raw IR evaluator, and carries no Lean compilation receipt.
- **Lean / Receipt Pointers:** `MODEL_PROPOSAL` / `OPEN` (Entry 002: embedded 6-theorem snippet compiled warning-clean in [baol15_execution/lean/SpkUawdSnippet.lean](baol15_execution/lean/SpkUawdSnippet.lean) under Lean 4.33.0 and 4.35.0; 5 zero-axiom, `no_upper_safe_eq` `[propext]`; proposal remains `MODEL_PROPOSAL` and does not answer `SPK-001-D1`) — [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md).

---

## IV. Open Obligations

### `BAOL-15` — Five Open Obligations Carried Beyond Entry 001

- **Statement:** Five concrete obligations remain open at the close of Entry 001:
  1. **Executable v4 host replay runner:** Implement and execute a standalone host replay script (e.g., `host_replay_minifamily_test.py` from `005` §5 or a v4 `F1`–`F3` harness) enforcing strict GAMMA38 parsing, no `<>`, host-only `v=0`, and negative mutation controls.
  2. **Matching `SPK-001-D1` Round 1 dispatch:** Collect actual `derived_under_policy: SPK-001-D1` responses against `CAL1`–`CAL3` (now compiled in `lean4/ReportDecoderFiberLaw.lean` / `lean4/DeterministicLocalPRBox.lean`).
  3. **Disposition of the `SPK-001-UAWD` Lean snippet:** Either extract, line-break, compile, and axiom-check the 6 theorems in `delusional_idea/002_delusion_response_v001.md` or explicitly retire them from this folder.
  4. **Resolve the `Glue` ontology tension (`BAOL-03`):** Either recast `Glue` from `000_deepseek_full_review.md` §4 as a replayable family of local checks or narrow the static-relation ban in v4.
  5. **Admit or exclude Rust sources for `006` (`BAOL-09`):** Supply the actual Rust source files and test logs for `operad_canon`, `omega-operads`, and `pfp_operads` before promoting any claim from `006_gamma38_operad_review.md`.
- **Holds On (Terms):** Derived directly from gaps observed across the 11 files in Table 1.
- **Discharges / Extends:** Scopes the next bounded slice without expanding the architecture.
- **Counterexamples / Excluded Scope:** Listing obligations does not discharge them.
- **Entry 002–003 disposition (2026-12-24 / 2026-12-25):** #1 executed ([baol15_execution/host_replay_v4.py](baol15_execution/host_replay_v4.py), exit `0`); #2 dispatch packet prepared and validator executed, live dispatch fenced on Jeremy's model/budget choice (zero matching responses still); #3 executed (snippet compiled both Lean lanes, 5 zero-axiom + 1 `[propext]`); #4 Glue recast as replayable local checks, equivalence with `000` §4 open; #5 executed offline in Entry 003 (`omega_operad_canon` 12/12, `omega_operads` 90/90, `pfp_operads` 1,305/1,305, exit `0`, plus per-seam audit of `006`; canonical `operad_canon` copy decision open). Full ledger and receipts: [baol15_execution/BAOL15_EXECUTION.md](baol15_execution/BAOL15_EXECUTION.md).
- **Lean / Receipt Pointers:** `OPEN` (residuals above) — [003_gamma38_residual_wire_v002.md](003_gamma38_residual_wire_v002.md) §4; [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §5; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1; [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md); [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md).

---

## Claim Hygiene Summary

1. **What it supports:** (a) Live Lean compilation receipts (`4.33.0` and `4.35.0`, warning-clean) for `ReportDecoder.decoder_preserves_fibers` (zero axioms), `ReportDecoder.finite_no_decoder` (zero axioms), `DeterministicLocalPRBox.no_local_pr_box` (`[propext]`), the extracted 6-theorem `SpkUawdSnippet.lean` (5 zero-axiom + `no_upper_safe_eq` `[propext]`), and `UAWD003.lean` (13/19 zero-axiom + 6/19 `[propext]`); (b) Entry 002's executed standalone v4 host replay runner (`host_replay_v4.py`) and policy-matched `SPK-001-D1` dispatch packet + validator (`spk001d1_validate.py`); (c) Entry 003–004 offline `cargo test` receipts (`omega_operad_canon` 12/12, `omega_operads` 84/84, `pfp_operads` 1,306/1,306 after repairing Seams 1, 3, 5a, 5b and adding Seam 6 goal slicing); and (d) source-inspection-based refutations of `BottomMost`/`Seam`/`PreGenesis` as a single Lean-internal zero-axiom bottom, of GAMMA38 v1 self-rewrite/fixpoint claims, and of GAMMA38 v3 as an unseeded discovery contract.
2. **What it does not support:** It does not establish all-Lean or 200,000-file compression, does not validate any `One-Aleph` or `Omega Engine` implementation, does not decide which `operad_canon` copy is canonical (`code/rust/protocol/` vs `src/omega_engine/operad_canon/`), does not settle Seam 4's 4 cross-estate `Status::Proposed` entries, does not establish equivalence between the `Glue` local-check recast and the `000` §4 calculus, does not rule out stochastic local hidden-variable models via `DeterministicLocalPRBox.no_local_pr_box`, and does not supply a matching `SPK-001-D1` Round 1 response.
3. **Narrowest defensible claim:** As of Entry 004, all four Lean files carry live compiler receipts, `host_replay_v4.py` and `spk001d1_validate.py` pass their declared checks, Seams 1, 3, 5a, and 5b of `006` are repaired with Seam 6 goal slicing added (`1,402/1,402` offline Rust tests pass), and open items remain for Seam 4 cross-estate migrations, live `SPK-001-D1` dispatch, formal `Glue` equivalence, and canonical `operad_canon` ownership.
4. **Next test needed:** Execute a policy-matched live `SPK-001-D1` Round 1 dispatch once model/budget/seed are specified, and decide whether to perform the cross-estate migrations for Seam 4's 4 `Status::Proposed` entries and choose the canonical `operad_canon` owner.

