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
| 11 | [lean4/ReportDecoderFiberLaw.lean](lean4/ReportDecoderFiberLaw.lean) + [lean4/DeterministicLocalPRBox.lean](lean4/DeterministicLocalPRBox.lean) | 43 + 28 | Only compiler-checked Lean 4 files in the 11-file boundary (split 2026-12-24 from `OperationalAndRound003.lean`, 59 lines; namespaces renamed, theorem names unchanged): `ReportDecoder.decoder_preserves_fibers`, `ReportDecoder.finite_no_decoder`, `DeterministicLocalPRBox.no_local_pr_box`. Entry 005 (2026-12-25) added two further compiler-checked files to `lean4/` — [lean4/SpkUawdSnippet.lean](lean4/SpkUawdSnippet.lean) (85 lines) and [lean4/UAWD003.lean](lean4/UAWD003.lean) (212 lines) — relocated from the retired `baol15_execution/lean/`; see §V. |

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
- **Lean / Receipt Pointers:** `SOURCE_INSPECTION` / `OPEN` (Entry 002: recast as replayable local checks in the Entry 002 host replay runner (executed, exit `0`; source retired to git history in Entry 005, specification and reproduced receipts in §V); equivalence with `000` §4 calculus remains open) — [000_deepseek_full_review.md](000_deepseek_full_review.md) §4; [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §1 #8; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1.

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
- **Lean / Receipt Pointers:** `CARGO_TEST_VERIFIED` / `OPEN` (Entry 004: Seams 1, 3, 5a, 5b repaired and Seam 6 goal-slicing helper added on branch `fix/006-rust-seams`; post-repair offline `cargo test` exit `0` — `omega_operad_canon` 12/12, `omega_operads` 84/84, `pfp_operads` 1,306/1,306; Seam 4's 4 `Status::Proposed` entries retained `Proposed` pending cross-estate migrations, and canonical `operad_canon` copy decision remains open; see §V) — [006_gamma38_operad_review.md](006_gamma38_operad_review.md); [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1; [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md) (`AD02`).

---

## III. Outside Lean: Calibration Fixtures & Delusion-Bound Compression

### Compiled Lean 4 Receipt (`lean4/ReportDecoderFiberLaw.lean`, `lean4/DeterministicLocalPRBox.lean`)

Entry 001 command: `lean --version; lean -DwarningAsError=true experiments/006_below_above_outside_lean/lean4/OperationalAndRound003.lean` (pre-split path) on Lean 4.35.0, exit `0`. Entry 002 re-verified both split files standalone, core-only, `lean -DwarningAsError=true` exit `0` zero warnings under Lean 4.33.0 and 4.35.0. Entry 005 (2026-12-25) re-verified all four `lean4/` files standalone on both toolchains at the condensation tree and relocated the two BAOL-15 Lean files into `lean4/`; see §V.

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
- **Lean / Receipt Pointers:** `MODEL_PROPOSAL` / `OPEN` (Entry 002: embedded 6-theorem snippet compiled warning-clean in [lean4/SpkUawdSnippet.lean](lean4/SpkUawdSnippet.lean) under Lean 4.33.0 and 4.35.0 (relocated from `baol15_execution/lean/` in Entry 005); 5 zero-axiom, `no_upper_safe_eq` `[propext]`; proposal remains `MODEL_PROPOSAL` and does not answer `SPK-001-D1`) — [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md).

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
- **Entry 002–003 disposition (2026-12-24 / 2026-12-25):** #1 executed (Entry 002 host replay runner, exit `0`; source retired to git history in Entry 005, specification and reproduced receipts in §V); #2 dispatch packet prepared and validator executed, live dispatch fenced on Jeremy's model/budget choice (zero matching responses still); #3 executed (snippet compiled both Lean lanes, 5 zero-axiom + 1 `[propext]`); #4 Glue recast as replayable local checks, equivalence with `000` §4 open; #5 executed offline in Entry 003 (`omega_operad_canon` 12/12, `omega_operads` 90/90, `pfp_operads` 1,305/1,305, exit `0`, plus per-seam audit of `006`; canonical `operad_canon` copy decision open). Full ledger and receipts: §V and [paper_change_log.md](paper_change_log.md) Entry 005 (condensed from the retired `BAOL15_EXECUTION.md`).
- **Lean / Receipt Pointers:** `OPEN` (residuals above) — [003_gamma38_residual_wire_v002.md](003_gamma38_residual_wire_v002.md) §4; [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §5; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1; [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md); [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md).

---

## V. Entry 005 — BAOL-15 Execution Condensation (2026-12-25)

`AuthorityEffect: None.` This entry condenses the whole of the former
`baol15_execution/` folder (PR #1619, head `ce4d271a`; Entries 002–004,
2026-12-24/25) into this paper and `lean4/`, and retires the folder in
the same change. Git history is the recoverability for everything
retired: the folder is intact at the pre-deletion base
`8e3eee9dd210f9a422d7645c51a11628a92bcc8a` (`main` at condensation
time; the folder's blobs there were verified identical to those at
`18e2e9312bf270aa9477cf10bdf002107d5b9a28`, against which the runners
below were re-run), and every retired file's blob SHA is recorded in the
condensation ledger in [paper_change_log.md](paper_change_log.md)
Entry 005. **The paper carries the runners' specifications and their
reproduced receipts; it does not carry executable parity. A rebuild
from the specification below is a reconstruction, not the original
runner, and no claim in this paper depends on executing it.**

### V.1 Condensed obligation ledger (from `BAOL15_EXECUTION.md`)

| # | Obligation | Disposition | State after condensation |
|---:|---|---|---|
| 1 | Executable v4 host replay runner (strict GAMMA38 parsing, no `<>`, host-only `v=0`, negative mutation controls; F1–F3 harness) | **EXECUTED** (Entry 002) | Re-run and reproduced in Entry 005 (§V.2); specification in §V.3; source retired to git history |
| 2 | Matching `SPK-001-D1` Round 1 dispatch against compiled CAL1–CAL3 | **PREPARED, LIVE STEP FENCED** | Packet structure and validator specification in §V.3; model/budget/seed still null; zero matching D1 responses; `BAOL-13` stands |
| 3 | Disposition of the `SPK-001-UAWD` 6-theorem Lean snippet | **EXECUTED** | Canonical owner now [lean4/SpkUawdSnippet.lean](lean4/SpkUawdSnippet.lean), re-verified in Entry 005 (§V.4) |
| 4 | Resolve the `Glue` ontology tension (`BAOL-03`) | **RECAST, EQUIVALENCE OPEN** | Recast enforced by the runner's `check_glue_recast` (specification in §V.3); equivalence with the `000` §4 calculus **not** established |
| 5 | Admit/exclude Rust sources for `006` (`BAOL-09`) | **VERIFIED WITH SEAM AUDIT** (Entry 003); **SEAMS 1, 3, 5a, 5b REPAIRED** (Entry 004) | Receipts condensed in §V.5; Seam 4 blocked on cross-estate migrations; canonical `operad_canon` copy decision remains open |

`UAWD003` was carried in the same folder and is likewise a canonical
owner at [lean4/UAWD003.lean](lean4/UAWD003.lean) (§V.4). The
Entry 002 local-report discrepancy is preserved as follows: Jeremy's
pasted report described a `paper_..._v001_raw_compilation.md`
(373,379 B) archive and an 11,074 B active paper marking `UAWD003`
`UNCOMPILED`; live `main` instead carried `paper_unialg_witdiff.md`
(11,048 B) marking it `CHECKED`, and independent extraction and
compilation in Entry 002 confirmed the live `CHECKED` claim exactly
(13/19 zero-axiom, 6/19 `[propext]`). The stale `UNCOMPILED` line in
the renamed 003 response was left as a historical surface, superseded
by that receipt.

### V.2 Reproduced runner receipts (Entry 005, before retirement)

Both runners were re-run on 2026-12-25 against the exact pre-deletion
tree (sources fetched at `18e2e931` and verified blob-identical at the
PR base `8e3eee9d`; Python 3.12.3, POSIX).
Counts below are the reproduced values; where the dispatch brief for
this condensation carried different figures (validator 11/11,
minifamily 8/8, mutations 14/14), the reproduced values govern and
agree with `BAOL15_EXECUTION.md`.

- **Host replay runner** (`host_replay_v4.py`, 792 lines): exit `0`,
  `all_pass: true`.
  - F1 finite exhaustive: 320 `(report, continuation, decode)` triples
    over `(2,2,2)` and `(3,2,2)` carriers, 48 antecedent-true, 0 fiber
    violations; surjective report + fiber-constant continuation ⇒
    unique decoder; non-surjective ⇒ 4 ambiguous cases counted.
  - F2 finite exhaustive negative control: 4 decoders enumerated, 0
    work; obstruction witness is the collision pair `(0, 1)` sharing
    report `0` with continuations `(0, 1)`.
  - F3 finite exhaustive: 16 deterministic local `(f, g)` pairs, 0
    satisfy all four PR equations, max satisfied 3 (8 pairs achieve
    it). Scope: deterministic local only; not stochastic LHV, not
    quantum theory.
  - Spec 007 wires: 3/3 controls (007's own `user_prompt` and
    `canonical_refusal_wire` parse under the wrapped-head grammar; the
    canonical refusal output wire embeds a valid `p`-root refusal wire
    in section `n`, byte-equal to the constructed `p`-refusal wire).
  - Minifamily (005 §5): 10/10 controls (4-node DAG `r, a, b, c`, 3
    edges; antibody binds failure node `a`; no bind on same-skeleton
    lateral opening `b`; binds renamed copy `c` with
    `raw_sha_c != raw_sha_a` via the epitope invariant; cross-family
    transfer refused when `pd2image` is dropped; `O_forget` emits a
    receipt, `O_non_descent` emits a typed `NON_DESCENT` with a
    replayable 3-polygraph obstruction cell and a mutated cell is
    rejected; a malformed node is refused with `v=2`,
    `x=malformed`).
  - Glue recast: 4/4 controls (honest glue admitted; bare static
    relation refused; fabricated pass refused; substituted check
    refused non-vacuously on the matching pair `(d, e)`, both `u0`,
    with `borrowed_from: ["a", "b"]` returning `check_pair_mismatch`).
  - Mutations: 18/18 controls (§V.3 lists them); codec parse/serialize
    roundtrip is the identity; `rank_r` is nonzero for `v=1` and for
    nonempty `x`, and `0` only for the host-promoted clean state.
- **SPK-001-D1 validator** (`spk001d1_validate.py`, 315 lines): exit
  `0`, 13/13 self-tests. A labelled synthetic shape-conforming fixture
  is accepted (it is not a model response); both recorded
  `SPK-001-UAWD` responses in `delusional_idea/002` are rejected on
  policy; 8 mutations are rejected (wrong policy, extra top-level key,
  missing section, section reorder, missing summary field,
  non-boolean integrity flag, extra integrity key, non-string
  `detected_prompt_biases` entry); packet extraction from the contract
  file is reproducible.
- **Packet regeneration check:** `spk001d1_validate.py --make-packet`
  output is identical to the retired
  `spk001d1_dispatch_packet.json` in every field except the `AD06`
  calibration-annex file hashes. Those recorded hashes bind to the
  CRLF (Windows working-tree) bytes of the two `lean4/` calibration
  files; the LF blob bytes hash to `82d4232a…` (`ReportDecoderFiberLaw.lean`)
  and `880eecce…` (`DeterministicLocalPRBox.lean`). A hash is an index,
  not proof; the discrepancy is a line-ending artifact, recorded here
  so the retired packet's hashes are not misread as content drift.

### V.3 Specifications of the retired runners (rebuild-sufficient)

**Wire grammar (GAMMA38 v4, 007 §2).** Alphabet is the 38 glyphs
`a-z 0-9 < >`. A node is `<` item* `>` where an item is a name
(`[a-z0-9]+`) or a node; the empty node `<>` is forbidden in object
wires. Parsing is strict with no repair rule (A14): non-alphabet
glyphs, unbalanced input, empty nodes, and trailing content after the
single root are all refused as `malformed`. Serialization is
canonical: `serialize(parse(w)) == w` is required of admissible wires.
Packet heads use the wrapped-head form: an output wire is a single
root whose first child is the leaf `<o>`, followed by the 11
wrapped-head section nodes `<<p>…>, <<t>…>, …, <<n>…>` in the exact
order `p t u f d r w x c v n`; a seed/refusal wire is a single root
whose first child is the leaf `<p>`, followed by wrapped-head
subfields. Section payload text is the in-order flattening of leaf
names.

**Host validation of a model output wire.** `v` must be exactly `1`
(unverified) or `2` (refused); model-authored `v=0` is rejected as
`hostonly` (A19 — `v=0` is host-only). A refusal wire (`v=2`)
requires `x != none` (a named obstruction) and `c = none` (no
result). On any refusal the host emits a canonical refusal output
wire embedding a `p`-root refusal wire (subfields `ver=<v4>`,
`ref=<reportdecoder, deterministiclocalprbox>`, `pd=<the five
protected demands reportfactor, obstructionwitness, noontologyleap,
nonrenaming, hostonly>`, `w=<none>`, `x=<obstruction>`, `c=<none>`,
`v=<2>`, `n=<self>`) in section `n`. The `--wire` CLI exits `0` on an
admissible model wire and `1` on refusal. A caller-asserted verdict,
hash, or `v=0` in a model wire is rejected, never promoted.

**Finite fixtures.** F1 enumerates all `(report, continuation,
decode)` triples on carriers `(X,R,Y) ∈ {(2,2,2), (3,2,2)}` and
checks the fiber law, plus the two boundary facts (unique decoder
iff the report is surjective on a fiber-constant continuation;
multiple extensions otherwise). F2 fixes report `≡ 0` and
continuation `= id` on `Bool` and enumerates all 4 decoders. F3
enumerates all 16 pairs `f, g : Bool → Bool` against
`bxor (f x) (g y) = (x && y)` on all four input pairs, with
`bxor a b = if a then ¬b else b`. These finite checks re-derive the
finite content of F1–F3; they do not replace the Lean theorems.

**Minifamily (005 §5).** Nodes are output wires; the family is the
4-node DAG `r → a, r → b, r → c` with protected demands
`[pd1factors, pd2image]`. The antibody binding key is
`κ = (h_skel, φ_epi, t_trans)`: the skeleton digest is the SHA-256 of
the wire's shape (names abstracted to a token — an index, never proof
of binding); the epitope fires iff `pd2image` occurs in the
candidate's own `x` payload; transport holds iff the home demand set
is a subset of the target's. Binding requires epitope ∧ transport;
skeleton equality alone never binds. `O_forget` returns a receipt on
nodes without the epitope and refuses nodes with it; `O_non_descent`
returns a receipt likewise, else a typed `NON_DESCENT` carrying a
3-polygraph obstruction cell with exactly the keys `{cell_dim: 3,
blocked_op: "O_non_descent", node, reason, reassociation_blocked:
true}`; a cell replays iff its `reason` occurs in the candidate's `x`
payload. `rank_r(wire) = (x != none) + (# failed host fixtures) +
(v == 1)`.

**Glue recast (BAOL-03).** The finite observation table is
`{a: u0, b: u0, c: u1, d: u0, e: u0}`. A glue claim is a list of
`(pair, check)` entries under `local_checks`; asserted results are
ignored and each check is recomputed. Refusals, in order: missing or
empty `local_checks` → `static_relation_without_local_checks`; a
pair that is not a 2-element list → `malformed_pair`; a
`borrowed_from` (per-entry or claim-level) different from the entry's
pair → `check_pair_mismatch`; an asserted value different from the
recomputed equality → `asserted_result_disagrees_with_replay`; a
recomputed equality that is false → `local_check_fails_on_replay`.
Admission returns `glue_replayed`.

**Mutation controls (18).** Admitted: the canonical valid wire; the
honest canonical refusal wire. Refused: `<>` substitution;
model-authored `v=0`; unbalanced wire; uppercase glyph; space glyph;
trailing content; bare-head `<o<p…>>` form; section reorder; missing
section; refusal without obstruction (`v=2, x=none`); refusal with a
result (`v=2, c=result`); fabricated host-receipt wire (`w =
hostverified` with `v=0`). Plus the three `rank_r` controls and the
codec roundtrip identity (§V.2).

**SPK-001-D1 validator and packet.** The validator extracts the YAML
block scalars `system_prompt`, `user_prompt`, and `response_schema`
verbatim (block header `key: |` or `key: |-`, first-nonempty-line
indent) from `delusional_idea/001_delusion_idea_prompt_v001.md`. The
packet is a JSON object with fields `packet: "spk001d1_round1_dispatch"`,
`schema: "delusion-idea-prompt-v001"`, `round: 1`,
`authority_effect: "none"`,
`derived_under_policy_required: "SPK-001-D1"`, `contract_source`,
`contract_sha256_index` (SHA-256 of the contract text), the three
extracted blocks, a `calibration_annex`, `dispatch_parameters_unspecified_by_contract`,
and `response_validation`. The annex supersedes exactly two
drafting-time facts — CAL1–CAL3 are compiled, and the namespaces were
renamed `Operational`→`ReportDecoder`,
`Round003`→`DeterministicLocalPRBox` (theorem names unchanged) — and
carries, per CAL item, theorem name, file, `AD06` SHA-256 file hash,
status `COMPILED`, and axiom footprint (`none` for CAL1/CAL2,
`[propext]` plus the deterministic-local scope note for CAL3); the
prompt text itself is not edited. `validate_response` requires:
exactly the top-level keys `{derived_under_policy, summary, sections,
process_integrity}`; `derived_under_policy == "SPK-001-D1"`;
`summary` carrying exactly the three nonempty string fields
`narrowest_defensible_thesis`, `evidence_scope`,
`next_concrete_test`; `sections` a list of exactly 8 objects each
with exactly `{name, rows}`, `rows` a list, and names in the exact
contract order (Delusion audit; Calibration corpus and manifest
status; One-Aleph candidate / codec; Compression certificate or
obstruction; Omega Engine minimal interface; Countermodels and
attacks; What remains OPEN for all-Lean compression; Next concrete
host test); `process_integrity` carrying the boolean fields
`seed_allows_theory_refutation` and `should_continue`, no keys
outside `{seed_allows_theory_refutation, detected_prompt_biases,
should_continue}`, and `detected_prompt_biases`, if present, a list
of strings. Validation is shape/policy only and establishes nothing
about content truth. The contract specifies no model, budget, or
seed; the packet leaves all three `null`, and **no live dispatch has
been made**.

### V.4 Lean receipts re-verified at the condensation tree (Entry 005)

All four `lean4/` files were compiled standalone, core-only,
`lean -DwarningAsError=true`, exit `0`, zero warnings, under Lean
4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Lean
4.33.0 (commit `d8b18978322de05a8f3dba51ef03cf5461676c17`) on
2026-12-25, and jointly co-elaborated in one environment on both
toolchains with no duplicate declarations. Declaration census:
`ReportDecoderFiberLaw.lean` 4 declarations / 2 theorems;
`DeterministicLocalPRBox.lean` 2 / 1; `SpkUawdSnippet.lean` 31 / 7
(theorem `twoNe` plus the 6 snippet theorems);
`UAWD003.lean` 36 / 19 (all inside `namespace UAWD003`). A repo-wide
census found no competing Lean owner for any moved declaration; the
UAWD003 names also occur as prose/source text in
`the_universal_algebra_of_witnessed_distinction/` (the extraction
source, not a Lean owner), and no file imports either moved module.
No `sorry`, `axiom`, or `admit` occurs in any of the four files.

| File | `#print axioms` footprint (identical on both toolchains) |
|---|---|
| `lean4/ReportDecoderFiberLaw.lean` | `decoder_preserves_fibers`, `finite_no_decoder`: no axioms |
| `lean4/DeterministicLocalPRBox.lean` | `no_local_pr_box`: `[propext]` |
| `lean4/SpkUawdSnippet.lean` | `mSep_roundtrip`, `mCol_no_recovery`, `mSep_not_iso_mCol`, `mSep_not_iso_mSwap`, `mCol_not_iso_mSwap`: no axioms; `no_upper_safe_eq`: `[propext]`. The in-file audit covers exactly these 6; auxiliary theorem `twoNe` (proved by `Two.noConfusion`) is not in the audit block, as in PR #1619 |
| `lean4/UAWD003.lean` | 13 theorems with no axioms (`collapse_nonvacuous` … `lowering_wf`); 6 with `[propext]` (`lowering_observes`, `forget_eval`, `residual_eval`, `readback_eval`, `stuck_representable`, `read_pub_stuck`); the audit block covers all 19 theorems exactly once |

The snippet file's move is byte-identical except its header pointer
(now this section) and a relocation note; `UAWD003.lean` is
byte-identical to the retired copy (blob `b0416a0ef3`). This
discharges the snippet's `UNCOMPILED` status only; the surrounding
`SPK-001-UAWD` proposal remains `MODEL_PROPOSAL` (`BAOL-14`) and does
not answer `SPK-001-D1`.

### V.5 Condensed Rust receipts (Entries 003–004; not re-run in Entry 005)

Entry 003 ran the three crates offline on `main` (`2e6832f0e4`):
`omega_operad_canon` 12/12, `omega_operads` 90/90, `pfp_operads`
1,305/1,305 — 1,407 passed, 0 failed, exit `0` — and audited the six
`006` seams against on-disk source: seams 1, 3, 4, 5, 6 confirmed
(seam 5's dead `BoundaryRecord` stanzas counted in 9 files, not 8),
seam 2 (`immune_port.rs` `decide()`) stale/fixed on `main`. Entry 004
(branch `fix/006-rust-seams`) repaired seams 1 (single Farkas grader
in `duality.rs`, duplicate-JSON-keys refusal test added), 3
(`collect_unique_ops()` fails closed with `DUPLICATE_OPERATION`), 5a
(`verify_chain()` over every 3-stage window), and 5b (all 9 dead
`BoundaryRecord<hex>` blocks removed), and added a Seam 6 slicing
helper (`slice_inventory_for_goal()` / `compose_sliced()`, with
`MAX_COMPOSE_OPS = 4` and `MAX_COMPOSE_INPUTS = 128` intact);
post-repair offline receipts were 12/12, 84/84, 1,306/1,306 —
1,402 passed, 0 failed, exit `0`. Seam 4's four `Status::Proposed`
entries remain `Proposed`, blocked on cross-estate migrations
(`engine_operad_theory::OperadColour`, `operad_data_type.yaml` and
the Python enum, 8 `.agents/skills/*/SKILL.md` files, Python
`RuntimeAction`). These receipts are carried here as recorded in
Entries 003–004; Entry 005 did not re-run `cargo test`, and no `006`
claim is promoted by this condensation.

### V.6 What was dropped, and residuals

Deliberately dropped from the live tree (all recoverable at the
pre-deletion blobs recorded in the change log): the two runner
sources and the packet JSON (replaced by §V.3's specification and
§V.2's receipts — not by executable parity); `BAOL15_EXECUTION.md`'s
per-seam line-number source-pointer tables and duplicated receipt
prose (condensed in §V.5); and the packet's verbatim prompt texts,
which are not lost — they are extracted verbatim from
`delusional_idea/001_delusion_idea_prompt_v001.md`, which remains in
the tree. Residuals, unchanged by this condensation: live
`SPK-001-D1` dispatch (`BAOL-15` #2, fenced on Jeremy's
model/budget/seed); `Glue` equivalence with the `000` §4 calculus
(`BAOL-03`); canonical `operad_canon` copy decision
(`code/rust/protocol/` vs `src/omega_engine/operad_canon/`); Seam 4
cross-estate migrations.

---

## Claim Hygiene Summary

1. **What it supports:** (a) Live Lean compilation receipts (`4.33.0` and `4.35.0`, warning-clean) for `ReportDecoder.decoder_preserves_fibers` (zero axioms), `ReportDecoder.finite_no_decoder` (zero axioms), `DeterministicLocalPRBox.no_local_pr_box` (`[propext]`), the extracted 6-theorem `SpkUawdSnippet.lean` (5 zero-axiom + `no_upper_safe_eq` `[propext]`), and `UAWD003.lean` (13/19 zero-axiom + 6/19 `[propext]`); (b) Entry 002's executed standalone v4 host replay runner and policy-matched `SPK-001-D1` dispatch packet + validator (both re-run with exit `0` and reproduced counts in Entry 005 before their sources were retired to git history; specifications in §V); (c) Entry 003–004 offline `cargo test` receipts (`omega_operad_canon` 12/12, `omega_operads` 84/84, `pfp_operads` 1,306/1,306 after repairing Seams 1, 3, 5a, 5b and adding Seam 6 goal slicing); and (d) source-inspection-based refutations of `BottomMost`/`Seam`/`PreGenesis` as a single Lean-internal zero-axiom bottom, of GAMMA38 v1 self-rewrite/fixpoint claims, and of GAMMA38 v3 as an unseeded discovery contract.
2. **What it does not support:** It does not establish all-Lean or 200,000-file compression, does not validate any `One-Aleph` or `Omega Engine` implementation, does not decide which `operad_canon` copy is canonical (`code/rust/protocol/` vs `src/omega_engine/operad_canon/`), does not settle Seam 4's 4 cross-estate `Status::Proposed` entries, does not establish equivalence between the `Glue` local-check recast and the `000` §4 calculus, does not rule out stochastic local hidden-variable models via `DeterministicLocalPRBox.no_local_pr_box`, and does not supply a matching `SPK-001-D1` Round 1 response.
3. **Narrowest defensible claim:** As of Entry 005, all four Lean files — now all under `lean4/` — carry live compiler receipts re-verified on the condensation tree, and the retired host replay runner and `SPK-001-D1` validator passed their declared checks on re-run before retirement (§V), Seams 1, 3, 5a, and 5b of `006` are repaired with Seam 6 goal slicing added (`1,402/1,402` offline Rust tests pass), and open items remain for Seam 4 cross-estate migrations, live `SPK-001-D1` dispatch, formal `Glue` equivalence, and canonical `operad_canon` ownership.
4. **Next test needed:** Execute a policy-matched live `SPK-001-D1` Round 1 dispatch once model/budget/seed are specified, and decide whether to perform the cross-estate migrations for Seam 4's 4 `Status::Proposed` entries and choose the canonical `operad_canon` owner.

