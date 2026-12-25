# Below, Above, and Outside Lean — Claim Ledger

`AuthorityEffect: None.`
**Entry:** `001` (Initial 1-to-1 claim registry)
**Date:** `2026-12-24`
**Companion Manuscript:** [paper.md](paper.md) · **Change Log:** [paper_change_log.md](paper_change_log.md)

## Status Vocabulary

| Tag | Meaning |
|---|---|
| `COMPILED_LEAN` | Compiled with `lean -DwarningAsError=true` with recorded `#print axioms` output. |
| `FINITE_PYTHON_CHECK` | Finite-carrier Python check logged in source text; not a general theorem or Lean receipt. |
| `SOURCE_INSPECTION` | Checked by reading the supplied text/excerpts without compiler execution. |
| `CONTRACT_SPEC` | Normative prompt/wire specification (`AuthorityEffect: None`; not an implemented runner). |
| `MODEL_PROPOSAL` | Unverified model output (`v=1` or `UNCOMPILED`). |
| `CONJECTURE` | Design or formalization sketch without an executed witness. |
| `UNSEEN_REPORT` | Summary referencing files absent from the 11-file boundary. |
| `REFUTED` | Claim negated by a supplied witness or source inspection. |
| `OPEN` | Unresolved obligation awaiting future work or host execution. |

## Master Claim Table (`BAOL-01`–`BAOL-15`)

| Claim ID | Status | Holds On (Terms) | Source Pointer(s) | Receipt / Verification State | Excluded Scope / Countermodel |
|---|---|---|---|---|---|
| `BAOL-01` | `SOURCE_INSPECTION` / `REFUTED` | 8 pasted Lean excerpts in `000` (no Lean executable run) | [000_deepseek_full_review.md](000_deepseek_full_review.md) §1–§4 | Inspection only; no compiler receipt | Missing estate files outside the 8 excerpts remain `[OPEN]`; `BottomMost`/`Seam`/`PreGenesis` fail bottom criteria |
| `BAOL-02` | `SOURCE_INSPECTION` | 8 pasted Lean excerpts in `000` | [000_deepseek_full_review.md](000_deepseek_full_review.md) §5 | Inspection only; no compiler receipt | Does not preclude future formalizations; Lawvere needs `SelfPairing`, ludics needs designs/cut/orthogonality, Löb/Dedekind/Brouwer need extra Terms |
| `BAOL-03` | `SOURCE_INSPECTION` / `OPEN` (narrowed Entry 002: Glue recast as replayable local checks, equivalence open) | Textual comparison of `000` §4 vs `003`/`007` ontology bans | [000_deepseek_full_review.md](000_deepseek_full_review.md) §4; [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §1 #8; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1 | Recast in the Entry 002 runner's `check_glue_recast` (specification in paper.md §V; source retired to git history in Entry 005); equivalence with `000` §4 open | Does not refute either framework; `Glue` equivalence remains unresolved |
| `BAOL-04` | `SOURCE_INSPECTION` / `REFUTED` | v1 run and FUGU outputs vs v1 contract and audits | [001_gamma38_residual_wire_v001.md](001_gamma38_residual_wire_v001.md) L801–1415; [002_gamma38_review_of_v001.md](002_gamma38_review_of_v001.md) §0.1–§0.9; [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §1 #5; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1 | Inspection only; v1 fixpoint/compression refuted | Does not discard finite Python observations `M01`–`M11` (tracked in `BAOL-05`) |
| `BAOL-05` | `FINITE_PYTHON_CHECK` | Finite Python outputs logged in `001` | [001_gamma38_residual_wire_v001.md](001_gamma38_residual_wire_v001.md) L1–800; [002_gamma38_review_of_v001.md](002_gamma38_review_of_v001.md) §0.5 | Finite-carrier log only; no Lean receipt | No general claims beyond tested finite carriers; `M11` raw cross-relation on `ℤ/6` is not full localization |
| `BAOL-06` | `SOURCE_INSPECTION` / `REFUTED` | v3 contract text vs `005`/`007` critiques | [004_gamma38_residual_wire_v003.md](004_gamma38_residual_wire_v003.md); [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §1–§2; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1 | Inspection only; open-discovery claim refuted | `A19` retained; 4→3 `Setoid` pushforward retained only as a negative control; `[cite: 22..29]` unresolved |
| `BAOL-07` | `CONTRACT_SPEC` | Declarative `gamma38-operational-research-seed-v4` specification | [003_gamma38_residual_wire_v002.md](003_gamma38_residual_wire_v002.md); [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §2 | Spec only; no executable v4 runner in 11-file set | Prose contract is not an executed gate or compression result |
| `BAOL-08` | `CONJECTURE` / `OPEN` | Design sketches in `005` §3–§5 | [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §3–§5; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1 | Unimplemented; `host_replay_minifamily_test.py` absent | 3-polygraph minimality unestablished; Čech-style LGGR is one candidate model only |
| `BAOL-09` | `CARGO_TEST_VERIFIED` / `OPEN` (Entry 004: Seams 1, 3, 5a, 5b repaired + Seam 6 goal slicing; 1,402/1,402 offline tests pass; Seam 4 `Proposed` & canonical copy open) | 11-file source boundary and `AD02` | [006_gamma38_operad_review.md](006_gamma38_operad_review.md); [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1; [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md) (`AD02`) | Entry 004 offline `cargo test`: `omega_operad_canon` 12/12, `omega_operads` 84/84, `pfp_operads` 1,306/1,306 (exit `0`); details in paper.md §V (condensed from the retired `BAOL15_EXECUTION.md` in Entry 005) | Seam 4 requires cross-estate migrations; canonical `operad_canon` copy undecided |
| `BAOL-10` | `COMPILED_LEAN` | Lean `4.35.0`, `-DwarningAsError=true`, exit `0` | [lean4/ReportDecoderFiberLaw.lean](lean4/ReportDecoderFiberLaw.lean); [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §2–§3 | Compiled receipt; zero reported axioms for both theorems | Surjectivity of `report` required for decoder on all of `R`; derives no physics |
| `BAOL-11` | `COMPILED_LEAN` | Lean `4.35.0`, `-DwarningAsError=true`, exit `0`, deterministic `f, g : Bool → Bool` | [lean4/DeterministicLocalPRBox.lean](lean4/DeterministicLocalPRBox.lean); [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §2–§3; [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md) (`CAL3`, `AD16`) | Compiled receipt; axioms: `[propext]` | Does not rule out stochastic LHV models or imply quantum theory/Tsirelson bound |
| `BAOL-12` | `CONTRACT_SPEC` | Declarative `SPK-001-D1` Round 1 contract | [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md) | Spec only; no manifest or codec supplied | No all-Lean/200k-file compression or `100×` benchmark claim supported |
| `BAOL-13` | `SOURCE_INSPECTION` / `OPEN` | Header vs JSON `derived_under_policy` check | [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md); [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md) | Inspection verified; mismatch confirmed | Zero conforming `SPK-001-D1` Round 1 responses exist in the 11-file set |
| `BAOL-14` | `MODEL_PROPOSAL` / `OPEN` | Two `SPK-001-UAWD` JSON model proposals (`Flint 1.1`, `Gemini 4 Helium Extra High`) | [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md) | Proposal unverified; embedded 6-theorem Lean snippet compiled Entry 002 ([lean4/SpkUawdSnippet.lean](lean4/SpkUawdSnippet.lean), 5 zero-axiom + 1 `[propext]`, both Lean lanes; relocated from `baol15_execution/lean/` in Entry 005) | Not a `SPK-001-D1` response; no Raw IR execution log |
| `BAOL-15` | `OPEN` (Entry 002–003: #1/#3/#5 executed, #2 prepared+fenced, #4 recast; see paper.md §V and paper_change_log.md Entry 005) | Synthesis of unresolved gaps across Table 1 of `paper.md` | [003_gamma38_residual_wire_v002.md](003_gamma38_residual_wire_v002.md) §4; [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) §5; [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) §1; [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md); [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md) | Open obligation register (5 items) | Tracking obligations does not discharge them |

## Compiled Lean Receipt Register

- **Files:** [lean4/ReportDecoderFiberLaw.lean](lean4/ReportDecoderFiberLaw.lean), [lean4/DeterministicLocalPRBox.lean](lean4/DeterministicLocalPRBox.lean) (split 2026-12-24 from `OperationalAndRound003.lean`; namespaces `Operational`→`ReportDecoder`, `Round003`→`DeterministicLocalPRBox`, theorem names unchanged)
- **Command:** `lean -DwarningAsError=true <each file>` (Entry 001 receipt was the pre-split path on Lean 4.35.0; Entry 002 re-verified both files under Lean 4.33.0 and 4.35.0, exit `0`, zero warnings)
- **Toolchain:** `Lean (version 4.35.0, x86_64-w64-windows-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`
- **Exit Status:** `0` (zero warnings)
- **Exact Output:**
  - `'ReportDecoder.decoder_preserves_fibers' does not depend on any axioms`
  - `'ReportDecoder.finite_no_decoder' does not depend on any axioms`
  - `'DeterministicLocalPRBox.no_local_pr_box' depends on axioms: [propext]`

### Entry 005 re-verification and relocation receipt (2026-12-25)

- **Files:** all four `lean4/` files — the two above plus [lean4/SpkUawdSnippet.lean](lean4/SpkUawdSnippet.lean) (31 declarations / 7 theorems) and [lean4/UAWD003.lean](lean4/UAWD003.lean) (36 declarations / 19 theorems, `namespace UAWD003`), relocated this entry from the retired `baol15_execution/lean/` (snippet byte-identical except header pointer + relocation note; `UAWD003.lean` byte-identical, blob `b0416a0ef3`).
- **Command:** `lean -DwarningAsError=true <each file>` standalone, plus a joint co-elaboration of all four files in one environment (test harness only; `UAWD003`'s redundant `import Init` hoisted there — each file compiles as-is standalone).
- **Toolchains:** Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Lean 4.33.0 (commit `d8b18978322de05a8f3dba51ef03cf5461676c17`), x86_64-unknown-linux-gnu. Exit `0`, zero warnings, both toolchains, standalone and joint.
- **Exact Output (identical on both toolchains):** the three calibration footprints above; `'mSep_roundtrip'`, `'mCol_no_recovery'`, `'mSep_not_iso_mCol'`, `'mSep_not_iso_mSwap'`, `'mCol_not_iso_mSwap'` do not depend on any axioms; `'no_upper_safe_eq' depends on axioms: [propext]` (in-file audit covers exactly these 6; auxiliary theorem `twoNe` is not in the audit block, as in PR #1619); `UAWD003` — 13 theorems do not depend on any axioms (`collapse_nonvacuous` … `lowering_wf`), 6 depend on `[propext]` (`lowering_observes`, `forget_eval`, `residual_eval`, `readback_eval`, `stuck_representable`, `read_pub_stuck`), audit block covering all 19 theorems exactly once.
- **Census:** repo-wide search found no competing Lean owner for any moved declaration and no importer of either moved file; no `sorry`/`axiom`/`admit` in any of the four files.

## Quarantined, Uncompiled, and Mismatched Material Register

| Artifact / Item | Category | Disposition |
|---|---|---|
| [006_gamma38_operad_review.md](006_gamma38_operad_review.md) (`operad_canon`, `omega-operads`, `pfp_operads`, `[cite: 44..46]`) | `CARGO_TEST_VERIFIED` (Entry 004) | Tracked under `BAOL-09`; Seams 1, 3, 5a, 5b repaired + Seam 6 goal slicing added (`1,402/1,402` offline tests pass); Seam 4 `Proposed` and canonical copy open. |
| "The Cosmos Without a Container?" HTML and parity-cycle benchmark claims referenced in `007` / `delusional_idea/001` | `UNSEEN_REPORT` | Not supplied inside the 11-file set; benchmark ratios and physical-ontology claims remain `OPEN`. |
| [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md) (`derived_under_policy: SPK-001-UAWD`) | Policy mismatch | Tracked in `BAOL-13`; does not answer `SPK-001-D1`. |
| 6-theorem Lean 4 snippet (`mSep_roundtrip` .. `no_upper_safe_eq`) in [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md) | `COMPILED_LEAN` (Entry 002) | Extracted to `baol15_execution/lean/SpkUawdSnippet.lean` (Entry 002), relocated to [lean4/SpkUawdSnippet.lean](lean4/SpkUawdSnippet.lean) in Entry 005 and re-verified there; exit `0` warning-clean after 3 labelled linter repairs, Lean 4.33.0 + 4.35.0; 5 zero-axiom, `no_upper_safe_eq` `[propext]`. |
| 8 Lean excerpts audited in [000_deepseek_full_review.md](000_deepseek_full_review.md) | `UNCOMPILED` / `SOURCE_INSPECTION` | Tracked in `BAOL-01`–`BAOL-03`; no compiler output supplied inside the 11-file set. |

## Claim Hygiene Summary

1. **What it supports:** Exact 1-to-1 tracking of `BAOL-01`–`BAOL-15` with distinct epistemic tags, verified Lean `4.33.0`/`4.35.0` receipts for the two `lean4/` calibration files and `SpkUawdSnippet.lean`, executed Entry 002 Python controls (host replay runner, `SPK-001-D1` validator; re-run and reproduced in Entry 005, sources retired to git history, specifications in paper.md §V), and Entry 003–004 offline `cargo test` receipts (`1,402/1,402` post-repair).
2. **What it does not support:** Does not settle Seam 4's 4 cross-estate `Status::Proposed` entries, decide canonical `operad_canon` ownership, supply a `SPK-001-D1` Round 1 response, establish `Glue` equivalence with `000` §4, or derive physical ontology from finite models.
3. **Narrowest defensible claim:** As of Entry 004, `BAOL-10`, `BAOL-11`, and the extracted 6-theorem snippet inside `BAOL-14` carry live Lean receipts, `BAOL-09` records repaired Seams 1, 3, 5a, 5b plus Seam 6 goal slicing (`1,402/1,402` offline Rust tests pass), while Seam 4 cross-estate migrations, live `SPK-001-D1` dispatch (`BAOL-13`/`BAOL-15` #2), `Glue` equivalence (`BAOL-03`), and canonical `operad_canon` ownership remain open.
4. **Next test needed:** Execute a policy-matched `SPK-001-D1` Round 1 dispatch once model/budget/seed are specified, and decide whether to run Seam 4's cross-estate migrations and choose the canonical `operad_canon` copy.

