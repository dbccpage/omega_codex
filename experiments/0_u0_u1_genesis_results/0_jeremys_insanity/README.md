# Jeremy's Insanity: From-Scratch Side-by-Side Comparison (`gemini/` vs. `glm/`)

> **Custody & Authority (`AuthorityEffect: None`):** Both folders capture **from-scratch, blind-to-repo-Lean** design drafts created before inspecting existing Lean modules in `omega_codex_1`. Neither subfolder carries operational authority or supersedes existing DAG claims.
>
> **Collection Hygiene:** No `prompt.md` or `receipts/` directory is placed at the `0_jeremys_insanity/` root so `experiments/0_u0_u1_genesis_results/verify.py` keeps the collection inventory clean.
>
> **Snapshot Status:** `gemini/` is at **`v0.4`** (hardened via Prompt 1 `ANS 1–3` plus three Prompt 2–10 sweeps — `DeepSeek`, `Batch 2`, and `Batch 3` — and compiled under Lean `4.33.0` and `4.35.0`). `glm/` holds GLM 5.3 Flash (`effort = max`) initial `v1` files (to be updated once GLM returns revised documents).

---

## 1. Directory Layout

| Side | File | Role | Status |
| --- | --- | --- | --- |
| **Gemini (`v0.4`)** | [gemini/jeremys_insanity.md](gemini/jeremys_insanity.md) | Hardened `v0.4` design, 9-mode Black-Wall taxonomy, dynamic/gluing obstructions, `HasCapacity` / $\mathrm{Cap}(g(n), B)$, `SharedCore`, path 0-cochain offset, and Lean `4.33`/`4.35` code | Current (`v0.4`) |
| **Gemini (`v0.4`)** | [gemini/jeremys_insanity.lean](gemini/jeremys_insanity.lean) | Kernel-checked core Lean 4 formalization (`35` theorems, `0 sorry`, `0` custom axioms, `0` `Classical.choice` under Lean `4.33.0` and `4.35.0`) | Verified (`v0.4`) |
| **Gemini (`v0.4`)** | [gemini/jeremys_insanity.tex](gemini/jeremys_insanity.tex) | Standalone XeLaTeX manuscript | `v0.1` snapshot (rebuild deferred until external LLM sweep finishes) |
| **Gemini (`v0.4`)** | [gemini/jeremys_insanity.pdf](gemini/jeremys_insanity.pdf) | Readable PDF rendered from `jeremys_insanity.tex` via Pandoc + MathML + headless Chrome | `v0.1` snapshot (rebuild deferred until external LLM sweep finishes) |
| **Gemini (`v0.4`)** | [gemini/CHANGELOG.md](gemini/CHANGELOG.md) | Running history of what changed (`v0.1 -> v0.2 -> v0.3 -> v0.4`), why, and which external proposals were rejected | Current (`v0.4`) |
| **GLM 5.3 Flash (`v1`)** | [glm/jeremys_insanity.md](glm/jeremys_insanity.md) | GLM 5.3 Flash (`effort = max`) v1 blind rebuild (`Part I–XII` + Decision Ledger `D1–D12`) | Initial `v1` — awaiting update |
| **GLM 5.3 Flash (`v1`)** | [glm/jeremys_insanity.lean](glm/jeremys_insanity.lean) | Standalone core Lean 4 subset-naming schedule formalization (`namespace JeremyInsanity`) | Initial `v1` (`319` lines) — awaiting update |
| **GLM 5.3 Flash (`v1`)** | [glm/jeremys_insanity_cot_incomplete.md](glm/jeremys_insanity_cot_incomplete.md) | Saved raw partial reasoning trace preceding GLM's v1 files | Reference snapshot |

---

## 2. Side-by-Side Comparison (`gemini/` `v0.4` vs. `glm/` `v1`)

| Dimension | Gemini `v0.4` (`gemini/`) | GLM 5.3 Flash `v1` (`glm/`) |
| --- | --- | --- |
| **Deliverables & Check Status** | `.md`, `CHANGELOG.md`, `jeremys_insanity.lean` (`v0.4`, `35` theorems compiled under **Lean `4.33.0` and `4.35.0`** with `0 sorry`, `0` custom axioms, `0` `Classical.choice`; `[propext]` / `[propext, Quot.sound]` only where used), plus `.tex`/`.pdf` held at `v0.1` until external LLM sweep finishes. | `.md`, incomplete CoT log, and `319`-line `jeremys_insanity.lean` targeting core Lean 4 without Mathlib (`Universe`, `pow2`, `frugal`, `greedy`, `U`, `MSS`, `diagonal`); authored as Lean 4.36.0 (`zero sorry`), not compiled locally in this session. |
| **Starting Ontology & Container Ban** | Separates object-level container freedom from Lean host bookkeeping (`Type u`, `X × X`, host `=`, substitution, `Prop`, optional partial `Option R`); local diagonal zero `ne_of_noSameness_local` avoids quantifying over completed `X`. | Begins with *"just is"* and *"$D$ = difference between is and said"*; in Lean, models a stage solely by a cumulative glyph count function `S : Nat → Nat` with `ground : S 0 = 0`, identifying `pow2 0 - 0 = 1` (`U_ground_one`) with Primitive Difference `D`. |
| **Primitive Difference & Obstruction** | Covers all three levels: static (`Obstruction`, `Black-Wall` 9-mode taxonomy), dynamic (`DynamicObstruction`, `no_static_next_predictor`, `DynamicNeedObstruction`, `no_static_next_need_decoder`), and gluing (`triangle_local_edges_valid_but_no_global_2coloring`, including injective edge reports), plus explicit `Fin 3` non-transitive & `Unit` countermodels. | Does not formalize `D`, `Z`, or report collisions in Lean. Models "backlog" arithmetically as `U u n := pow2 (u.S n) - u.S n` and derives `diagonal` over arbitrary `f : Nat → List Nat` using `List.replicate (maxLen f (pow2 s) + 1) 0`. |
| **Rule 1 (Elimination) vs. Rule 2 (Minimal Lift)** | Three mutually exclusive outcomes (`eliminate`, `minimalLift`, `stuck`) with `minimalLift_cost_unique`; finite stage capacity $\mathrm{Cap}(g(n), B)$ (`HasCapacity`, `capacity_lower_bound_of_resolves`) and `zeroCost_surj` block uncounted expression smuggling; hardened `LawfulLift` (`Fin glyphCount`, `glyphEmbed_inj`, `retract_iff`, `forget_rep` allowing fiber splitting while preserving prior distinctions). | Declares Rule 1 **vacuous** (`lift_min : ∀ n, S n + 1 ≤ S (n + 1)` hard-codes positive increments into `Universe`, so $k = 0$ same-stage gauge/redescription resolutions are excluded by definition). Models only `S (n + 1)` bounded between `S n + 1` and `2^(S n)`. |
| **`S(n)` / `g(N)` & `MSS-N`** | Separates **`S(n)`** (witness tower + constructive `fin_pigeonhole` / `cantor_no_surjection` lower bounds, acknowledging fixed-4-point greedy-tie suboptimality), **`g(N)`** (allowing multi-glyph jumps), **`MSS(N)`** (bounded stage grammar + `forget`/`retract`), and multi-observer **`Coherent` / `SharedCore`** partial bijections. | Models **`S(N)`** as cumulative glyph count constrained by `lift_cap : S (n + 1) ≤ 2^(S n)` (giving `S_one_forced : S 1 = 1`, `S_two_forced : S 2 = 2`, `S_three_range : S 3 ∈ {3, 4}`), contrasts `frugal` ($S(N)=N$) vs. `greedy` ($S(N+1)=2^{S(N)}$), and defines `MSS u n := pow2 (u.S n)` as a `Nat`. |
| **Verified Strengths** | Kernel-checked proofs across `D`/`Z` countermodels, static/dynamic (`DynamicNeedObstruction`)/gluing obstructions, anti-cheat `LawfulLift` (`zeroCost_surj`, `no_zeroCost_lift_unit_to_bool`, `rule1_elimination_nonvacuous`, `repCompat_blocks_obstruction_resolution`), `minimalLift_cost_unique` + 3-way `EvolutionStep`, constructive `fin_pigeonhole` + `HasCapacity` / `capacity_lower_bound_of_resolves` + `cantor_no_surjection`, multi-observer `Coherent` + `SharedCore` + `partial_coherent_non_total_example` + `r12_inj_with_r21_collapse_not_coherent`, `{0,1}^3` even-parity fiber shrinkage (`K=2 -> K=1`), path 0-cochain offset (`path_cochain_determined_by_diff_and_offset`), and `0` Claim Hygiene defects. | Clean self-contained `Nat`/`List` arithmetic proofs in Lean (`pow2` monotonicity, subset-naming squeeze `0 → 1 → 2 → {3, 4}`, `U_grows`, `frugal_delta`, `greedy_delta`), explicit `anti-container` audit on `N` as construction depth, and sharp `H1`/`H2`/`H3` triage for `experiments/riemann_hypo`. |
| **Audited Gaps / Defects** | Arithmetic worked `frugal` vs. `greedy` schedules remain in prose/checklists rather than mirrored as `decide` tables inside `gemini/jeremys_insanity.lean`; six Section 6 design choices await Jeremy's verdict. | Six audited prose-vs.-code defects in `v1`: (1) **frugal-backlog contradiction** (Part III / `lean#L204` claims frugality *maximizes* `U`, contradicting `U frugal = [1,1,2,5,12]` vs. `U greedy = [1,1,2,12,65520]`); (2) **`diagonal` bugs** (`List.replicate ... 0` uses glyph `0` when `s = 0`, and repeats *one* glyph longer rather than adding a fresh glyph to the alphabet); (3) **circular Rule 1 dismissal** (`lift_min` excludes $k=0$ by definition); (4) **`lift_cap` overreach** (excludes forced multi-glyph jumps such as $g(0)=1 \to g(1)=3$); (5) **conflating $2^0 - 0 = 1$ with `D`** without an actual comparison `D`/`Z`; (6) omits `D`, `Z`, obstructions, and `MSS` retractions in Lean (plus uses prose phrasing that conflicts with the repository's `Terms` convention). |
| **`experiments/riemann_hypo` Posture** | Notes structural parallel between Rule 1 (factorization/elimination inside current invariants) vs. Rule 2 (forced minimal witness lift) while explicitly deferring source claims until files are inspected. | Suspends between **H1** (same glyph ladder), **H2** (notational collision with partial sums), and **H3** (counting function $2^N - N$); lays out concrete grep-and-classify peek-day checks. |

---

## 3. Shared Ground & Open Design Decisions (Before Peeking at Existing Lean Files)

Both drafts converge on: (a) container-free object-level ontology with no ambient space, clock, or external viewer; (b) `N` indexing construction lifts rather than physical time; (c) strictly growing forced-lift inventories `g(N)` / `S(N)`; and (d) explicit testability for blind `Genesis` runs.

Before updating GLM's folder with his next revision and comparing against existing `.lean` files in `omega_codex_1`, six design choices remain open in [gemini/jeremys_insanity.md](gemini/jeremys_insanity.md#6-agreement-checklist-decide-together-before-peeking-at-existing-lean-files): `g(0)` (`0` vs `1`), joint stage budget $E_n$ cost metric, bounded-frontier branching vs. lookahead tie-breaking on minimal ties, context/patch indexing in `ExtensionClass`, the ladder driver (`Prompt 7` mechanisms), and pattern-maker placement.

---

## 4. Claim Hygiene Summary

1. **What this folder supports:** Side-by-side archival of Gemini `v0.4` (`35` kernel-checked theorems under Lean `4.33.0` and `4.35.0`, `0 sorry`, `0` custom axioms, `0` `Classical.choice`) and GLM 5.3 Flash `v1`, plus the complete `v0.1 -> v0.2 -> v0.3 -> v0.4` running history in [gemini/CHANGELOG.md](gemini/CHANGELOG.md).
2. **What it does not support:** Comparison against existing `.lean` files in `omega_codex_1` (still deferred until design alignment), completion of GLM's upcoming revision, or domain theorems inside `experiments/riemann_hypo`.
3. **Narrowest defensible claim:** Keeping `gemini/` (`v0.4`) and `glm/` (`v1`) side-by-side under `0_jeremys_insanity/` cleanly isolates the audited and kernel-verified containerless `D`/`Z`/obstruction/`LawfulLift`/`HasCapacity`/`SharedCore`/`pathDiff` framework from GLM v1's subset-naming schedule model while awaiting GLM's next revision.
4. **Next test needed:** Update `glm/` once GLM returns his revised files, rebuild `.tex`/`.pdf` after the external sweep finishes, settle the six Section 6 choices, and then inspect the repository's existing Lean spine.
