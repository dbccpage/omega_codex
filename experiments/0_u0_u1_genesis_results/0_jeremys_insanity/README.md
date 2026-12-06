# Jeremy's Insanity: From-Scratch Side-by-Side Comparison (`gemini/` vs. `glm/`)

> **Custody & Authority (`AuthorityEffect: None`):** Both folders capture **from-scratch, blind-to-repo-Lean** design drafts created before inspecting existing Lean modules in `omega_codex_1`. Neither subfolder carries operational authority or supersedes existing DAG claims.
>
> **Collection Hygiene:** No `prompt.md` or `receipts/` directory is placed at the `0_jeremys_insanity/` root so `experiments/0_u0_u1_genesis_results/verify.py` keeps the collection inventory clean.
>
> **Snapshot Status:** `gemini/` holds the initial from-scratch Gemini draft (`.md`, `.tex`, and rendered `.pdf`). `glm/` holds GLM 5.3 Flash (`effort = max`) initial v1 files (to be updated once GLM returns revised documents).

---

## 1. Directory Layout

| Side | File | Role | Status / Size |
| --- | --- | --- | --- |
| **Gemini** | [gemini/jeremys_insanity.md](gemini/jeremys_insanity.md) | From-scratch prose, equations, Lean 4 type blueprint, and 6 open design choices | Initial blind draft (`18,173` bytes) |
| **Gemini** | [gemini/jeremys_insanity.tex](gemini/jeremys_insanity.tex) | Standalone XeLaTeX-formatted manuscript | Checked UTF-8 (`20,303` bytes; zero forbidden hype/`Terms` words) |
| **Gemini** | [gemini/jeremys_insanity.pdf](gemini/jeremys_insanity.pdf) | 7-page readable PDF rendered from `jeremys_insanity.tex` via Pandoc + MathML + headless Chrome | Visually verified (`524,246` bytes; `0` missing/replacement chars) |
| **GLM 5.3 Flash** | [glm/jeremys_insanity.md](glm/jeremys_insanity.md) | GLM 5.3 Flash (`effort = max`) v1 blind rebuild (`Part I–XII` + Decision Ledger `D1–D12`) | Initial v1 snapshot (`29,587` bytes) — awaiting GLM update |
| **GLM 5.3 Flash** | [glm/jeremys_insanity.lean](glm/jeremys_insanity.lean) | Standalone core Lean 4 subset-naming schedule formalization (`namespace JeremyInsanity`) | Initial v1 snapshot (`12,394` bytes, `319` lines) — awaiting GLM update |
| **GLM 5.3 Flash** | [glm/jeremys_insanity_cot_incomplete.md](glm/jeremys_insanity_cot_incomplete.md) | Saved raw partial reasoning trace preceding GLM's v1 files | Reference snapshot (`189,788` bytes) |

---

## 2. Side-by-Side Comparison (`gemini/` vs. `glm/` v1)

| Dimension | Gemini (`gemini/`) | GLM 5.3 Flash v1 (`glm/`) |
| --- | --- | --- |
| **Deliverables & Check Status** | `.md`, XeLaTeX `.tex`, and visually inspected `7`-page `.pdf`; contains a fresh Lean 4 design sketch (`namespace JeremysInsanity`) that has **not yet been Lean-elaborated** (intentionally deferred until Section 6 design choices settle). | `.md`, incomplete CoT log, and `319`-line `jeremys_insanity.lean` targeting core Lean 4 without Mathlib (`Universe`, `pow2`, `frugal`, `greedy`, `U`, `MSS`, `diagonal`); authored as Lean 4.36.0 (`zero sorry`), not compiled locally in this workspace session. |
| **Starting Ontology & Container Ban** | Begins with no ambient $\mathbb{R}^d$, no clock, and no outside viewer; starts from offered domain $X$, comparison $D : X \to X \to R$, and zero predicate $Z : R \to \mathrm{Prop}$ acting only on explicit **`Terms`** between pattern-makers. | Begins with *"just is"* and *"*$D$ = difference between is and said"*; in Lean, models a stage solely by a cumulative glyph count function `S : Nat → Nat` with `ground : S 0 = 0`, identifying `pow2 0 - 0 = 1` (`U_ground_one`) with Primitive Difference `D`. |
| **Primitive Difference & Obstruction** | Defines $\mathrm{Sameness}_{D,Z}(x,y) := Z(D(x,y))$ and $\mathrm{NoSameness}$, shows `ne_of_noSameness` needs diagonal zero, shows dual separated targets obstruct a single collapsed report (`Black-Wall / Blue-Red`), and defines **Obstruction** at stage $n$ as a report-fiber collision $\exists x,y,\;\mathrm{Rep}_n(x)=\mathrm{Rep}_n(y)\wedge\mathrm{Need}(x)\neq\mathrm{Need}(y)$. | Does not formalize `D`, `Z`, or report collisions in Lean. Models "backlog" arithmetically as `U u n := pow2 (u.S n) - u.S n` and derives `diagonal` over arbitrary `f : Nat → List Nat` using `List.replicate (maxLen f (pow2 s) + 1) 0`. |
| **Rule 1 (Elimination) vs. Rule 2 (Minimal Lift)** | Keeps both moves live via `inductive EvolutionStep`: `.eliminate` resolves the collision within $G_n$ (`addedGlyphs = 0`) while preserving prior separations; `.minimalLift` adds the smallest $k \ge 1$ fresh glyphs resolving the demand in an explicit `ExtensionClass`, plus an embedding/partial-retraction (`retract (embed e) = some e`, returning `none` / `NON_DESCENT` off-image). | Declares Rule 1 **vacuous** (`lift_min : ∀ n, S n + 1 ≤ S (n + 1)` hard-codes positive increments into `Universe`, so $k = 0$ same-stage gauge/redescription resolutions are excluded by definition). Models only `S (n + 1)` bounded between `S n + 1` and `2^(S n)`. |
| **`S(n)` / `g(N)` & `MSS-N`** | Separates **`S(n)`** (witness tower tracking each forced lift $k_n \ge 1$ and why cheaper repairs $< k_n$ fail), **`g(N)`** $= g(0) + \sum_{i=1}^N k_i$ (allowing single-lift jumps $k_n \ge 2$ when forced by report grammar `Terms`), and **`MSS(N)`** (syntax, expressions $P_n$, reports, and old-stage retractions $\widehat{r}_{n-1}$). | Models **`S(N)`** as cumulative glyph count constrained by `lift_cap : S (n + 1) ≤ 2^(S n)` (giving `S_one_forced : S 1 = 1`, `S_two_forced : S 2 = 2`, `S_three_range : S 3 ∈ {3, 4}`), contrasts `frugal` ($S(N)=N$) vs. `greedy` ($S(N+1)=2^{S(N)}$), and defines `MSS u n := pow2 (u.S n)` as a `Nat`. |
| **Verified Strengths** | Preserves exact `D`/`Z` roots, black-wall vs. dual-target incompatibility, Rule 1 vs. Rule 2 symmetry/frugality, multi-glyph jumps ($k \ge 2$ under fixed-width report grammars), section/partial-retraction preservation, strict `Terms` discipline, and `0` Claim Hygiene defects. | Clean self-contained `Nat`/`List` arithmetic proofs in Lean (`pow2` monotonicity, subset-naming squeeze `0 → 1 → 2 → {3, 4}`, `U_grows`, `frugal_delta`, `greedy_delta`), explicit `anti-container` audit on `N` as construction depth, and sharp `H1`/`H2`/`H3` triage for `experiments/riemann_hypo`. |
| **Audited Gaps / Defects** | Lean sketch in Section 5 is uncompiled until Section 6 design choices (such as `g(0)` and `ExtensionClass` structure) are finalized; lacks concrete arithmetic worked tables like GLM's `frugal` vs. `greedy` computations. | Six audited prose-vs.-code defects in v1: (1) **frugal-backlog contradiction** (Part III / `lean#L204` claims frugality *maximizes* `U`, contradicting `U frugal = [1,1,2,5,12]` vs. `U greedy = [1,1,2,12,65520]`); (2) **`diagonal` bugs** (`List.replicate ... 0` uses glyph `0` when `s = 0`, and repeats *one* glyph longer rather than adding a fresh glyph to the alphabet); (3) **circular Rule 1 dismissal** (`lift_min` excludes $k=0$ by definition); (4) **`lift_cap` overreach** (excludes forced multi-glyph jumps such as $g(0)=1 \to g(1)=3$); (5) **conflating $2^0 - 0 = 1$ with `D`** without an actual comparison `D`/`Z`; (6) omits `D`, `Z`, obstructions, and `MSS` retractions in Lean (plus uses prose phrasing that conflicts with the repository's `Terms` convention). |
| **`experiments/riemann_hypo` Posture** | Notes structural parallel between Rule 1 (factorization/elimination inside current invariants) vs. Rule 2 (forced minimal witness lift) while explicitly deferring source claims until files are inspected. | Suspends between **H1** (same glyph ladder), **H2** (notational collision with partial sums), and **H3** (counting function $2^N - N$); lays out concrete grep-and-classify peek-day checks. |

---

## 3. Shared Ground & Open Design Decisions (Before Peeking at Existing Lean Files)

Both drafts converge on: (a) container-free ontology with no ambient space, clock, or external viewer; (b) `N` indexing construction lifts rather than physical time; (c) strictly growing forced-lift inventories `g(N)` / `S(N)`; and (d) explicit testability for blind `Genesis` runs.

Before updating GLM's folder with his next revision and comparing against existing `.lean` files in `omega_codex_1`, the following six choices remain open:

1. **Ground inventory `g(0)` (`S(0)`):** Start at `0` (empty before any mark) or `1` (one inert mark `<>` supplying zero carrier distinctions until `Terms` are supplied)?
2. **Rule 1 (`eliminate` at cost `0`) vs. append-only:** Retain Rule 1 as a live cost-`0` resolution inside existing glyphs (preserving prior distinctions), or restrict to strictly positive lifts?
3. **Minimal-lift cost cap:** Allow forced jumps $k_{n+1} > 2^{g(n)} - g(n)$ when report-grammar `Terms` demand it (e.g., `g(0)=1` to `3` one-glyph reports gives $g(1)=3$), or impose a subset-naming cap `lift_cap`?
4. **What counts toward `+1` cost:** Primitive glyph types only, or explicit grammar/delimiter/reader additions inside `ExtensionClass`?
5. **Tie-breaking vs. branching:** Keep all non-isomorphic minimal `MSS-(n+1)` realizations when lifts tie in cost, or pick one via a secondary symmetry/arity rule?
6. **Context/patch indexing & driver of $N \to N+1$:** Carry explicit context indices for local-pass / global-fail obstructions (cycles, CHSH), and specify whether fresh items, self-description, or changing contexts drive the countable ladder.

---

## 4. Claim Hygiene Summary

1. **What this folder supports:** Side-by-side archival of both blind, from-scratch drafts (`gemini/` and `glm/` v1), an exact record of audited strengths and prose-vs.-code discrepancies in GLM v1, and explicit open design choices ahead of GLM's revision.
2. **What it does not support:** Comparison against existing `.lean` files in `omega_codex_1` (deferred until design alignment), Lean elaboration of Gemini's Section 5 sketch, or empirical/mathematical claims inside `experiments/riemann_hypo`.
3. **Narrowest defensible claim:** Keeping `gemini/` and `glm/` side-by-side under `0_jeremys_insanity/` preserves exact source bytes and cleanly contrasts Gemini's `D`/`Z`/report-fiber/retraction blueprint against GLM v1's core Lean `Nat` subset-naming schedule model while awaiting GLM's updated revision.
4. **Next test needed:** Add GLM's updated markdown and Lean files into `glm/` when returned, run `lean` compilation checks on the revised Lean file(s) and updated Gemini core, and then reconcile the agreed design against the repository's existing Lean spine.
