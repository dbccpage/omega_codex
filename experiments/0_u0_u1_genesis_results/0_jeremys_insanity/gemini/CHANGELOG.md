# Running Change Log — `0_jeremys_insanity/gemini/`

Tracks every revision to Gemini's from-scratch containerless universe design before comparing against existing repository `.lean` files (`AuthorityEffect: None`).

---

## `v0.3` — 2026-12-05 (External Batch 2 Prompts 2–10 Audit + Capacity/Core Mechanization)

### Triggers
- Second external LLM sweep (`Batch 2`, Prompts 2–10) reviewing Black-Wall failure modes, dynamic/cone obstructions, Rule-1 capacity bounds, `LawfulLift` `Unit → Bool` zero-cost smuggling, 4-point greedy-tie suboptimality, Cantor internal ladder drivers, multi-observer `SharedCore`, `EvolutionStep`, and cross-domain fiber limits.

### Accepted & Hardened Changes
1. **Expanded Black-Wall taxonomy to 9 failure modes (`Prompt 2 Batch 2`):** Separated Mode 8 (**Report / target space mismatch**, $P$ vs. $Y$ without $h : P \to Y$) and Mode 9 (**Stale / delayed report**, temporal decoupling).
2. **Added `DynamicNeedObstruction` (`Prompt 3 Batch 2`):** Mechanized `no_static_next_need_decoder` alongside `no_static_next_predictor` when current reports and needs agree while post-action needs split.
3. **Closed `Unit → Bool` zero-cost smuggling in `LawfulLift` (`Prompt 5 Batch 2`):** Added `zeroCost_surj : addedGlyphs = 0 → Function.Surjective embed`, plus Lean theorems `no_zeroCost_lift_unit_to_bool`, `rule1_elimination_nonvacuous` (showing Rule-1 cost-`0` elimination stays inhabited via unused `Bool` capacity), `repCompat_blocks_obstruction_resolution`, and `minimalLift_rules_out_zero_cost`.
4. **Mechanized constructive finite pigeonhole & internal Cantor driver (`Prompts 4 & 7`):** Added constructive `fin_pigeonhole` (`0` classical axioms), `bounded_capacity_forces_obstruction`, and `cantor_no_surjection` (`P → (P → Bool)`), paired with an explicit capacity bound $\mathrm{Cap}(g(n), B)$.
5. **Replaced Section 3 greedy-tie example (`Prompt 6`):** Switched to the `preservesPrior`-respecting fixed-4-point pairwise-separation witness (`{a, b, c, d}`, collapsed `Rep_0`, Stage-0 `{a ≠ b, c ≠ d}` ties `{a,c}|{b,d}` vs. `{a,d}|{b,c}`, Stage-1 `a ≠ c` costing `2` vs. `1`) while distinguishing total functions `Need_0 : X → Y` (unique coarsest refinement) from pairwise separation demands.
6. **Hardened Multi-Observer `SharedCore` & Cross-Domain Contrasts (`Prompts 8 & 10`):** Added the internal distinction test, `SharedCore`, `sharedCore_fst_inj`, `sharedCore_snd_inj`, and `partial_coherent_non_total_example`, plus conductor $d \mid m$ Dirichlet examples and $H^1(C_3) \neq 0$ graph cochain obstructions alongside CHSH/Bell ($2\sqrt{2} > 2$).
7. **Maintained deferred `.tex`/`.pdf` hold:** Per user instruction, `jeremys_insanity.tex` and `jeremys_insanity.pdf` remain held at `v0.1` until all external LLM responses are incorporated.

### Explicitly Rejected / Corrected Suggestions (And Why)
| Source | Suggested Change | Reason Rejected / Corrected |
| --- | --- | --- |
| **Batch 2 (Prompt 3)** | Define obstruction as non-surjectivity of $\mathrm{Hom}(P_n, Y) \to \mathrm{Cone}(\mathrm{Need} \circ D)$. | **Wrong variance/direction:** Precomposition with $\mathrm{Rep}_n$ maps decoders $d : P_n \to Y$ forward to compatible assignments over $X$, whereas `Cone(Need ∘ D)` maps *out* of $D$ without placing `Need` inside the image of $(-) \circ \mathrm{Rep}_n$; kept the pullback/factorization formulation `d ∘ Rep_n = Need`. |
| **Batch 2 (Prompt 4)** | Bound Rule-1 stage capacity via $\lvert\mathrm{Expr}_n\rvert \le \lvert G_n\rvert^B$. | **Off-by-formula count:** Fails already on unary words of length $\le B$ for $\lvert G_n\rvert = 1$ ($B + 1 > 1^B$ for $B \ge 1$) and on bounded-depth trees; replaced by explicit structural budget $\mathrm{Cap}(g(n), B)$. |
| **Batch 2 (Prompts 5 & 9)** | Add `repCompat : ∀ x, S'.rep x = embed (S.rep x)` to `LawfulLift`. | **Second independent recurrence of Cheat 3:** Formally refuted in Lean (`repCompat_blocks_obstruction_resolution`); keeps `forget_rep` instead. |
| **Batch 2 (Prompt 6)** | Resolve $r_1=\{a,b\}, r_2=\{c,d\}$ by merging $\{a,d\} \mapsto s$ and $\{b\} \mapsto r_1, \{c\} \mapsto r_2$. | **Violates `preservesPrior`:** Merging $a \in r_1$ and $d \in r_2$ onto one label $s$ erases prior separation $r_1 \neq r_2$; replaced with collapsed `Rep_0 = const r` + pairwise separation demands. |
| **Batch 2 (Prompt 8)** | Present $P_1=\{p\}, P_2=\{q_1,q_2\}$ ($r_{12}(p)=\mathrm{some}\; q_1, r_{21}(q_2)=\mathrm{none}$) as a failure of partial `Coherent`. | **Confuses partial coherence with totality:** Formalized `partial_coherent_non_total_example` showing it satisfies `Coherent t` and fails only total alignment on $q_2$. |
| **Batch 2 (Prompt 9)** | Type `Stage X : Type (max u v)`. | **Universe level off by 1:** `Expr : Type v` sits in `Type (v + 1)`, so `Stage X : Type (max u (v + 1))` (already fixed in `v0.2`). |

---

## `v0.2` — 2026-12-05 (Adversarial Prompt 1–10 Hardening + Kernel-Checked Lean 4)

### Triggers
- Prompt 1 (`ANS 1–3`) answers targeting hidden containers and `(X, D, Z)` boundary failures.
- Prompts 2–10 (`DeepSeek`) answers targeting Black-Wall extensions, dynamic/gluing obstructions, Rule 1 hidden costs, `LawfulLift` cheats, greedy-tie suboptimality, infinite-ladder drivers, multi-observer coherence, `EvolutionStep` edge cases, and cross-domain fiber limits.

### Accepted & Hardened Changes
1. **Separated object-level container freedom from Lean host bookkeeping (`Prompt 1 ANS 1–3`):** Explicitly listed `Type u`, `X × X`, host `=`, substitution, `Prop`, and `Option R` / witness-carrying `R → Type w` as declared host terms in Section 1.
2. **Weakened diagonal zero from global `∀ p` to local endpoint `Z(D(x, x))` (`Prompt 1 ANS 3`):** Added `ne_of_noSameness_local` so inferring `x ≠ y` does not quantify over a completed totality `X`; added explicit countermodels `diag_zero_failure_countermodel` and `non_transitive_blocks_quotient`.
3. **Expanded Black-Wall check to a 7-mode taxonomy (`Prompt 2 DeepSeek`):** Documented partial/missing reads, noisy tolerance, nondeterministic runs, context drift, and mismatched observer rules `(D_1, D_2)`.
4. **Generalized Obstructions to Dynamic & Gluing regimes (`Prompt 3 DeepSeek`):** Added `DynamicSystem`, `DynamicObstruction`, `no_static_next_predictor`, `triangle_local_edges_valid_but_no_global_2coloring`, and the structure-preserving decoder formulation.
5. **Bounded Rule 1 via Stage Budget $E_n$ (`Prompt 4 DeepSeek`):** Documented hidden costs (word length, tree depth, delimiters, reader counter state) so unbounded `a, aa, aaa` strings cannot trivially absorb all finite demands at cost `0`.
6. **Hardened `Stage` & `LawfulLift` against all three cheats (`Prompt 5 DeepSeek`, refined):**
   - Inventory fixed directly as `Fin glyphCount` with injective `glyphEmbed` (closes Cheat 1).
   - Added exact biconditional `retract_iff : ∀ e' e, retract e' = some e ↔ embed e = e'`, deriving `sectionLaw`, `embed_inj`, and `retract_off_image_none` (closes Cheat 2).
   - Replaced `S.rep x != S.rep y` (Boolean `!=`) with propositional `≠` and declared explicit universes `u, v, w` (`Stage : Type (max u (v + 1))`).
7. **Added `stuck` constructor and mutual-exclusivity proofs on `EvolutionStep` (`Prompt 9 DeepSeek`):** Distinguishes unresolvable demands from finite lifts (`eliminate_not_minimalLift`, `stuck_not_resolvable`).
8. **Added greedy-tie suboptimality witness (`Prompt 6 DeepSeek`):** Added the 4-point example (`a, b, c` + arriving `d`) showing two cost-`1` minimal lifts diverge at the next step ($g_A = g_n + 1$ vs. $g_B = g_n + 2$).
9. **Added Multi-Observer `PartialTranslation` & `Coherent` (`Prompt 8 DeepSeek`):** Formalized `r12 p = some q ↔ r21 q = some p`, injectivity lemmas, and countermodel `one_way_round_trip_not_coherent`.
10. **Added Cross-Domain Fiber Contrasts (`Prompt 10 DeepSeek`) & Ladder Drivers (`Prompt 7`):** Formalized `even_parity_code_injective_on_first_two` ($K=2 \to K=1$), contrasted with CHSH/PR-box local-pass / global-fail correlators, and added explicit stalling counterexamples for all three ladder mechanisms.
11. **Standalone Lean 4 verification (`jeremys_insanity.lean`):** Elaborated cleanly under Lean `4.33.0` and `4.35.0` (core only, `0 sorry`, `0` custom axioms).
12. **Deferred `.tex`/`.pdf` rebuild:** Per user instruction, `jeremys_insanity.tex` and `jeremys_insanity.pdf` remain at their `v0.1` snapshot until all external LLM responses are incorporated.

### Explicitly Rejected Suggestions (And Why)
| Source | Suggested Change | Reason Rejected / Replacement |
| --- | --- | --- |
| **DeepSeek (Prompt 5 Cheat 3)** | Add `repCompat : S'.rep x = embed (S.rep x)` to `LawfulLift`. | **Breaks lifting:** if `S.rep x = S.rep y`, forcing `S'.rep x = embed (S.rep x) = embed (S.rep y) = S'.rep y` prevents `S'.rep` from **ever** splitting a collapsed fiber! **Replaced by** projection `forget : S'.Expr → S.Expr` + `forget_rep : ∀ x, forget (S'.rep x) = S.rep x`, which derives `preservesPrior` while letting `S'.rep` resolve collisions. |
| **Prompt 1 (`ANS 3`)** | Require `R` to carry a distinguished element `0 ∈ R` so `Z(r) ↔ r = 0`. | **Over-constrained:** `Z : R → Prop` is an abstract predicate/subset on `R` (`ANS 1`), needing no chosen `0 ∈ R`. |

---

## `v0.1` — 2026-12-05 (Initial Blind Draft)
- Created initial containerless `(X, D, Z)` design, Black-Wall / Blue-Red check, report-fiber Obstruction definition, Rule 1 (`eliminate`) vs. Rule 2 (`minimalLift`), uncompiled Lean 4 blueprint, and Section 6 Agreement Checklist in `.md`, `.tex`, and rendered `7`-page `.pdf`.
