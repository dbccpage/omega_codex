# Running Change Log — `0_jeremys_insanity/gemini/`

Tracks every revision to Gemini's from-scratch containerless universe design before comparing against existing repository `.lean` files (`AuthorityEffect: None`).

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
