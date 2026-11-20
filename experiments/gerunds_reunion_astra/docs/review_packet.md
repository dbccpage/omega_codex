# Calculus of Gerunds — Astra 6.2 Review Packet (`G00` Coordinator Summary, Final Consolidated Edition)

**Experiment directory:** `experiments/gerunds_reunion_astra/`  
**Source document:** `C:\Users\a343o\Downloads\gerunds_reunion_master_notes_and_astra_prompts.md` (`sha256: 27f8117a0bdceb750281027a72612cb81a2e5cc5376662063a9c0efd928cdd6d`)  
**Repository baseline supplied:** `omega_codex@40baab7b09c37182eba90b447afddadae48c2daa` (plus pinned Neon Wave 1/2 commits `57939fb5`, `c3704b8b`, `41ef3500` in `G07_pinned_neon`; no DAG or tracked files modified; repository audit status is **SUPPLIED-EXCERPT AUDIT**, not a fresh Lean kernel build)  
**Manifest & Finite Receipts:** [`run_manifest.json`](run_manifest.json), [`finite_verification_receipt.json`](finite_verification_receipt.json), [`g04_g07_and_neon_receipt.json`](g04_g07_and_neon_receipt.json)

---

## Run Execution Log (Observed OpenAI `/v1/responses` Receipts)

| Prompt | Role | Actual Model | Actual Effort | Status | Input Tokens | Output Tokens (Reasoning) | Elapsed (s) | Output File |
|---|---|---|---|---|---:|---:|---:|---|
| `G01` | Source, meaning, and physical contract | `gpt-6.2-astra` | `xhigh` | `completed` | 19,810 | 12,554 (6,643) | 283.39 | [`G01_output.md`](G01_output.md) |
| `G02` | One constructive candidate for occurring and participating | `gpt-6.2-astra` | `max` | `completed` | 11,369 | 24,140 (18,467) | 688.99 | [`G02_output.md`](G02_output.md) |
| `G03` | Independent challenge and first decision | `gpt-6.2-astra` | `max` | `completed` | 23,136 | 21,572 (16,954) | 534.28 | [`G03_output.md`](G03_output.md) |
| `G03_addendum` | Focused G03 challenge (per `REVIEW_G01_G03.md` §9) | `gpt-6.2-astra` | `max` | `completed` | 14,388 | 22,514 (17,035) | 536.10 | [`G03_addendum_output.md`](G03_addendum_output.md) |
| `G04` | Manually checked finite collision counterexample | `gpt-6.2-astra` | `xhigh` | `completed` | 25,818 | 7,060 (5,848) | 172.38 | [`G04_output.md`](G04_output.md) |
| `G05` | Bell–CHSH as the next controlled extension | `gpt-6.2-astra` | `xhigh` | `completed` | 17,951 | 13,329 (7,318) | 317.31 | [`G05_output.md`](G05_output.md) |
| `G06` | Focused review of presence, manner, and unity | `gpt-6.2-astra` | `max` | `completed` | 15,870 | 27,859 (23,532) | 708.40 | [`G06_output.md`](G06_output.md) |
| `G06_followup` | Tonal bridge & two-look card decision note (796 words) | `gpt-6.2-astra` | `max` | `completed` | 23,089 | 25,460 (24,202) | 571.90 | [`G06_followup_output.md`](G06_followup_output.md) |
| `G07` | Baseline programme comparison (before Neon pin) | `gpt-6.2-astra` | `xhigh` | `completed` | 37,334 | 11,869 (6,420) | 270.63 | [`G07_output.md`](G07_output.md) |
| `G07_pinned_neon` | Pinned Neon `N1..N4` comparison & ticket | `gpt-6.2-astra` | `xhigh` | `completed` | 43,645 | 14,984 (7,129) | 331.10 | [`G07_pinned_neon_output.md`](G07_pinned_neon_output.md) |

---

## Independent Finite Verification (`finite_verification_receipt.json` & `g04_g07_and_neon_receipt.json`)

1. **`REVIEW_G01_G03.md` §4 & `G03_addendum` checks (`finite_verification_receipt.json`, `all_passed`):**
   - `32/32` canonical Boolean cases pass \(\chi(g \circ f; u, w) = \chi(f; u, v) \oplus \chi(g; v, w)\) (bijective alignments, shared middle \(v\)).
   - `32/32` canonical Boolean cases pass reindexing invariance \(\chi(p_v \circ f \circ p_u^{-1}; p_u(s_u), p_v(s_v)) = \chi(f; s_u, s_v)\).
   - Both counterexamples (non-bijective \(g\), changed middle \(v' \ne v\)), `8/8` enriched-report concordance cases, and `G04`'s 3-row collision (`exact_decoder_exists = false`) pass.
2. **Two-look card, `G04`–`G07`, & Neon passage-map checks (`g04_g07_and_neon_receipt.json`, `all_passed: true`):**
   - **Two-look figure/foil card:** across all `25` ordered pairs `(o_1, o_2)` from the 5 per-look states `{SelL_FoilR, SelR_FoilL, ChoseL_NoFoil, ChoseR_NoFoil, Unlicensed_Nonselective}` under pre-fixed identity alignment, `4` pairs yield `Some(0/1)` and `21` yield `None`; the `(word_1, word_2) = ("L", "R")` fibre contains `4` pairs colliding between `Some(1)` and `None` (`exact_word_pair_decoder_exists = false`); adding the per-look `bit_foil` bit restores exact decoding across all 25 pairs.
   - **`G06` tonal bridge:** confirms the 3 outcomes under fixed entry premises (`ConspicuousByPaleness`, `ConspicuousOnlyByOutline`, `NoWarrantedJudgement`) and 1-bit foil enrichment (`foil_bit_repairs_predicted_sign = true`).
   - **`G04` positive control:** confirms a 1-bit tag repairs the `2` source-present rows and a 3-valued (`2`-bit) tag `s in {L, R, Empty}` repairs all `3/3` rows.
   - **`G05` CHSH checks:** confirms `8` `+2` rows and `8` `-2` rows across all `16` deterministic response tables; confirms `2 W - sum w_t g(t) == 4 sum_{g=-2} w_t >= 0`; confirms postselection `S = 4` (double-click rate `1/4`) vs. all-scheduled-trials `S = 3/2`; and checks the flat causal margin `9281867878 / 2997924580000000 s` satisfies `3.09 us < margin < 3.10 us` (`1970` CHSH erratum, *Phys. Rev. Lett.* 24, 549, inspected: funding acknowledgment only).
   - **Pinned Neon `G07` checks:** `40 mod m == 2 mod m` for `m in 1..80` holds exclusively on `{1, 2, 19, 38}` (the divisors of `38`); at `m = 4`, `walkPhase` separates `(direct, twoStep)` (`0 != 2`) while integer `44` collides with `40` modulo `4` (and in-domain loop-winded `reunion` walks have tallies `2 + 38k`, e.g. `116`); `EngineObstructionGate.decideTable` on `G04`'s 3-row table yields lex-first `MinResidue` pair `(0, 1)`.

---

## Coordinator Summary (`G00` Items 1–6 + Reviews `REVIEW_G01_G03.md` & `REVIEW_G04_G07.md`)

1. **Physical & record contract (`G01` — KEEP; `SUPPLIED-EXCERPT AUDIT`):** Case V (`R = 175,320`, 40 yr / 2 hr dwell, `216,000` frames at 30 fps) and Case H (`R = 20`, 40 hr / 2 hr dwell), Schwarzschild radial separation tradeoff `a_P D_1 ~ (R - 1)c^2`, and weak-field 10-ft jump (`~0.175 fs`) stand as conditional benchmarks.
2. **Constructive candidate & challenge (`G02` + `G03_addendum` — REVISE; not ready for presence implementation):**
   - Retains Route P naming-as-occurring and the restricted figure-with-still-given-foil starting term (`A_u = {s_u, t_u}`), with keypress wording repaired ("a keypress alone does not establish the figure/foil premise").
   - Repaired XOR algebra (`chi(g o f; u, w) = chi(f; u, v) XOR chi(g; v, w)`), enriched report `q'(i) = (q(i), accent(i))` with scoped link `H_i`, and explicit comparing exercise `c` in `Gamma_c` with basis tags (`field only` vs `linked`).
3. **`G04` (CLOSED as a manually checked finite counterexample):** `(r_0, w)` fails exact decoding (`3` rows on `1` input); truthful 3-valued tag `q+ = (r_0, w, s)` closes the decoding task, leaving source warrant and participation separate; third-row wording repaired to separate "stipulates no originating reading occurred" from "no source-reading premise available."
4. **`G05` (KEEP — strongest formal integration target):** Probability-marginal Bell obstruction (`|S| <= 2` across the 16 response tables vs `2*sqrt(2)` full-support singlet), completed paper certificate `2 - S = 4 m_- >= 0`, postselection counterexample, and flat causal margin (`> 3.09 us`); ship/planet causal envelopes remain open.
5. **`G06` & `G06_followup` (HOLD tonal bridge):** `G06_followup` (796 words) separates the ordinal rank sign from actual prominence, preserves the `ConspicuousOnlyByOutline` countercase alongside `NoWarrantedJudgement`, links the two-look co-givenness check (co-givenness vs choice) to `G06`'s check (prominence vs rank), and holds the tonal bridge pending Jeremy's answer to: *"With the darker mark still given as foil rather than inferred from your answer word, what, if anything, in that same look distinguishes the pale surface bringing the centre forward from only its outline bringing it forward while the surface looks lighter?"*
6. **`G07` & `G07_pinned_neon` (4-artifact Neon comparison & one concrete slice ticket):**
   - **`N1` (`DER-14602` @ `40baab7b`):** `Descends q a <-> iph C z m 38 != C.one` on the two-route `reunion` fixture (`direct = 40`, `twoStep = 2`; fails at `m = 19`, succeeds at `m = 4` iff `C.pow z 2 != C.one`).
   - **`N2` (`DER-15009` @ `57939fb5`):** shares the report-descent collision criterion and coarse local/global obstruction pattern; finer abelian shadows and combinatorial Regge-to-cut translations fail by collision.
   - **`N3` (`DER-15020` & `DER-15022` @ `c3704b8b`):** specializes side-width recovery (`DER-15020`) and matches operational permission-profile descent (`DER-15022`), while `OWE-11004` stays open; `DER-15021` marked `NOT_INSPECTED` beyond references.
   - **`N4` (`DER-15050` @ `41ef3500`):** `decideTable` returns lex-first `MinResidue (0, 1)` on `G04`'s 3-row table and factors on `q+`.
   - **Recommended slice ticket (pending Jeremy's approval):** one small Lean leaf (`lean4/WitnessedDifference/ReunionPhaseReadout.lean`) characterizing `Descends q a <-> iph C z m 38 != C.one` on `N1` + `ReportDescent` (no implementation of presence, Bell, or DAG changes).

## Artifact Summary (Claim Hygiene)

1. **What it supports:** All 10 Astra runs (`G01`–`G07`, `G03_addendum`, `G06_followup`, `G07_pinned_neon`) completed on `gpt-6.2-astra` at `xhigh`/`max` effort; all finite checks in [`finite_verification_receipt.json`](finite_verification_receipt.json) and [`g04_g07_and_neon_receipt.json`](g04_g07_and_neon_receipt.json) pass; and all Neon `N1..N4` interfaces at commits `40baab7b`, `57939fb5`, `c3704b8b`, and `41ef3500` have been mapped against the gerunds/reunion outputs exclusively inside `experiments/gerunds_reunion_astra/`.
2. **What it does not support:** Any tracked repository change, DAG/ledger update, fresh Lean kernel build of the reviewed excerpts or proposed `ReunionPhaseReadout.lean` ticket, empirical falsification of `G06`'s tonal bridge, or closure of `OWE-11003` / `OWE-11004`.
3. **The narrowest defensible claim:** `G04`'s decoding task is settled (`q+` tag repair), `G05`'s local-marginal CHSH certificate (`2 - S = 4 m_- >= 0`) and flat margin check are verified on paper and exact integers, `G07_pinned_neon` characterizes two-route integer recovery from `N1`'s `walkPhase` as `iph C z m 38 != C.one`, and `G06_followup` isolates the remaining experiential question (`Hold` the tonal bridge pending Jeremy's answer on prominence-by-paleness vs. outline).
4. **The next test needed:** Jeremy's direct review of (a) `G06_followup`'s question on whether pale-contrast prominence is distinguishable from ordinal lightness + outline, and (b) whether to authorize the standalone `ReunionPhaseReadout.lean` (`G07_pinned_neon`) or `G05` marginal-obstruction Lean slice.
