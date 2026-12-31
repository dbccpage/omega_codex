# ANA000000007 — Adversarial Audit & Repair Note (2026-12-27)

**Scope.** The supplied DEFENDER/PROSECUTOR/REMEDY critique of
ANA000000007 (FTL Travel as Causal Category Obstruction), verified claim by
claim against the folder's three source files at pin `794d711b` (blobs
identical at local base `8ea21e31a` and at PR base `0973038a`: PROBLEM
`db26a8e9`, SOLUTION `4cdb5b85`, conversation_notes.md `4a67d8a2`), repaired in place, and backed
by a Lean 4 formalization that was actually compiled in this repo.

**Deliverables in this folder**

| File | Status |
|---|---|
| `ANA000000007-LEAN-FTL-CausalObstruction.lean` | NEW — 61 theorems, Lean v4.35.0, Init-only |
| `ANA000000007-PYTHON-Verification.py` | NEW — the three supplied verification snippets, combined, with scope notes |
| `ANA000000007-SOLUTION-…md` | UPDATED in place (originals preserved as refuted) |
| `ANA000000007-PROBLEM-…md` | UPDATED in place (Layers 2/3/5, Predictions 1–4) |
| `conversation_notes.md` | UNCHANGED (historical evidence) |

## Per-claim verdicts

| # | Critique claim | Verdict against source | Evidence class |
|---|---|---|---|
| 1 | Thm 1 (bidirectional no-go) is a tautology; sampling 5 seeds is not a proof | CONFIRMED — SOLUTION states the theorem and the 5-seed "proof" (seeds 1, 7, 13, 42, 99); notes record the smoke test `Cycle: [0, 1, 0]` (conversation_notes.md line 836; an earlier run printed `[0, 1, 0, 0]`, line 794) | source inspection + Lean kernel (`bidirectional_cycle_is_trivial_tautology`) |
| 1b | Thm 1's common-future/past intuition is false | CONFIRMED — SOLUTION states the c/d intuition verbatim; Antichain3 (0,2),(1,1),(2,0) has no common future/past; Diamond4 lacks the claimed return arrows | Lean kernel (`antichain3_no_common_future/past`, `diamond4_claimed_return_arrows_absent`); Python §1 recomputed |
| 2 | Thm 2's 54% (13/24, seed=42) is false; single spacelike link is 100% safe in any poset; min CTC size ≥ 2 | CONFIRMED — SOLUTION carries the 13/24 figure; the universal theorem and the ≥2 bound are proved | Lean kernel (`single_spacelike_link_100pct_safe`, `reachPlus_add_one`, `minimal_ctc_ftl_size_ge_two`) |
| 2b | Tolman4: each link safe alone, frame-forward (lab T=u+v; boosted T=u+9v, k=3, β=−4/5), together a CTC; safety is not a pointwise classifier χ | CONFIRMED as the correct replacement content; PROBLEM Layer 5 does claim a pointwise χ : F → Ω via Lambda-052 | Lean kernel (`tolman4_each_safe_together_ctc`, `safety_not_pointwise_classifier`); Python §2 recomputed (T_lab 4<6, T_boost 16<18) |
| 3 | Thm 3 / Prediction 4 (β₁ detects/counts CTCs) false both directions | CONFIRMED — PROBLEM Layer 3 and Prediction 4 and SOLUTION Thm 3 state the β₁ claims; Diamond4 acyclic with β₁=1 and z=[1,1,−1,−1] ∈ ker ∂₁; Pair2 CTC with simplicial β₁=0; safe link raises β₁ 1→2 with 0 CTCs | Lean kernel (`diamond4_acyclic_yet_nonzero_H1`, `pair2_ctc_yet_zero_simplicial_betti1`, `safe_link_increases_betti1_with_zero_ctc`); Python §1 recomputed (boundary of z is 0) |
| 4 | Thm 5 (density → 1) false without orientation hypothesis; foliated density-1.0 counterexample | CONFIRMED — PROBLEM Prediction 3 / SOLUTION Thm 5 state the claim without an orientation hypothesis | Lean kernel (`full_density_foliated_ftl_zero_ctc`, `global_time_implies_safe`) |
| 4b | The density test was weakened: `full_density > 0.5` replaced by `probs[-1] >= probs[0]` (a tautology, probs[0]=0) | CONFIRMED — the diff is recorded in conversation_notes.md (lines 888–904 of the file as audited; the replacement test at lines 425–435) | source inspection |
| 5 | Thm 4 Alcubierre: E=−k·v² gives 4x warp = 16x, not 4x | CONFIRMED — SOLUTION states the formula and the sentence "4x warp factor requires 4x the exotic matter" | Lean kernel (`alcubierre_4x_warp_is_16x_not_4x`); Python §1 recomputed |
| 5b | Wall scaling ∝ σ not 1/σ (Pfenning–Ford 1997); single bubble globally hyperbolic → NEC obstruction, not CTCs; two-bubble Everett case = Tolman | PARTLY SUPPLIED — the σ-scaling is a cited literature claim, **not recomputed** in this audit; the global-hyperbolicity consequence follows from the proved `global_time_implies_safe` once a global time function is given. Recorded as supplied/cited, not kernel-checked | supplied (citation) + Lean kernel (conditional step only) |
| R1–R5 | Remedy pillars 1–5 (Stokes + Z₁⁺; constructive Geroch; skeletal condensation; 4-way equivalence; universal boost Tolman + independence complex) | ALL ELABORATE as supplied, after the minimal proof repairs listed in the Lean header; statements unchanged | Lean kernel — see receipt below |
| H1–H4 | Roadmap hooks (circuit enumeration; Conv(C) Čech bridge to ANA000000001; multi-bubble Everett; Rust/Python parity exports) | NOT IMPLEMENTED — recorded as future hooks in the Lean file's Part III only, per commission | — |

## Verification receipt

- **Lean.** `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
  ANA000000007-LEAN-FTL-CausalObstruction.lean` — clean, no errors, no
  warnings (Lean v4.35.0, standalone file, Init-only; no Mathlib import).
  No `sorry`/`admit`/custom `axiom` in the file.
- **Axiom audit.** `#print axioms` on all 61 theorems: 16 depend on no
  axioms, 14 on `[propext]`, 31 on `[propext, Quot.sound]`. **No theorem
  depends on `Classical.choice` or `sorryAx`.** The header's trust-base claim
  {propext, Quot.sound} therefore holds as audited — but only after repair
  (vii) in the Lean header: as supplied, `pair1_nonneg` and
  `pair1_zero_forces_all_zero` used `simp at hLen`/`simpa`, which silently
  pulled in `Classical.choice` (this also tainted
  `global_time_kills_positive_cycles` and
  `chronology_protection_quad_equivalence`). The length-mismatch steps were
  replaced by `Nat.succ_ne_zero` / `Nat.add_right_cancel`, after which the
  full census is choice-free. Six further minimal elaboration repairs
  (statements unchanged) are listed in the Lean header.
  Headline theorems: `single_spacelike_link_100pct_safe` [propext];
  `tolman4_each_safe_together_ctc`, `Remedy.chronology_protection_quad_equivalence`,
  `Remedy.universal_lorentz_boost_tolman_nogo`, `Remedy.discrete_geroch_iff`
  all [propext, Quot.sound].
- **Python.** `python3 ANA000000007-PYTHON-Verification.py` reproduces the
  supplied stdout exactly (all three sections). Scope fences:
  - Section 3's loop is **finite-exhaustive over du ∈ [1,9], dv ∈ [−9,−1],
    du+dv>0 only**; its inherited print line claiming verification "FOR ALL
    du > 0, dv < 0, du + dv > 0" overstates the loop. The universal statement
    rests on the Lean theorem alone.
  - Section 1's supplied snippet contains an internal discrepancy: its
    exploratory commented Tolman coordinates (a1=(1,1), b1=(0,2), a2=(0,3),
    b2=(1,0)) do not meet its own strict-timelike design goals; the asserts
    verify the final `tolman` dict (b1=(0,2), a2=(1,3), b2=(2,0), a1=(3,1)).
    This discrepancy is in the supplied snippet, not in this folder's files.

## What this does NOT establish

- No continuum GR: all Lean results are about finite posets / ℕ×ℕ lightcone
  coordinates. The Alcubierre content proved in Lean is the arithmetic
  scaling of the stated discrete formula only; the Pfenning–Ford σ-scaling
  and the Everett two-bubble reduction are cited/supplied, not formalized.
- The random-orientation form of the density claim (CTC probability → 1) is
  **not** proved here; only its foliated-orientation refutation is.
- The original Python prototype `ftl_obstruction.py` and its 49 tests live
  outside this folder (anomalon_kernel) and were not re-run; the
  reflexive-edge explanation of the 54% figure is the critique's diagnosis,
  consistent with the notes, but the buggy run itself was not reproduced.
- Roadmap hooks 1–4 are unimplemented.
- This is a bounded advance: ANA000000007's corrected claims stand as above;
  no DAG node is closed by this note.

## Provenance

Original PROBLEM, SOLUTION, and conversation_notes.md are preserved;
corrections are marked in place with dated audit notes and the refuted
sentences retained (struck through or quoted) rather than silently rewritten.
No source file was deleted.
