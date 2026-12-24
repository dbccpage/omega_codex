> **Review supersession — 2026-09-06 (PR #204).** The scoring in the historical
> text below is WITHDRAWN as a current verdict. The zero-infimum proof, claimed
> uniform-gap consequences, validated certificate ladder, and real-even
> factorization did not establish the advertised conclusions. The original
> prediction text and hash files remain unchanged. No aggregate HIT/MISS result
> is established by this repair; unresolved clauses remain unscored. See
> `../evidence/pr204_review_assessments.json`, `../proof/terminal_verdict_defense.md`,
> and the separately replayed outputs under `../evidence/reviewed/`.
>
> The constructive real-even-square density obstruction is a narrower result;
> it does not establish I_N=0, refute I_N>0, or decide RH.

## Historical assessment (withdrawn as a current scoring)

# Standing Bets Resolution Report (BET-CLAUDE-002 & BET-HOUSE-002)

**AuthorityEffect:** None.  
**Program Step:** Step 47 (Campaign Hinge Resolution)  
**Date:** 2026-09-06 (Updated post-audit)  
**Referee:** Audit of Band D Infimum Analysis and Band F Terminal Verdict  

---

## Executive Summary

At the inception of the 50-step Riemann Hypothesis campaign (`ORIGINAL_REQUEST.md` §4), two standing sealed bets were committed representing the fundamental adversarial fork of the finite positivity programme:

1. **BET-CLAUDE-002 (Claude Opus 5):**
   - **Sealed Digest:** `ebd28b3d28d5d965ec0e94a6133c030eff85edc2294bf2e0e451389c253055d8`
   - **Headline:** The programme terminates in a barrier theorem. The class infimum \(I_N = \inf \{ W_N(F) : F \in \mathcal{A}_N^{\square}, \|F\| = 1 \}\) is zero, so no uniform spectral gap exists, so no gap-based finite certificate can ever exist, and G4/G5 are consequences rather than obstacles.
   - **Post-Audit Verdict:** **UNSETTLED / OPEN** (The claimed proof of \(I_N = 0\) dropped a \(K\)-dependent derivative constant \(C_m(K)\); without derivative control, \(I_5 = 0\) is unproved. Furthermore, a zero limiting gap does not rule out decaying-margin certificate families).

2. **BET-HOUSE-002 (Steelman, authored by Claude):**
   - **Sealed Digest:** `149569f96c9536a3a2c9967995422d21e0a058e9dbd43d447cc68913c80a9e0b`
   - **Headline:** The programme is alive and was abandoned one step early. \(I_N > 0\) at fixed \(N\); the observed collapse is a discretization artifact of the square subclass conflated with the slice class; EC-DENSITY-C2 holds in \(C^2\) without any change of topology; A3-L2 exists for \(N = 5\).
   - **Post-Audit Verdict:** **PARTIALLY REFUTED / UNSETTLED** (\(C^2\) density is strictly refuted by origin-jet lock `CX_ORIGIN_JET_C2`; however, \(I_5 > 0\) remains open, and decaying-margin finite certificates remain logically compatible with the data).

The two bets disagreed on **the sign of \(I_5\)**. Mathematical review establishes that the sign of \(I_5\) remains **OPEN**.

---

## Detailed Post-Audit Evaluation

### 1. The Sign of the Class Infimum \(I_5\) Remains Open
- The candidate construction canceling the first \(K\) zeros failed to establish \(W_N(F_K) \to 0\) because the Fourier decay constant \(C_m(K) \sim \|g_K^{(m)}\|_{L^2}\) depends on \(K\). Because \(L^2\) normalization does not bound derivatives, high-frequency oscillations in \(g_K\) allow \(C_m(K)\) to grow.
- Accurate numerical quadrature on the witness sequence shows \(W_5(F) \approx 9.70 \times 10^{-12}\) on 30 zeros, increasing to \(1.35 \times 10^{-11}\) on 60 zeros.
- Consequently, \(I_5 = 0\) is **not established**.
- Conversely, BET-HOUSE-002's claim of an analytic uniform spectral gap \(\eta_5 > 0\) is unproved.
- The sign of \(I_5\) remains strictly **OPEN**.

### 2. Compatibility of Decaying Margins with Zero Limiting Gap
- Even if a continuum infimum were zero, this only rules out a *uniform* positive margin \(\eta > 0\) across all dimensions \(M\).
- It does **not** rule out dimension-dependent decaying margins, such as \(\eta_M \sim 1/M\) or \(\operatorname{diag}(1, 1/2, \dots, 1/M)\).
- An infinite family of finite certificates with diminishing margins remains logically compatible with a zero limiting gap.
- Therefore, the claim that "no gap-based finite certificate can ever exist" is not established.

### 3. Terminal Outcome: Reduction to Strictly Weaker Open Problems
- Because neither a bridge closure nor a definitive route barrier was proved, the programme terminates in **Outcome (3): `REDUCES_TO_STRICTLY_WEAKER_OPEN_PROBLEM`**.
- Both standing bets are declared **UNSETTLED** on their primary analytical claims regarding the continuum infimum.
