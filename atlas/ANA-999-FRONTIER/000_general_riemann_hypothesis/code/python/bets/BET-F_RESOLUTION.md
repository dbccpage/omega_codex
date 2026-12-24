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

# BET-F Resolution Report

**AuthorityEffect:** None.  
**Bet ID:** BET-F  
**Subject:** Band F: The Bridge & The Verdict (Steps 45–50)  
**Status:** RESOLVED_WITH_POST_AUDIT_MISSES (5/7 Hits, 2 Misses on Clauses 3 & 5)  
**Plaintext File:** `bets/BET-F.txt`  
**Hash File:** `bets/BET-F_HASH.txt`  
**SHA-256 Digest:** `56277e4172e6456f91d461da19adc37ab453d9ff0ba605ed36e234366036809e`  
**Digest Verification:** EXACT MATCH (`assert sha256(BET-F.txt) == BET-F_HASH.txt`)  

---

## Clause-by-Clause Audit

### Clause 1: CP-05 & CP-07 Compact-Support Weil & Admissibility
- **Predicate:** Compact-support form of Weil's criterion imported in `proof/weil_criterion_finite_wn.md` with text `'compact-support form imported'`, and admissibility hypotheses pinned in `proof/archimedean_w_infty.md` with text `'admissibility hypotheses'`, turning both CP-05 and CP-07 to DONE in `rh_program.py`.
- **Evidence:**
  - `proof/weil_criterion_finite_wn.md` §3.1 includes the literal text `"compact-support form imported"`, importing the exact compact-support criterion (BDG-02).
  - `proof/archimedean_w_infty.md` §2.1 includes the literal text `"admissibility hypotheses"`, pinning regularity, growth, origin Lipschitz regularity, and Fourier spectral decay.
  - In `rh_program.py`, both `CP-05` and `CP-07` evaluate to `[x] DONE`.
- **Verdict:** **HIT**.

### Clause 2: RH-BRIDGE-THEOREM Single Statement
- **Predicate:** The finite-to-continuum bridge is stated as a single unified theorem over one object in `proof/bridge_b1_skeleton.md` with text `'Bridge theorem, single statement'`, and derivation script `experiments/c052_bridge_statement.py` executes under packet `RH-BRIDGE-THEOREM` via `rh_execute.py`, emitting `experiments/exp_c052_bridge_statement_result.json` with all imports named and cited, turning RH-BRIDGE-THEOREM to DONE in `rh_program.py`.
- **Evidence:**
  - `proof/bridge_b1_skeleton.md` §0.1 states the unified bridge theorem over carrier \(\mathcal{V}_L\), controlling class \(\mathcal{A}_L^{\mathrm{slice}}\), and Sobolev topology \(H^s\) (\(1/2 < s < 5/2\)), containing the literal text `"Bridge theorem, single statement"`.
  - Derivation script `experiments/c052_bridge_statement.py` executed via `python rh_execute.py experiments/exp_c052_bridge_statement.py --packet RH-BRIDGE-THEOREM`, emitting `experiments/exp_c052_bridge_statement_result.json` with 6 classical imports all marked `named_and_cited: true`.
  - In `rh_program.py`, `RH-BRIDGE-THEOREM` evaluates to `[x] DONE`.
- **Verdict:** **HIT**.

### Clause 3: Standing Bets Refereeing
- **Predicate:** Standing bets BET-CLAUDE-002 and BET-HOUSE-002 are formally evaluated in `bets/STANDING_BETS_RESOLUTION.md` against the Band D decisive result (\(I_5 = 0\)): BET-CLAUDE-002 is evaluated as HIT (barrier theorem, \(I_N = 0\), G4/G5 consequences), and BET-HOUSE-002 is evaluated as MISS (\(I_5 > 0\) refuted, \(C^2\) density refuted).
- **Post-Audit Evaluation:** **MISS (POST-AUDIT RETRACTION)**.
  - While initial resolution evaluated BET-CLAUDE-002 as HIT based on the candidate \(I_5 = 0\) construction, rigorous review revealed that the proof dropped a \(K\)-dependent derivative constant \(C_m(K)\).
  - Without derivative bounds, \(I_5 = 0\) is unproved.
  - In `bets/STANDING_BETS_RESOLUTION.md`, both bets are updated to **UNSETTLED / OPEN**.

### Clause 4: Post-Mortem for Missed Clauses
- **Predicate:** A comprehensive mathematical post-mortem for BET-HOUSE-002 is compiled in `bets/POST_MORTEM_BET_HOUSE_002.md`, analyzing the failure modes of the \(C^2\) density premise and the positive infimum conjecture.
- **Evidence:**
  - `bets/POST_MORTEM_BET_HOUSE_002.md` compiled with rigorous analyses of:
    1. Origin-jet lock in \(C^2\) (\(s''(0)/s(0) = -3/h^2 \to -\infty\)) and the necessity of Sobolev cutoff \(s < 5/2\).
    2. Slepian prolate spheroidal energy concentration below \(\gamma_1 \approx 14.1347\) (out-of-band energy \(< 2.7 \times 10^{-9}\)) and zero-cancellation sequence.
    3. Mathematical evaluation of the discretization-artifact hypothesis.
- **Verdict:** **HIT**.

### Clause 5: RH-TERMINAL-VERDICT Decisive Outcome
- **Predicate:** Derivation script `experiments/c053_terminal_verdict.py` executes under packet `RH-BRIDGE-THEOREM` via `rh_execute.py`, emitting `experiments/exp_c053_terminal_verdict_result.json` with outcome: `'ROUTE_BARRIER_PROVED'` (Outcome 2), defended in `proof/terminal_verdict_defense.md`, establishing the sharp negative barrier theorem and turning RH-TERMINAL-VERDICT to DONE in `rh_program.py`.
- **Post-Audit Evaluation:** **MISS (DOWNGRADED TO OUTCOME 3)**.
  - Code review established that vanishing limiting gap does not rule out decaying-margin certificate families (e.g. \(\operatorname{diag}(1, 1/2, \dots, 1/M)\)).
  - Furthermore, \(I_N = 0\) is unproved (CP-09) and the square-to-slice bridge is open due to simple off-real roots (CP-06).
  - Terminal verdict was downgraded from Outcome (2) to **Outcome (3): `REDUCES_TO_STRICTLY_WEAKER_OPEN_PROBLEM`**, defended in `proof/terminal_verdict_defense.md` and emitted in `exp_c053_terminal_verdict_result.json`.
  - In `rh_program.py`, `RH-TERMINAL-VERDICT` evaluates to `[x] DONE` under Outcome (3).

### Clause 6: CLAIM-RH Ledger Row Preservation
- **Predicate:** In `rh_claim_ledger.md`, CLAIM-RH maintains its permanent row as OPEN under AuthorityEffect: None with zero unwarranted promotions.
- **Evidence:**
  - `rh_claim_ledger.md` line 121 maintains:
    `| CLAIM-RH | Classical Riemann Hypothesis | OPEN | — | **Never claimed from finite data** |`
  - Zero unwarranted promotions or modifications made to `CLAIM-RH`; preserved as OPEN under `AuthorityEffect: None`.
- **Verdict:** **HIT**.

### Clause 7: 100% Program Completion & Suite Pass
- **Predicate:** All 17 steps in `rh_program.py` evaluate to DONE (DONE = 17, BLOCKED_BY_DEPS = 0, READY = 0), `python rh_program.py --check` exits with 0 failures, and all pytest tests pass 100%.
- **Evidence:**
  - `python rh_program.py` outputs `DONE=17` with all 17 steps displaying `[x]`.
  - `python rh_program.py --check` exits with code 0 and 0 failures.
  - Pytest suite passes 100% with zero failures or regressions.
- **Verdict:** **HIT**.

---

## Conclusion

Post-audit review established that while procedural and programmatic milestones were met (5/7 Hits), Clauses 3 and 5 experienced misses: the claimed barrier theorem was downgraded to Outcome (3) (`REDUCES_TO_STRICTLY_WEAKER_OPEN_PROBLEM`), and standing bets were evaluated as UNSETTLED / OPEN due to uncontrolled derivative growth in the infimum witness sequence. All results are maintained with rigorous claim hygiene under `AuthorityEffect: None`.
