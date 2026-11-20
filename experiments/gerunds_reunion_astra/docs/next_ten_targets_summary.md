# Summary of the Next Ten Research Targets Executed on Codex Astra (`gpt-6.2-astra`)

**Location:** `experiments/gerunds_reunion_astra/next_ten_targets/NEXT_TEN_TARGETS_SUMMARY.md`  
**Source Assessment:** [`NEXT_TEN_TARGETS_ASSESSMENT.md`](NEXT_TEN_TARGETS_ASSESSMENT.md) (SHA-256 `1e170e418b6e6a48e7bfba981af61792520a8d62a22238d3e260ab3664e39b44`)  
**Manifest:** [`next_ten_targets_manifest.json`](next_ten_targets_manifest.json) (generated UTC `2026-11-19T21:33:01.2076164Z`)  
**Repository Baseline:** `dbccpage/omega_codex@c2459e8700cea40e0d9287dcf48fd0f267dbc50c` (read-only `git show`, plus `N3` local commit `c3704b8b25726fa76f0a38dc76125383991a94d9` supplied read-only for `T02`).  
**Lean `4.33.0` Gate Receipt (`T01`, `T03`, `T06`):** [`lean_gate/t01_t03_t06_lean_gate_receipt.json`](lean_gate/t01_t03_t06_lean_gate_receipt.json) (SHA-256 `a7a55f520187ade6bf7b0e8f7b5f15e315fe99994fbc2cdb5fe2a341fbcc3046`, generated UTC `2026-11-19T22:37:08.7534371Z`) and [`lean_gate/T01_T03_T06_LEAN_GATE_REPORT.md`](lean_gate/T01_T03_T06_LEAN_GATE_REPORT.md).  
**Experiential Inquiry Status (Kept Separate from Formal Verification):** **`Clarification required; no experiential outcome established.`** See [`JEREMY_CLARIFICATION_QUESTIONS.md`](JEREMY_CLARIFICATION_QUESTIONS.md).  
**Terms & Evidence Notice:** Every target executed via OpenAI `/v1/responses` (`model = "gpt-6.2-astra"`, tools disabled, `store = false`). Priority anchors **`T01`**, **`T03`**, and **`T06`** have completed isolated Lean `4.33.0` kernel verification (`all_verified_passed: true`, axioms restricted to `{propext, Quot.sound}`); Lean listings in **`T02`**, **`T04`**, **`T05`**, **`T07`**, **`T08`**, **`T09`**, and **`T10`** retain status **`kernel_build: NOT RUN`**. All claims hold only on declared **Terms** and separate `source_inspection`, `exact_finite_check`, `paper_derivation`, `kernel_build`, `stipulated_case`, and `reported_result`.

---

## 1. Execution & Telemetry Table (10 / 10 Completed on Attempt 1)

| Target | Model & Effort | API Status | Lean `4.33.0` Gate Status | Input Tokens | Output Tokens (Reasoning) | Words | Output Link |
|---|---|---|---:|---:|---:|---:|---|
| **T01 · Occurrence Substitution** | `gpt-6.2-astra` (`max`) | `completed` | **PASS (`0` verbatim, `0` verified; 9 thms)** | 39,534 | 28,756 (23,059) | 3,503 | [`T01_occurrence_substitution_output.md`](T01_occurrence_substitution_output.md) |
| **T02 · Continuation Preservation** | `gpt-6.2-astra` (`xhigh`) | `completed` | `NOT RUN` | 39,848 | 12,251 (8,034) | 2,547 | [`T02_continuation_preservation_output.md`](T02_continuation_preservation_output.md) |
| **T03 · Duration Calibration** | `gpt-6.2-astra` (`xhigh`) | `completed` | **PASS (`1` verbatim -> `0` verified; 6 thms)** | 30,477 | 13,292 (8,224) | 2,874 | [`T03_duration_calibration_output.md`](T03_duration_calibration_output.md) |
| **T04 · Quantum-Clock Readout** | `gpt-6.2-astra` (`xhigh`) | `completed` | `NOT RUN` | 60,682 | 12,437 (6,906) | 2,932 | [`T04_quantum_clock_readout_output.md`](T04_quantum_clock_readout_output.md) |
| **T05 · Bell Scalar Extension** | `gpt-6.2-astra` (`xhigh`) | `completed` | `NOT RUN` | 37,887 | 16,797 (12,189) | 2,581 | [`T05_bell_scalar_extension_output.md`](T05_bell_scalar_extension_output.md) |
| **T06 · Tsirelson Table & Repair Costs** | `gpt-6.2-astra` (`xhigh`) | `completed` | **PASS (`0` verbatim, `0` verified; 14 thms)** | 64,083 | 13,198 (7,554) | 2,873 | [`T06_tsirelson_quantum_repair_costs_output.md`](T06_tsirelson_quantum_repair_costs_output.md) |
| **T07 · Complete Finite Bell Coupling (Fine)** | `gpt-6.2-astra` (`max`) | `completed` | `NOT RUN` | 68,338 | 33,529 (24,040) | 5,336 | [`T07_complete_bell_coupling_fine_output.md`](T07_complete_bell_coupling_fine_output.md) |
| **T08 · Loss-Channel Efficiency** | `gpt-6.2-astra` (`xhigh`) | `completed` | `NOT RUN` | 51,444 | 19,173 (12,943) | 3,245 | [`T08_loss_channel_efficiency_output.md`](T08_loss_channel_efficiency_output.md) |
| **T09 · Curved-Spacetime Causal Envelope** | `gpt-6.2-astra` (`xhigh`) | `completed` | `NOT RUN` | 39,321 | 11,378 (6,690) | 2,618 | [`T09_curved_spacetime_causal_envelope_output.md`](T09_curved_spacetime_causal_envelope_output.md) |
| **T10 · Experiential Manner Bridge** | `gpt-6.2-astra` (`max`) | `completed` | `NOT RUN` (experiential: `clarification required`) | 54,672 | 22,981 (18,004) | 3,151 | [`T10_experiential_manner_bridge_output.md`](T10_experiential_manner_bridge_output.md) |

---

## 2. Technical Summary Across Targets `T01`–`T10`

### Track A — Occurring Exercises, Substitution & Continuation (`T01`, `T02`, `T10`)

1. **[`T01` — Occurrence Substitution](T01_occurrence_substitution_output.md):**
   - *Reused:* `OccurrenceLadder` (`EvModel`, `WitnessedAt`), `SequentialRetention` (`Adequate`, `adequate_iff_decoder`, `lookup_decodes`), `ReportDescent`, `ReportClosure`.
   - *Connection built:* Defined a scoped site block `Terms` (`push`, `here`, `up`, `bindAt`) plus `Sheet`/`Kept`/`Delivered` separating source sites from quotations, copies, and later reading sites (`two_readings` establishes distinct positions across identical wordings). Derived a `substitution` equivalence mapping linked shipments onto `SequentialRetention.Adequate`.
   - *Controls:* Preserving 4-row display-action decoder `card_preserves` (`2` keys on `4` rows), alongside refutation `card_fails` showing `v` vs. `twin` collide on the splice guard `atV` through the same public words.
   - *Verification & limit:* **Isolated Lean `4.33.0` gate PASSED** against `origin/main@c2459e87` ([`T01_verbatim.lean`](lean_gate/T01_verbatim.lean) SHA-256 `3a0c4333...` exit `0`; [`T01_verified.lean`](lean_gate/T01_verified.lean) SHA-256 `9d2a0a81...` exit `0`, 9 theorems, `#print axioms` within `{propext, Quot.sound}`). Stops at report sufficiency for a specified query (`H_u` accuracy and foil-givenness remain external **Terms**).

2. **[`T02` — Continuation Preservation](T02_continuation_preservation_output.md):**
   - *Reused:* `SideRecordMinimum` (`side_bits_iff`, `cube`, `ones`), `SequentialRetention` (`adequate_iff_proper`, `lookup_decodes`), `ReportDescent`, `ReportClosure` on `origin/main` (avoiding `N3` branch coupling).
   - *Connection built:* Replaced a raw static permission table with a 3-position cue operation `step` / `result`, establishing prefix equivalence composition `same_succ` (`z ~_{k+1} z' <-> result [] x = result [] y /\ forall u, T_u(z) ~_k T_u(z')`).
   - *Controls:* At tally `1`, loaded sequences `001` and `010` both accept a first `0` request (`ta`) while diverging after rotation on a second `0` request (`ta, ta`), refuting tally-only depth-2 recovery without invented experiential vocabulary; `maxMult = 3` forces `b_min = 2` (`side_width`), attained by an early-endpoint encoder `early s = (s.a, s.d)` -> `tag` (`00`, `01`, `10`). Refutes first-symbol-only encoding via the same `001`/`010` pair.
   - *Verification & limit:* Paper check (`8 x 7 = 56` entries) + uncompiled Lean 4.33 draft (`kernel_build: NOT RUN`); leaves loading fidelity and felt manner open.

3. **[`T10` — Experiential Manner Bridge](T10_experiential_manner_bridge_output.md):**
   - *Reused:* `OccurrenceLadder` (`possible_not_witnessed`, `observableNow_ne_witnessedAt`), `ReportDescent`, `MirrorNonIdentification`, `IncidenceLabelExchange`, plus `G02`, `G03_addendum`, `G06`, `G06_followup`, and `FINAL_TEAM_REPORT`.
   - *Attribution & proposal:* Figure/foil is `G02`'s proposal, the tonal conjecture is `G06`'s, and the two-row silent-naming conjecture (`ma-lu` `00` vs. `sa-lu` `10` differing at the beginning; `ma-lu` `00` vs. `ma-ri` `01` differing at the ending) was proposed by Astra in `T10`—not supplied as Jeremy's prior experiential account. Pairs this with an operational `Route U` circuit `orTerms` (`g(x) = x_0 OR x_1`, resets `r_0, r_1`) whose `role_swap` transforms equivariantly without favouring a port name.
   - *Controls:* Demonstrates formal non-entailment (`NOT_DERIVABLE_UNDER_STATED_TERMS`) between opening-contrast contribution and whole-beat emphasis at identical stipulated inputs, warns that asking about the opening can introduce an emphasis absent from the original silent naming (`T10` §6), and refutes 0-bit word-only decoding (`word_only_fails`).
   - *Verification & limit:* Paper checks + uncompiled Lean 4.33 draft (`kernel_build: NOT RUN`); **experiential status: `Clarification required; no experiential outcome established`** ([`JEREMY_CLARIFICATION_QUESTIONS.md`](JEREMY_CLARIFICATION_QUESTIONS.md)).

---

### Track B — Clocks, Calibration & Relativistic Causality (`T03`, `T04`, `T09`)

4. **[`T03` — Duration Calibration](T03_duration_calibration_output.md):**
   - *Reused:* `Reasoning.WalkHolonomy` (`Graph`, `Walk`, `Walk.tally_append`, `Walk.tally_reverse`, `reunion.src/tgt`), `PathAction`, `ClockComparison`.
   - *Connection built:* Typed forward `Rate` (`tau5^2 + dx5^2 = 25`), `OnlyFwd` forward subtype `History` (`elapsed` nonnegative, `elapsed_join` additive, `comparison_ticks` computing `Walk.tally (loopWalk p q) = elapsed p - elapsed q`), and subdivision (`ticks r (i + j) = ticks r i + ticks r j`).
   - *Controls:* Inertial `(10, 0)` vs. `(5, +-3)` control gives `50` vs. `20 + 20 = 40` ticks (`10` vs. `8` proper units; `+2`/`-2` loop difference); refutes loop-only calibration via `b(t,x) = x/3`, which preserves positivity and total `10` vs. `8` (`10, 5, 3` edge increments) while violating the moving-edge metric.
   - *Verification & limit:* **Isolated Lean `4.33.0` gate PASSED after 2-line repair** ([`T03_verbatim.lean`](lean_gate/T03_verbatim.lean) SHA-256 `0bee9768...` exited `1` at line `59:6` due to `Int.ofNat` opacity in `omega`; [`T03_verified.lean`](lean_gate/T03_verified.lean) SHA-256 `e4ae1986...` exited `0`, 6 theorems, `#print axioms` within `{propext, Quot.sound}`). Stationary GR reunion clock maps remain separate benchmark **Terms**.

5. **[`T04` — Quantum-Clock Readout](T04_quantum_clock_readout_output.md):**
   - *Reused:* `PathAction`, `QuadraticPathSum`, `QuadraticPathHolonomy` (`walkPhase`, `relative_phase_eq_loop_tally`), `SideRecordMinimum`, `BornObserver.DiagonalRetraction` (`onesG`, `idG`), `G01` Case H durations (`2 h` vs `40 h`).
   - *Connection built:* Mapped `walkPhase` into the excited level of a 2-level Hamiltonian `H = DeltaE |e><e|`, deriving `P_+-(phi) = 1/2[1 +- Re(e^{i phi} gamma)]`, `V = |cos(Delta E Delta tau / (2 hbar))|`, optimal single-shot clock discrimination `(1 + sqrt(1 - V^2))/2`, and two-quadrature recovery `V^2`.
   - *Controls:* Four H-scaled Gaussian-integer rows (`k=4` identical `V=1`, `k=2` orthogonal `V=0`, `k=1` intermediate `V=1/sqrt(2)`, `k=1` eigenstate `|e>` giving `V=1` despite `p = i`), plus the mixed-state `rho = I/2` refutation showing zero fringe visibility with identical clock marginals across arms.
   - *Verification & limit:* Paper calculations + uncompiled Lean 4.33 draft (`kernel_build: NOT RUN`, computing port numerators over `4N` directly from amplitude sums).

6. **[`T09` — Curved-Spacetime Causal Envelope](T09_curved_spacetime_causal_envelope_output.md):**
   - *Reused:* `ClockComparison`, `WalkHolonomy`, `G01` Schwarzschild metric/null delay, `G05` flat audit/latch protocol, `FINAL_TEAM_REPORT` symmetric `S_latch` equation.
   - *Connection built:* Engineered one exact static radial Case V schedule (`R = 175,320`, `L = 10 m`, `N_M = 10^-3`, `N_P = N_M / R`, optically midpoint source), bounding `B = N_P T_PM` strictly into `(2093 fs, 2600 fs)` on the lower clock (deriving `B_0 = L ln R / (c (R - 1)) ~ 2.30 ps` without using `B_0` as cutoff).
   - *Controls:* Passing cross-wing envelopes (`max |Delta u| = 1520 fs` -> `> 573 fs` margin for `C_P vs O_M`; `1320 fs` -> `> 773 fs` for `C_M vs O_P`) coupled with `eta = 9/10` (`9801 < 13122`), paired with a timelike failing control (`-3000 fs` shift on `P`'s choice -> `3430 fs > 2600 fs`).
   - *Verification & limit:* Paper metric/integral bounds + uncompiled Lean 4.33 integer arithmetic draft (`kernel_build: NOT RUN`); orbiting stations and physical hardware calibration remain open.

---

### Track C — Bell Exclusion, Tsirelson Table, Fine Coupling & Loss Channels (`T05`, `T06`, `T07`, `T08`)

7. **[`T05` — Bell Exclusion over Real Weights](T05_bell_scalar_extension_output.md):**
   - *Reused:* `EmpiricalModel` (`chshInt`), `ChshRepairFloor` (`Assign`, `allAssign`, `K`, `isoT`, `halfMix_marg`), `SignedBellReconstruction` (`deterministic_chsh`, `signedSection`), `RationalFormTransport`.
   - *Connection built:* Factored `2 * 1 - scoreW = 4 * minusMass` across all 8 CHSH orientations via involutive relabeling `relabel` (`face_pm : face = +-2`) and an abstract ordered additive scalar carrier `Terms (R : Type u)` with integer action `act : Int -> R -> R` (instantiated on paper for `Real`).
   - *Controls:* Explicit signed countercontrol (`signed48` / `w_t = (3 + 2K)/48`) matching `(5,1,1,5)/12` cells with `M^- = -1/6` (`negMass = 1/6`), documenting that `origin/main` exposes no named Lean `Real` type.
   - *Verification & limit:* Paper real instantiation + uncompiled Lean 4.33 draft (`kernel_build: NOT RUN`).

8. **[`T06` — Rational Quantum Table & Exact Repair Costs](T06_tsirelson_quantum_repair_costs_output.md):**
   - *Reused:* `TsirelsonOperatorSOS` (`pA0`, `pA1`, `rB0`, `rB1`, `plusφ`, `rS5 = 28`, `rational_instance`; avoiding `Φ^-` `bellState`), `ChshRepairFloor` (`repair_floor`, `signed_negativity_floor`), `SignedBellReconstruction` (`reconstruct`, `binary_cell_from_moments`), `NoSignallingCore`.
   - *Connection built:* Derived `20 P_xy(a,b) = 5 + ab c_xy` (`c = (3,3,4,-4)`) from `(I + a A_x)(5I + b C_y)` on `Φ^+` (`v = |00> + |11>`), giving `(8,2,2,8)/20` (`00,01`), `(9,1,1,9)/20` (`10`), `(1,9,9,1)/20` (`11`), and `S = 14/5`.
   - *Controls:* Derived rational denominator `20k` lower bounds (`l1 >= 16k` -> `4/5` cell / `1/10` TV; `negMass >= 4k` -> `1/5`), extended in [`T06_verified.lean`](lean_gate/T06_verified.lean) to arbitrary positive integer denominators `D > 0` (`cross_lowerL`, `cross_exclusion`), gave exact attaining witnesses (`8`-row `loc` with `(3/5,3/5,2/5,-2/5)` and `reconstruct ⟨5,0,0,0,0,3,3,4,-4⟩`), and refuted score-only testing using `(7/10,7/10,7/10,-7/10)` (`S = 14/5`, `P00(++) = 17/40 != 8/20`).
   - *Verification & limit:* **Isolated Lean `4.33.0` gate PASSED** ([`T06_verbatim.lean`](lean_gate/T06_verbatim.lean) SHA-256 `d383c985...` exit `0`, 10 `#print axioms`; [`T06_verified.lean`](lean_gate/T06_verified.lean) SHA-256 `edca3aa2...` exit `0`, 14 `#print axioms`, all within `{propext, Quot.sound}`).

9. **[`T07` — Complete Finite Bell Coupling Criterion (`Fine 1982`)](T07_complete_bell_coupling_fine_output.md):**
   - *Reused:* `ChshRepairFloor` (`IsLocal`, `allAssign`, `total`, `marg`), `NoSignallingCore` (`NoSignalling`, `sigTable`), `NoisyTriangleMarginals`, `BellFragmentBoundary`, `BellFragmentGluing`, `SignedBellReconstruction`.
   - *Connection built:* Formulated `fine : IsLocal D p <-> Eight D p` under `Terms D p` (`0 < D`, `0 <= p`, `ctxTotal = D`, `NoSignalling 2 2 2 2 (raw p)`). Eliminated biased-marginal intervals `[L_x, H_x]` for `t = mass(B_0=+, B_1=+)`, showing cross-inequalities yield all 8 CHSH bounds, and constructed a division-free `witness D p` preserving input integer denominator `D` (`C(m, u, v, min(u, v))`).
   - *Controls:* Showed on paper that `D` supports `Nat` weights iff all `D P_xy(a,b)` are integers (`D=5` witness refuting conditional-independence product gluing), and encoded all 4 rejection controls (`F-02`'s `blind` table `D=12`, zero `D=1`, negative-cell `(3,1,1,-1)`, and signalling `sigTable`).
   - *Verification & limit:* Paper derivation + `461`-line uncompiled Lean 4.33 constructive draft (`kernel_build: NOT RUN`).

10. **[`T08` — Loss-Channel Theorem with Honest Efficiency Terms](T08_loss_channel_efficiency_output.md):**
    - *Reused:* `ChshRepairFloor` (`IsLocal`, `isoT 3 2`, `local_score_bound`), `NoSignallingCore`, `EmpiricalModel`, `G05`, `FINAL_TEAM_REPORT`.
    - *Connection built:* Parameterized 4-branch `(q_11, q_10, q_01, q_00)` `+1`-latch erasure channel over `p in [max(0, eta_A + eta_B - 1), min(eta_A, eta_B)]`, constructed `lossLocal` (`maskRow` witness lift preserving `NoSignalling` and `IsLocal`), derived `S' = p S_0 + 2(1 - eta_A - eta_B + p)`, and characterized `eta > 2(sqrt(2)-1)`.
    - *Controls:* Reproduced `isoT 3 2` half-efficiency scores (`independent` -> `56/48 = 7/6` vs. `shared` -> `112/48 = 7/3`) and constructed a local `a=r, b=r` flag-outcome-correlated counterexample (`p = q_00 = 1/4`, `S_0 = 0`) yielding `S' = 1 != 1/2`, refuting inferring channel independence from all four flag frequencies alone.
    - *Verification & limit:* Exact integer/rational arithmetic + uncompiled Lean 4.33 draft (`kernel_build: NOT RUN`).

---

## 3. Verification Separation: Formal Gate vs. Experiential Clarification

1. **Formal Gate (`T01`, `T03`, `T06` complete; `T02`, `T04`, `T05`, `T07`–`T09` pending if selected):**
   - [`lean_gate/t01_t03_t06_lean_gate_receipt.json`](lean_gate/t01_t03_t06_lean_gate_receipt.json) (`a7a55f52...`) records fresh SHA-256 hashes, `lake build` exit `0`, and `lake env lean` exit `0` across [`T01_verified.lean`](lean_gate/T01_verified.lean) (`9d2a0a81...`), [`T03_verified.lean`](lean_gate/T03_verified.lean) (`e4ae1986...`), and [`T06_verified.lean`](lean_gate/T06_verified.lean) (`edca3aa2...`), with `all_verified_passed: true`.
   - **`T02`** (`001` vs `010` rotation-continuation separation) and **`T07`** (division-free finite Fine coupling) are the strongest remaining candidates for isolated Lean `4.33.0` verification if promoted.

2. **Experiential Inquiry (`G03`, `G06`, `T10`):**
   - Kept separate from the conditional mathematical results, which hold on their own **Terms** without requiring any card or inner-speech exercise.
   - Present status recorded in [`JEREMY_CLARIFICATION_QUESTIONS.md`](JEREMY_CLARIFICATION_QUESTIONS.md): **`Clarification required; no experiential outcome established.`**

---

## Artifact Summary (Claim Hygiene)

1. **What it supports:** Records all 10 `gpt-6.2-astra` outputs (`T01`–`T10`) under [`next_ten_targets_manifest.json`](next_ten_targets_manifest.json), attaches fresh isolated Lean `4.33.0` build receipts for the current `T01`, `T03`, and `T06` verified revisions (`all_verified_passed: true`, 29 theorems within `{propext, Quot.sound}`), and keeps the experiential status (`Clarification required; no experiential outcome established`) separate from formal verification.
2. **What it does not support:** Does not run Lean `4.33.0` on `T02`, `T04`, `T05`, `T07`, `T08`, `T09`, or `T10`, does not establish any identification between formal comparison structures and experienced manner, and does not modify any tracked `omega_codex` repository file.
3. **The narrowest defensible claim:** Checked against `origin/main@c2459e87` in an isolated archive build, `T01_verified.lean`, `T03_verified.lean`, and `T06_verified.lean` exit `0` under `Lean 4.33.0` (`t01_t03_t06_lean_gate_receipt.json` SHA-256 `a7a55f52...`), while `T02`–`T05` and `T07`–`T10` supply paper derivations and countercontrols (`kernel_build: NOT RUN`) and the `G03`/`G06`/`T10` experiential proposals remain at `Clarification required; no experiential outcome established`.
4. **The next test needed:** Keep formal and experiential tracks separate: (a) run the isolated Lean `4.33.0` gate on `T02` and/or `T07` if selected next; and (b) ask Jeremy whether any plain-language description in [`JEREMY_CLARIFICATION_QUESTIONS.md`](JEREMY_CLARIFICATION_QUESTIONS.md) matches an occurrence he recognizes in his own words, or which words/assumptions fail.
