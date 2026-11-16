# BOOKED-PHASE ROUND 0: controller synthesis (2026-11-16)

Directory: `C:\Users\a343o\source\repos\booked_phase_round0` (outside omega_codex; no PR, no commit).
Lean: core only, `leanprover/lean4:v4.33.0` (omega_codex main's toolchain). Hashes: `report/SHA256SUMS`.

## Anchors read (omega_codex origin/main d46f4ada; TFQM 6dad698b9)
DER-193 (signed sum = 2·#models − 2^n; cites degree-2 polytime and degree-3 #P-hardness as IMPORTED),
DER-347 (quadratic middle sum; four units fail, which motivates the controlled-S control),
WDP `RelativePhaseWitness.lean`, TFQM ledger `FQ-PHASE-FIBER-QUOTIENT` (PROVED_LEAN, caveat_added).
None of them is imported by the kernel. They are context only. P vs NP stays OWE-51 (open).

## Pipeline as run
* 12 scouts: `gpt-5.4-mini`, run in parallel (`scouts/out_*.json`).
* Mechanical triage: `python/triage.py` against `python/enumerator.py` (`report/triage.json`).
* Sol: `gpt-6.1-sol` (`referees/sol_report.md`).
* Astra: `gpt-6-astra` (`referees/astra_report.md`).
* Fable: run as a **separate Claude subagent (model fable), not through an API**. It saw only
  `packet.md` and the code, never Astra (`referees/fable_report.md`).
* Order deviation: Astra received the kernel packet in parallel with Sol, not after Sol. Both referees
  got the identical packet, and neither saw the other's output or Sol's.

## 1. Theorem selected for implementation
`kernel_wf`. A booked-prefix certificate plus any evaluator that is exact on well-formed AQ
presentations gives the exact amplitude in exactly 2^k evaluator calls, each on a presentation no
larger than the input.

## 2. Exact Lean definitions and signature (lean/BookedPhase.lean)
`GI := Int × Int`; `ipow k` = i^(k mod 4); `allVecs n`; `Poly := List (Nat × List Nat)`;
`Row := List Nat × Bool`; `structure Pres (n rows phase)`;
`amp P := gsum (allVecs P.n) (term P)`; `restrict k m s P`; `monoAQ`, `isAQ`;
`bookedAQ k P` (a single-pass syntactic check); `wf P` (every index < n); `bookedEval E k m P`.
```lean
theorem branch_decomposition (k m : Nat) (P : Pres) (h : P.n = k + m) :
    amp P = gsum (allVecs k) (fun s => amp (restrict k m s P))
theorem bookedAQ_sound (k m s P) (hc : bookedAQ k P = true) : isAQ (restrict k m s P) = true
theorem wf_restrict (k m s P) (hn : P.n = k + m) (hw : wf P = true) : wf (restrict k m s P) = true
theorem kernel_wf (E : Pres → GI) (hE : ∀ Q, wf Q = true → isAQ Q = true → E Q = amp Q)
    (k m : Nat) (P : Pres) (hn : P.n = k + m) (hw : wf P = true) (hc : bookedAQ k P = true) :
    bookedEval E k m P = amp P
theorem calls_length : (calls k m P).length = 2 ^ k
theorem calls_size : Q ∈ calls k m P → Q.n = m ∧ same row/term counts ∧ no term longer
```
Fixtures, all decided: `ccz_amp` (6), `ccz_not_AQ`, `ccz_booked_one`, `ccz_branch_values` (4, 2),
`ccz_branch_is_cz`, `cs_amp` (3+i), `cs_not_AQ`, `cs_booked_one`, `zeroSupp_amp` (0), `cancel_amp` (0),
`cczPinned_amp` (2), `cczPinned_zero_branch` (0). Necessity fixtures: `needs_certificate` and
`needs_dimension` (with `E0` exact on AQ).
Axioms (`report/lean_axioms.txt`): every theorem uses ⊆ {propext, Quot.sound}. No Classical.choice,
no sorry, no native_decide.

## 3. Python fixture inventory (python/enumerator.py; report/enumerator_run.json, all_pass)
CCZ_book_x 6 · CCZ_k0_rejected · CS_odd_cross_book_x 3+i · CS_k0_rejected · zero_support 0 ·
cancellation 0 · CCZ_support_x0_1 2 · CCZ_hidden_affine · noninvertible_M_rejected ·
period_four_linear 1+i. Random checks: aq_vs_brute 3000/0 failures, random hidden-affine certificates
1500/0. Triage adds: AQ closed under 800 affine pullbacks; 1500 AQ sums of the form 0 or
2^a(1+i)^b i^c. Astra's blow-up is confirmed (`report/astra_affine_blowup_check.txt`): r = 1..4 gives
2^r terms. Ill-formed indices are now rejected (Fable repair).

## 4. Killed claims and counterexamples
* C3 (certificate size O(N + k n²) with per-branch witnesses): 2^k witnesses. Replaced by the
  single-pass `bookedAQ`.
* C5 (output needs poly(N)·2^k bits): |Re S|, |Im S| ≤ 2^n, so the output needs n+2 bits per
  component (sign included, per Fable).
* C6 (k_min ≤ cubic hitting set after affine change): killed by controlled-S q = x0x1 (h = 0, k = 1),
  and by 2x0x1x2x3, where booking {x0} leaves a cubic branch.
* F4: empty output.
* F1, F2, F3 attacks fail against the kernel. They are kept as necessity fixtures.
* Kernel v1 (Fable): `hE` had to cover ill-formed `Pres`, and Python `aq_sum` was wrong on index ≥ n
  (`n=2, rows=[(1<<5,1)]` gave 4, brute force gives 0). Repaired with `wf`, `wf_restrict` and
  `kernel_wf`, plus a Python guard.
* Astra: the naive affine pullback is NOT poly-size. `q = 2∏_{j≤r} x_j` under x_j = y_j ⊕ y_{r+j}
  has 2^r terms.

## 5. Imported results (cited, not carried)
* Polynomial-time exact Z4 quadratic (Gauss) sums on affine support (Dickson; Ehrenfeucht-Karpinski;
  Cai-Chen-Lipton-Lu).
* Degree-3 #P-hardness and the Hadamard-CCZ reading (Dawson et al. 2005; Montanaro 2017).
* Branching on non-Clifford variables as standard stabilizer-plus-branching / path-sum practice.
Both referees independently flagged this as KNOWN_RESULT_COLLISION. This round claims no new
simulation exponent. Referee citations were given from memory and not verified here.

## Open obligations (disagreements and gaps; no majority vote)
* O1: a Lean-verified concrete AQ evaluator with a polynomial bit-cost bound. Python `aq_sum` is
  exponential in its current Möbius-based substitution (Fable).
* O2: the affine change. The phase must be represented so pullback stays polynomial (Astra's 2^r
  blow-up), e.g. keep the certificate in y-coordinates, or carry products of affine forms.
* O3: the bit-cost model. The dimension must be unary or bounded by the presentation size (Astra:
  binary n gives an output of Ω(n) bits from O(log n) input). Output n+2 bits per component.
* Fable's multi-cover remark (an odd cubic needs 2 booked variables, an odd quadratic 1) is a
  refinement, not a disagreement.

## 6. Next theorem after the kernel
O1 as a theorem: `aqEval_correct : ∀ Q, wf Q → isAQ Q → aqEval Q = amp Q`, with `aqEval` defined by
Gaussian elimination plus one-variable elimination, and a step count polynomial in the encoded size.
Combined with `kernel_wf`, this gives an unconditional booked-prefix evaluator. The Clifford compiler
(H, S, CNOT and measurement queries into AQ, giving B = ∅) comes after that. No Gottesman-Knill
recovery is claimed before it exists.

## 7. Status
Kernel `kernel_wf` (booked prefix, relative to an exact AQ evaluator, cost counted in evaluator
calls): **PROVED_LEAN**.
Full target ("2^k poly(N) bit time, with affine change"): **IMPLEMENTABLE**. Its pieces O1-O3 have
SURVIVED_FINITE_TESTS only, and naive O2 is REFUTED as a poly-size step.
