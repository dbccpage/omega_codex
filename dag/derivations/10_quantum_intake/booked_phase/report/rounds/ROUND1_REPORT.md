# BOOKED-PHASE ROUND 1: AQ evaluator and Clifford compiler (2026-11-16)

Directory: `booked_phase_round0` (outside omega_codex; no PR, no commit). Lean 4.33.0, core only.
Build: `lean/build.sh` (`lake build` under a `mkdir` build lock, one build at a time).
Axioms over all 55 checked declarations (`report/lean_output_aq.txt`, `report/lean_output_clifford.txt`):
32 use [propext, Quot.sound], 21 use [propext] and 2 use none. No Classical.choice, sorry or
native_decide. No OpenAI calls were made this round.

## Receipt 1: verified AQ evaluator (lean/AQEval.lean)
Representation `AQ`: phase c + Σ a_t[f_t] + 2Σ[g_t][h_t] (mod 4) over affine Boolean forms f, plus
support rows (forms that must vanish). This class is closed under affine substitution by construction
(`substA`), which sidesteps Astra's 2^r multilinear blow-up.
```lean
def eval : Nat → AQ → GI
theorem eval_correct : ∀ (n : Nat) (A : AQ), eval n A = aqAmp n A
theorem steps_le : ∀ (n : Nat) (A : AQ), steps n A ≤ (n + 1) * (size A + n + 1)
theorem aqE_exact (P : Pres) (h : isAQ P = true) : aqE P = amp P
theorem booked_exact (k m : Nat) (P : Pres) (hn : P.n = k + m) (hc : bookedAQ k P = true) :
    bookedEval aqE k m P = amp P
```
Algorithm, one variable per step:
* If a row contains the head variable, substitute it out.
* Otherwise split q = q0 + x0(S + 2[L]). If S is odd, multiply by (1 + i^S) and add the phase 3S[L].
* If S is even, multiply by 2 and add the row L ⊕ (S/2 odd).

`booked_exact` is the Round-0 kernel made unconditional. A valid booked-prefix certificate gives the
exact amplitude, computed by a concrete, proved-correct algorithm: 2^k calls, each of polynomial
step count.
Fixtures (decide): booked CCZ = 6, pinned CCZ = 2, zero support = 0, cancellation = 0, CZ = 2,
Σ i^x = 1+i.

## Receipt 2: Clifford compiler, B = ∅ (lean/Clifford.lean)
Gates H j, S j, CX c t. Semantics are unnormalised state vectors (`applyG`); normalisation is
2^{-h/2} with h = #H.
```lean
theorem run_eq_psVal (q) (C : List Gate) (hC : C.all (gateOK q) = true) (x) (hx : x.length = q) :
    run C (zeroState q) x = psVal (compile q C) x
theorem clifford_amplitude (q) (C) (hC) (x) (hx) :
    run C (zeroState q) x = eval (compile q C).h (toAQ (compile q C) x)
```
This is Gottesman-Knill for computational-basis amplitudes ⟨x|C|0^q⟩. The compiled presentation is AQ
with no booked variables, and `eval` evaluates it with the `steps_le` bound.
Fixtures (decide): Bell amplitudes 1, 0, 1; ⟨0|HSH|0⟩ = 1+i and ⟨1|HSH|1⟩ = 1−i (unnormalised), with
the semantics checked directly too.
Finite evidence: `python/clifford_check.py` compares against standard normalised matrix QM, with 400
random circuits (q ≤ 4) and 0 amplitude mismatches (`report/clifford_check.json`).

## What is still not claimed
* The cost model is declared, not derived. `steps` counts term visits per elimination step and
  mirrors `eval`'s recursion. It is not an operational cost semantics of `eval`. Per-visit cost is
  O(form length). Form lengths stay ≤ the max input length + 1, but that is not proved. Bit cost (O3)
  is still open.
* The compiler's size (linear in |C|·q) is evident but not stated as a theorem.
* Measurement here means basis amplitudes only. Marginal probabilities and sampling are not covered.
* `conv` uses the conservative syntactic `isAQ`, so some AQ functions written with repeated or split
  terms are rejected (Fable's note).
* The booked certificate on `Pres` still books a coordinate prefix only. General affine booking (O2)
  is now cheap in the `AQ` representation (`substA`), but it is not wired into `bookedAQ`.
* No novelty claim. Both Round-0 referees flagged that branching on non-Clifford variables is known.
  The contribution here is the checked objects.

## Next (per the controller prompt)
Both receipts now exist, so the comparison stage is unblocked: compare k against the cubic-monomial
hitting set, stabilizer rank, tensor-network width, phase-graph rank-width and Holant families.
Each comparison needs a stated task, comparison class and cost measure. A smaller formal step first
would be to wire affine booking through `substA` so that certificates may use affine coordinates.
