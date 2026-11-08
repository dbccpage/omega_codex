/-
Our own Lean checks of the claimed proof. Run inside a build of the authors' repository
(commit recorded in 2_dag.json), after `lake build`:

    lake env lean 8_proofs.lean

1. The axioms behind the three unconditional theorems.
2. The statement is not vacuous: its hypotheses are met by a real polynomial (p = X₀ on one
   variable, degree 1, variance 1/4), so the theorem says something about it.
3. The theorem, applied to that polynomial, gives the expected concrete conclusion.
-/
import AaronsonAmbainis.Main

open AaronsonAmbainis

#print axioms aaronson_ambainis
#print axioms aaronson_ambainis_explicit
#print axioms aaronson_ambainis_pm

/-- The statement proved is exactly the proposition `PrintedConjecture`, nothing weaker. -/
example : PrintedConjecture := aaronson_ambainis

/-- Unfolding the definition gives back the printed conjecture word for word, with no hidden
hypothesis: every polynomial of total degree ≤ d, bounded on {0,1}^N, variance ≥ ε. -/
example : PrintedConjecture ↔
    ∀ (N d : ℕ) (p : MvPolynomial (Fin N) ℝ), p.totalDegree ≤ d →
    (∀ X : Fin N → Bool,
      0 ≤ MvPolynomial.eval (fun i => if X i then (1 : ℝ) else 0) p ∧
        MvPolynomial.eval (fun i => if X i then (1 : ℝ) else 0) p ≤ 1) →
    ∀ ε : ℝ, 0 < ε →
      (∑ X : Fin N → Bool,
          (MvPolynomial.eval (fun i => if X i then (1 : ℝ) else 0) p
            - (∑ Y : Fin N → Bool, MvPolynomial.eval (fun i => if Y i then (1 : ℝ) else 0) p)
                / 2 ^ N) ^ 2) / 2 ^ N ≥ ε →
      ∃ i : Fin N,
        (∑ X : Fin N → Bool,
          (MvPolynomial.eval (fun k => if X k then (1 : ℝ) else 0) p
            - MvPolynomial.eval
                (fun k => if Function.update X i (!X i) k then (1 : ℝ) else 0) p) ^ 2) / 2 ^ N
          ≥ (ε / (d : ℝ)) ^ 7 := Iff.rfl

/-- Non-vacuity: the dictator p = X₀ on {0,1}¹ meets every hypothesis with d = 1, ε = 1/4,
and the theorem then gives a variable of influence at least (1/4)^7. -/
theorem dictator_check : ∃ i : Fin 1,
    (∑ X : Fin 1 → Bool,
      (MvPolynomial.eval (fun k => if X k then (1 : ℝ) else 0) (MvPolynomial.X 0)
        - MvPolynomial.eval
            (fun k => if Function.update X i (!X i) k then (1 : ℝ) else 0)
            (MvPolynomial.X 0)) ^ 2) / 2 ^ 1
      ≥ ((1 / 4 : ℝ) / ((1 : ℕ) : ℝ)) ^ 7 := by
  refine aaronson_ambainis 1 1 (MvPolynomial.X 0) ?_ ?_ (1 / 4) (by norm_num) ?_
  · simp [MvPolynomial.totalDegree_X]
  · intro X
    simp only [MvPolynomial.eval_X]
    split <;> norm_num
  · -- A function on one variable is fixed by its value at 0, so the 2 inputs are
    -- `fun _ => true` and `fun _ => false`. Reindex the sum by that bijection with Bool.
    have two : ∀ F : (Fin 1 → Bool) → ℝ, ∑ X, F X = F (fun _ => true) + F (fun _ => false) := by
      intro F
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
      rfl
    simp only [MvPolynomial.eval_X, two]
    norm_num

-- The non-vacuity check itself uses no `sorry` and no new axiom.
#print axioms dictator_check
