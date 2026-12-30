import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}

theorem iterate_D_mul (j : Fin (d + 1)) (n : ℕ) (x y : GaussCompletion K d) :
    (gaussCompletionPderiv K d j)^[n] (x * y) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : GaussCompletion K d) * ((gaussCompletionPderiv K d j)^[k] x * (gaussCompletionPderiv K d j)^[n - k] y) :=
  iterate_leibniz_of_map_add (AddMonoidHom.mk' (gaussCompletionPderiv K d j) (gaussCompletionPderiv_add j)) (gaussCompletionPderiv_mul j) n x y

theorem D_eval (j : Fin (d + 1)) (P : Polynomial (GaussCompletion K d))
    (hP : ∀ i, gaussCompletionPderiv K d j (P.coeff i) = 0) :
    gaussCompletionPderiv K d j (P.eval (gaussCompletionVar K d j)) =
      (Polynomial.derivative P).eval (gaussCompletionVar K d j) := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval, Polynomial.sum_def, Polynomial.sum_def,
    ← completedPartialDerivation_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [completedPartialDerivation_apply, hP, gaussCompletionPderiv_th, if_true, smul_eq_mul, nsmul_eq_mul, mul_zero,
    add_zero, mul_one]
  ring

theorem D_coeff_derivative (j : Fin (d + 1)) (P : Polynomial (GaussCompletion K d))
    (hP : ∀ i, gaussCompletionPderiv K d j (P.coeff i) = 0) (i : ℕ) :
    gaussCompletionPderiv K d j ((Polynomial.derivative P).coeff i) = 0 := by
  ((first | rewrite [Polynomial.coeff_derivative] | erw [Polynomial.coeff_derivative] | simp only [Polynomial.coeff_derivative] | skip); (first | rewrite [← completedPartialDerivation_apply] | erw [← completedPartialDerivation_apply] | simp only [← completedPartialDerivation_apply] | skip); (first | rewrite [Derivation.leibniz] | erw [Derivation.leibniz] | simp only [Derivation.leibniz] | skip); simp only [map_add]; (first | rewrite [Derivation.map_natCast] | erw [Derivation.map_natCast] | simp only [Derivation.map_natCast] | skip); (first | rewrite [Derivation.map_one_eq_zero] | erw [Derivation.map_one_eq_zero] | simp only [Derivation.map_one_eq_zero] | skip); (first | rewrite [completedPartialDerivation_apply] | erw [completedPartialDerivation_apply] | simp only [completedPartialDerivation_apply] | skip); (first | rewrite [hP] | erw [hP] | simp only [hP] | skip); (try with_reducible rfl))
  simp

theorem iterate_D_eval_derivative (j : Fin (d + 1)) (n : ℕ) :
    ∀ P : Polynomial (GaussCompletion K d), (∀ i, gaussCompletionPderiv K d j (P.coeff i) = 0) →
      (gaussCompletionPderiv K d j)^[n] (P.eval (gaussCompletionVar K d j)) =
        (Polynomial.derivative^[n] P).eval (gaussCompletionVar K d j) := by
  induction n with
  | zero => intro P _; rfl
  | succ n ih =>
    intro P hP
    rw [Function.iterate_succ_apply, D_eval j P hP,
      ih _ (D_coeff_derivative j P hP), Function.iterate_succ_apply]

theorem iterate_D_eval (j : Fin (d + 1)) (P : Polynomial (GaussCompletion K d))
    (hP : ∀ i, gaussCompletionPderiv K d j (P.coeff i) = 0) (n : ℕ) :
    (gaussCompletionPderiv K d j)^[n] (P.eval (gaussCompletionVar K d j)) =
      (n.factorial : GaussCompletion K d) * (Polynomial.hasseDeriv n P).eval (gaussCompletionVar K d j) := by
  rw [iterate_D_eval_derivative j n P hP, ← Polynomial.factorial_smul_hasseDeriv,
    LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul]

end
