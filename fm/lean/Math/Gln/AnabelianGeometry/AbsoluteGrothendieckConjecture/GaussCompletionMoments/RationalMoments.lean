import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

def cuspMoment {Γ : Type} [Fintype Γ] (x : Γ → Fin (d + 1) → K) (a : Fin (d + 1))
    (μ : MvPolynomial (Fin (d + 1)) K) : GaussCompletion K d :=
  ∑ c, gaussCompletionConst K d (MvPolynomial.eval (fun k => x c k / x c a) μ * x c a ^ 2) /
    ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l

theorem gaussCompletionPderiv_linear_form (i : Fin (d + 1)) (w : Fin (d + 1) → K) :
    gaussCompletionPderiv K d i (∑ l, gaussCompletionConst K d (w l) * gaussCompletionVar K d l) = gaussCompletionConst K d (w i) := by
  rw [← completedPartialDerivation_apply, map_sum]
  simp only [completedPartialDerivation_apply, gaussCompletionPderiv_mul, gaussCompletionPderiv_κ, gaussCompletionPderiv_th, mul_ite, mul_one, mul_zero,
    add_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem D_quot (i : Fin (d + 1)) (A : K) (w : Fin (d + 1) → K) :
    gaussCompletionPderiv K d i (gaussCompletionConst K d A / ∑ l, gaussCompletionConst K d (w l) * gaussCompletionVar K d l) =
      -gaussCompletionConst K d (A * w i) / (∑ l, gaussCompletionConst K d (w l) * gaussCompletionVar K d l) ^ 2 := by
  rw [← completedPartialDerivation_apply, Derivation.leibniz_div, completedPartialDerivation_apply, completedPartialDerivation_apply, gaussCompletionPderiv_κ,
    gaussCompletionPderiv_linear_form]
  simp only [smul_eq_mul, map_mul]
  ring

theorem cuspMoment_mem {Γ : Type} [Fintype Γ] (x : Γ → Fin (d + 1) → K) (a : Fin (d + 1))
    (μ : MvPolynomial (Fin (d + 1)) K) : ∃ r : MvRationalFunctionField K d, cuspMoment x a μ = toGaussCompletion K d r := by
  refine ⟨∑ c, algebraMap K (MvRationalFunctionField K d)
      (MvPolynomial.eval (fun k => x c k / x c a) μ * x c a ^ 2) /
    ∑ l, algebraMap K (MvRationalFunctionField K d) (x c l) *
      algebraMap _ (MvRationalFunctionField K d) (X l : MvPolynomial (Fin (d + 1)) K), ?_⟩
  simp only [cuspMoment, map_sum, map_div₀, map_mul, gaussCompletionConst, gaussCompletionVar, RingHom.comp_apply]

theorem cuspMoment_rel {Γ : Type} [Fintype Γ] (x : Γ → Fin (d + 1) → K) (hx : ∀ c j, x c j ≠ 0)
    (a : Fin (d + 1)) (μ : MvPolynomial (Fin (d + 1)) K) (i : Fin (d + 1)) :
    gaussCompletionPderiv K d i (cuspMoment x a μ) = gaussCompletionPderiv K d a (cuspMoment x a (μ * MvPolynomial.X i)) := by
  unfold cuspMoment
  rw [← completedPartialDerivation_apply, map_sum, ← completedPartialDerivation_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [completedPartialDerivation_apply, completedPartialDerivation_apply, D_quot, D_quot]
  have hK : MvPolynomial.eval (fun k => x c k / x c a) μ * x c a ^ 2 * x c i =
      MvPolynomial.eval (fun k => x c k / x c a) (μ * MvPolynomial.X i) * x c a ^ 2 * x c a := by
    have := hx c a
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    field_simp
  rw [hK]

theorem cuspMoment_deg2 {Γ : Type} [Fintype Γ] (x : Γ → Fin (d + 1) → K) (hx : ∀ c j, x c j ≠ 0)
    (a j k : Fin (d + 1)) :
    cuspMoment x a (MvPolynomial.X j * MvPolynomial.X k) =
      ∑ c, gaussCompletionConst K d (x c j * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l := by
  unfold cuspMoment
  refine Finset.sum_congr rfl fun c _ => ?_
  have hK : MvPolynomial.eval (fun k => x c k / x c a) (X j * X k) * x c a ^ 2 =
      x c j * x c k := by
    have := hx c a
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    field_simp
  rw [hK]

end
