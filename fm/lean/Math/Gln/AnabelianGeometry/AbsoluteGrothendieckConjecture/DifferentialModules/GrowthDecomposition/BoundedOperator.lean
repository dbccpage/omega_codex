import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.Main

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem norm_nabla_le (y : Point CC μ0 r) (w : Fin r → y.Ψ) :
    ‖y.na w‖ ≤ (|μ0| + ∑ i, ∑ k, ‖y.A i k‖) * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h1 : ‖y.D (w i)‖ ≤ |μ0| * ‖w‖ :=
    (y.D_le _).trans (mul_le_mul (le_abs_self _) (norm_le_pi_norm w i) (norm_nonneg _) (abs_nonneg _))
  have h2 : ‖y.A.mulVec w i‖ ≤ (∑ i, ∑ k, ‖y.A i k‖) * ‖w‖ := by
    calc ‖y.A.mulVec w i‖ = ‖∑ k, y.A i k * w k‖ := rfl
    _ ≤ ∑ k, ‖y.A i k * w k‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖y.A i k‖ * ‖w‖ := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w k) (norm_nonneg _)
    _ = (∑ k, ‖y.A i k‖) * ‖w‖ := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ k, ‖y.A i k‖) * ‖w‖ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i => ∑ k, ‖y.A i k‖) (fun i _ => by positivity)
            (Finset.mem_univ i)) (norm_nonneg _)
  calc ‖y.na w i‖ = ‖y.D (w i) + y.A.mulVec w i‖ := rfl
  _ ≤ ‖y.D (w i)‖ + ‖y.A.mulVec w i‖ := norm_add_le _ _
  _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2

def nablaContinuous (y : Point CC μ0 r) : (Fin r → y.Ψ) →L[CC] (Fin r → y.Ψ) :=
  LinearMap.mkContinuous y.na _ (norm_nabla_le y)

theorem nablaContinuous_apply (y : Point CC μ0 r) (v : Fin r → y.Ψ) : nablaContinuous y v = y.na v := rfl

theorem nablaContinuous_pow_apply (y : Point CC μ0 r) (k : ℕ) (v : Fin r → y.Ψ) :
    ((nablaContinuous y) ^ k) v = (y.na ^ k) v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, Module.End.mul_apply, ih]; rfl

theorem dec_pow_sh (y : Point CC μ0 r) (c : CC) (k : ℕ) (v : Fin r → y.Ψ) :
    ((nablaContinuous y - algebraMap CC _ c) ^ k) v = (y.sh c ^ k) v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, Module.End.mul_apply, ih]
    congr 1

theorem dec_aeval (y : Point CC μ0 r) (P : CC[X]) (v : Fin r → y.Ψ) :
    (aeval (nablaContinuous y) P) v = (aeval y.na P) v := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ContinuousLinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smul_apply, LinearMap.smul_apply, nablaContinuous_pow_apply]

variable [IsUltrametricDist CC]

theorem dec_coeff_le (γ : CC) {μ : ℝ} (hμ : 0 < μ) (P : CC[X]) (k : ℕ) :
    ‖(taylor γ P).coeff k‖ * μ ^ k ≤ discGaussNorm γ μ P := by
  rw [taylor_apply]
  by_cases hk : (P.comp (X + C γ)).coeff k = 0
  · rw [hk, norm_zero, zero_mul]; exact discGaussNorm_nonneg₃ hμ γ P
  · have hs : k ∈ (P.comp (X + C γ)).support := mem_support_iff.2 hk
    rw [discGaussNorm, gaussNorm, dif_pos ⟨k, hs⟩]
    exact Finset.le_sup' (fun i => (NormedField.toAbsoluteValue CC) ((P.comp (X + C γ)).coeff i) * μ ^ i) hs

theorem dec_acts (y : Point CC μ0 r) (Γ : Finset CC) {μ : ℝ} (hμ : 0 < μ) (h : y.Acts Γ μ) :
    discUnionAlgebraActs (fun i : Γ => (i : CC)) μ (nablaContinuous y) := by
  obtain ⟨K, hK⟩ := h
  by_cases hΓ : Γ.Nonempty
  · refine ⟨max K 0, fun P M hM => ?_⟩
    obtain ⟨x, hx⟩ := hΓ
    have hM0 : 0 ≤ M := (discGaussNorm_nonneg₃ hμ x P).trans (hM ⟨x, hx⟩)
    have hPB : PolynomialBoundedOnDiscs Γ μ P M := fun γ hγ k => (dec_coeff_le γ hμ P k).trans (hM ⟨γ, hγ⟩)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (le_max_right _ _) hM0) fun w => ?_
    rw [dec_aeval]
    exact (hK P M w hPB).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0) (norm_nonneg _))
  · refine ⟨0, fun P M _ => ?_⟩
    have hz : ∀ w : Fin r → y.Ψ, w = 0 := fun w => by
      have hB : ∀ B : ℝ, PolynomialBoundedOnDiscs Γ μ 1 B := fun B γ hγ => absurd ⟨γ, hγ⟩ hΓ
      have h1 := hK 1 1 w (hB 1)
      have h2 := hK 1 (-1) w (hB (-1))
      simp only [map_one, Module.End.one_apply] at h1 h2
      have : ‖w‖ ≤ 0 := by nlinarith [norm_nonneg w]
      exact norm_le_zero_iff.1 this
    rw [zero_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun w => ?_
    rw [hz w]; simp

end
end AbsoluteGrothendieck.DifferentialModuleFamily
