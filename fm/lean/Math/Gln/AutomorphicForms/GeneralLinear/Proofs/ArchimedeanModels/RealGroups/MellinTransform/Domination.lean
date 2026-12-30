import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinTransform.TorusGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.KernelIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance GeneralLinearForms.Proofs₂.MellinContinuation GeneralLinearForms.Proofs₂.MellinTransformRecursion

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}
open GeneralLinearForms.Proofs₂.MellinTransformFubini

theorem dom (x : ℝ) (hx : 0 < x) (d : ℕ) (hd : d = 1 ∨ d = 2) (w K K' σ : ℝ) (r m : ℕ) (hw : 0 ≤ w) (hK : 0 ≤ K) (hKK : K ≤ K')
    (h1 : w ≤ K * (max x x⁻¹) ^ r) (h2 : w * x ^ (r + 2 * m) ≤ K' * (max x x⁻¹) ^ r) (hσ1 : (r : ℝ) + 1 ≤ σ) (hσ2 : σ + 1 ≤ m) :
    w * (x ^ d) ^ σ ≤ K' * (Hh (x ^ d) * x ^ d) := by
  have hy : 0 < x ^ d := pow_pos hx d
  rcases le_or_gt x 1 with h | h
  · have hy1 : x ^ d ≤ 1 := pow_le_one₀ hx.le h
    have hyx : x ^ d ≤ x := by
      rcases hd with rfl | rfl
      · simp
      · nlinarith
    have hC : max x x⁻¹ = x⁻¹ := max_eq_right (h.trans ((one_le_inv₀ hx).2 h))
    rw [hC] at h1
    have hH : Hh (x ^ d) = 1 := by simp [Hh, hy1]
    rw [hH, one_mul]
    have e1 : (x ^ d) ^ σ ≤ (x ^ d) ^ ((r : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_ge hy hy1 hσ1
    have e2 : (x ^ d) ^ ((r : ℝ) + 1) = (x ^ d) ^ r * x ^ d := by rw [Real.rpow_add_one hy.ne', Real.rpow_natCast]
    have e3 : (x ^ d) ^ r ≤ x ^ r := pow_le_pow_left₀ hy.le hyx r
    have e4 : x⁻¹ ^ r * x ^ r = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx.ne', one_pow]
    have hxr : 0 < x⁻¹ ^ r := by positivity
    calc w * (x ^ d) ^ σ ≤ (K * x⁻¹ ^ r) * (x ^ r * x ^ d) := by
          refine mul_le_mul h1 ?_ (Real.rpow_nonneg hy.le _) (by positivity)
          rw [e2] at e1
          exact e1.trans (mul_le_mul_of_nonneg_right e3 hy.le)
      _ = K * (x⁻¹ ^ r * x ^ r) * x ^ d := by ring
      _ = K * x ^ d := by rw [e4, mul_one]
      _ ≤ K' * x ^ d := mul_le_mul_of_nonneg_right hKK hy.le
  · have hy1 : 1 < x ^ d := one_lt_pow₀ h (by rcases hd with rfl | rfl <;> norm_num)
    have hyx : x ^ d ≤ x ^ 2 := pow_le_pow_right₀ h.le (by rcases hd with rfl | rfl <;> norm_num)
    have hC : max x x⁻¹ = x := max_eq_left ((inv_le_one_of_one_le₀ h.le).trans h.le)
    rw [hC, pow_add, ← mul_assoc, mul_right_comm] at h2
    have h3 : w * x ^ (2 * m) ≤ K' := le_of_mul_le_mul_right h2 (pow_pos hx r)
    have hH : Hh (x ^ d) * x ^ d = (x ^ d)⁻¹ := by
      simp only [Hh, not_le.2 hy1, if_false]
      rw [← Real.rpow_add_one hy.ne']; norm_num [Real.rpow_neg_one]
    rw [hH]
    have e1 : (x ^ d) ^ σ * x ^ d ≤ (x ^ d) ^ m := by
      rw [← Real.rpow_add_one hy.ne', ← Real.rpow_natCast (x ^ d) m]
      exact Real.rpow_le_rpow_of_exponent_le hy1.le hσ2
    have e2 : (x ^ d) ^ m ≤ x ^ (2 * m) := by rw [pow_mul]; exact pow_le_pow_left₀ hy.le hyx m
    rw [← div_eq_mul_inv, le_div_iff₀ hy, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (e1.trans e2) hw).trans h3

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}

theorem down (hR : SmoothVectorSpace R 𝒱 𝔑) (N M : ℕ) (v : X) (B : ℝ) (h : 𝔑 (N + M) v B) : 𝔑 N v B := by
  induction M with
  | zero => exact h
  | succ M ih => exact ih (hR.nm (N + M) v B B h le_rfl).1

def gg (t : 𝕜ˣ) : ℝ := Hh (md t.val) * md t.val

theorem core (hrp : FunctionalCoefficientsSmooth) (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (hc : Ctv 𝔑 𝒱 ℓ)
    (ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin (1 + l)) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v) :
    ∃ (r N : ℕ) (A : ℝ), ∀ (m : ℕ), ∀ v ∈ 𝒱, ∀ B, 𝔑 (N + (r + 2 * m)) v B → ∀ σ : ℝ, (r : ℝ) + 1 ≤ σ → σ + 1 ≤ m → ∀ t : 𝕜ˣ,
      ‖TwistedWhittakerCoefficient R ℓ z v (a1 t)‖ * md t.val ^ σ ≤ A * (2 ^ (r + 2 * m) * B) * gg t := by
  obtain ⟨r, N, A, h⟩ := bound hrp hl hR ℓ z hc ty
  refine ⟨r, N, A, fun m v hv B hB σ h1 h2 t => ?_⟩
  have b0 := h 0 v hv B (down hR N _ v B hB) t
  have b1 := h _ v hv B hB t
  simp only [pow_zero, mul_one, one_mul] at b0
  have hC : 0 < MaxNormInvNorm t ^ r := pow_pos (lt_of_lt_of_le one_pos (Cm_one t)) r
  have hK : 0 ≤ A * B := by
    by_contra hn
    have : A * B * MaxNormInvNorm t ^ r < 0 := mul_neg_of_neg_of_pos (not_le.1 hn) hC
    linarith [norm_nonneg (TwistedWhittakerCoefficient R ℓ z v (a1 t))]
  have hKK : A * B ≤ A * (2 ^ (r + 2 * m) * B) := by
    have : (1 : ℝ) ≤ 2 ^ (r + 2 * m) := one_le_pow₀ (by norm_num)
    nlinarith
  exact dom ‖t.val‖ (norm_pos_iff.2 t.ne_zero) (dd 𝕜) (realDim_eq_one_or_two 𝕜) _ _ _ σ r m (norm_nonneg _) hK hKK b0 b1 h1 h2

end GeneralLinearForms.Proofs₂.MellinTransformConvergence
