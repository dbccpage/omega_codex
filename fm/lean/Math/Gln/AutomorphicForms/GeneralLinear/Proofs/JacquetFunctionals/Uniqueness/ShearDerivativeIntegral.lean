import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.LieAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.WeightedDerivativeBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.NormPowerIntegrable

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShearDerivativeIntegral
open GeneralLinearForms.Proofs₂.CellDerivativeRestriction GeneralLinearForms.Proofs₂.JacquetNormLowerBound GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem cs_bound (f : (Fin n → 𝕜) → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * nx x ^ (-K) := by
  have hF : HasCompactSupport fun x => f x * ((nx x ^ K : ℝ) : ℂ) := hs.mul_right
  obtain ⟨C, hC⟩ := hF.exists_bound_of_continuous (hc.mul (Complex.continuous_ofReal.comp (continuous_normWeight_rpow₂ K)))
  refine ⟨|C|, abs_nonneg _, fun x => ?_⟩
  have hp : 0 < nx x ^ K := Real.rpow_pos_of_pos (normWeight_pos₂ x) _
  have h1 := hC x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le] at h1
  rw [Real.rpow_neg (normWeight_pos₂ x).le, ← div_eq_mul_inv, le_div_iff₀ hp]
  exact h1.trans (le_abs_self _)

theorem zero_int [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (β : (Fin n → 𝕜) → ℂ) (hβ : IsSmoothCompactlySupported β) (a b : Fin n) (z : 𝕜) (hab : a ≠ b) :
    ∫ x, fderiv ℝ β x (ElementaryLinearMap a b z x) ∂(Measure.pi fun _ => μ) = 0 := by
  set ρ : ℝ := ‖z‖ + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hW := GeneralLinearForms.Proofs₂.JacquetNormLowerBound.main 𝕜 μ n inferInstance
  have hcβ : Continuous β := hβ.1.continuous
  have hfd : ContDiff ℝ ω' (fderiv ℝ β) := hβ.1.fderiv_right (m := ω') (by simp)
  obtain ⟨A, _, hA⟩ := cs_bound β hcβ hβ.2 (DegreeMulRankAddOne 𝕜 n)
  have part : ∀ (w : 𝕜) (p : (Fin n → 𝕜) → ℝ), Continuous p → (∀ x, |p x| ≤ 1 + ‖x‖) → (∀ x (t : ℝ), p (x + t • (Pi.single b w : Fin n → 𝕜)) = p x) →
      Integrable (fun x => fderiv ℝ β x (Pi.single b w) * (p x : ℂ)) (Measure.pi fun _ => μ) ∧ ∫ x, fderiv ℝ β x (Pi.single b w) * (p x : ℂ) ∂(Measure.pi fun _ => μ) = 0 := by
    intro w p hpc hpb hpv
    have hc' : Continuous fun x => fderiv ℝ β x (Pi.single b w) := (hfd.continuous.clm_apply continuous_const)
    have hs' : HasCompactSupport fun x => fderiv ℝ β x (Pi.single b w) := by
      refine (hβ.2.fderiv ℝ).mono fun x hx h0 => hx ?_
      show fderiv ℝ β x (Pi.single b w) = 0
      rw [h0]; rfl
    obtain ⟨A', _, hA'⟩ := cs_bound _ hc' hs' (DegreeMulRankAddOne 𝕜 n)
    have := GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative.core μ β (fun x => fderiv ℝ β x (Pi.single b w)) (fun x => (p x : ℂ)) (fun x => nx x ^ (-DegreeMulRankAddOne 𝕜 n)) (Pi.single b w) 0 A A' hW hcβ hc'
      (Complex.continuous_ofReal.comp hpc) hA hA' (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hpb x)
      (fun x => by
        have h1 : HasDerivAt (fun t : ℝ => x + t • (Pi.single b w : Fin n → 𝕜)) (Pi.single b w) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single b w : Fin n → 𝕜)).const_add x
          simpa using this
        have h2 : HasFDerivAt β (fderiv ℝ β x) (x + (0 : ℝ) • (Pi.single b w : Fin n → 𝕜)) := by
          rw [zero_smul, add_zero]
          exact (hβ.1.differentiable (by simp)).differentiableAt.hasFDerivAt
        exact h2.comp_hasDerivAt 0 h1)
      (fun x => by simp only [hpv, zero_mul]; exact hasDerivAt_const _ _)
    exact ⟨this.2.1, by rw [this.2.2]; simp⟩
  have hinv : ∀ (w : 𝕜) (x : Fin n → 𝕜) (t : ℝ), (x + t • (Pi.single b w : Fin n → 𝕜)) a = x a := by
    intro w x t
    simp [Pi.single_apply, hab]
  have hle : ∀ x : Fin n → 𝕜, ‖x a * z‖ / ρ ≤ 1 + ‖x‖ := by
    intro x
    rw [div_le_iff₀ hρ0, norm_mul]
    have h1 : ‖x a‖ ≤ ‖x‖ := norm_le_pi_norm x a
    nlinarith [norm_nonneg z, norm_nonneg x, norm_nonneg (x a)]
  obtain ⟨i1, z1⟩ := part 1 (fun x => RCLike.re (x a * z) / ρ) ((RCLike.continuous_re.comp ((continuous_apply a).mul continuous_const)).div_const _)
    (fun x => by rw [abs_div, abs_of_pos hρ0]; exact (div_le_div_of_nonneg_right (RCLike.abs_re_le_norm _) hρ0.le).trans (hle x)) (fun x t => by rw [hinv])
  obtain ⟨i2, z2⟩ := part RCLike.I (fun x => RCLike.im (x a * z) / ρ) ((RCLike.continuous_im.comp ((continuous_apply a).mul continuous_const)).div_const _)
    (fun x => by rw [abs_div, abs_of_pos hρ0]; exact (div_le_div_of_nonneg_right (RCLike.abs_im_le_norm _) hρ0.le).trans (hle x)) (fun x t => by rw [hinv])
  have e : ∀ x, fderiv ℝ β x (ElementaryLinearMap a b z x) = (ρ : ℂ) * (fderiv ℝ β x (Pi.single b 1) * ((RCLike.re (x a * z) / ρ : ℝ) : ℂ) + fderiv ℝ β x (Pi.single b RCLike.I) * ((RCLike.im (x a * z) / ρ : ℝ) : ℂ)) := by
    intro x
    have hd : ElementaryLinearMap a b z x = RCLike.re (x a * z) • (Pi.single b 1 : Fin n → 𝕜) + RCLike.im (x a * z) • (Pi.single b RCLike.I : Fin n → 𝕜) := by
      show (Pi.single b (x a * z) : Fin n → 𝕜) = _
      rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
      congr 1
      rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one]
      exact (RCLike.re_add_im _).symm
    rw [hd, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    push_cast
    field_simp
  simp only [e]
  rw [integral_const_mul, integral_add i1 i2, z1, z2]; simp

end GeneralLinearForms.Proofs₂.ShearDerivativeIntegral
