import Gln.ArtinConjecture.GaloisFields.Analysis.SpectralTheorem.BorelFunctionalCalculus
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory BoundedContinuousFunction Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CommutingSpectralTheorem

variable {ι : Type} [Countable ι] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {T : ι → H →L[ℂ] H} {μ : H → Measure (ι → ℂ)} {hat : ((ι → ℂ) →ᵇ ℂ) → H →L[ℂ] H}

theorem isBoundedMeasurableFun_star {f : (ι → ℂ) → ℂ} (hf : IsBoundedMeasurableFun f) : IsBoundedMeasurableFun (star f) :=
  ⟨Complex.continuous_conj.measurable.comp hf.1,
    by obtain ⟨B, hB⟩ := hf.2; exact ⟨B, fun x => by simpa using hB x⟩⟩

theorem isBoundedMeasurableFun_smul (c : ℂ) {f : (ι → ℂ) → ℂ} (hf : IsBoundedMeasurableFun f) : IsBoundedMeasurableFun (c • f) :=
  ⟨hf.1.const_smul c, by
    obtain ⟨B, hB⟩ := hf.2
    exact ⟨‖c‖ * B, fun x => by
      rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)⟩⟩

theorem isBoundedMeasurableFun_add {f f' : (ι → ℂ) → ℂ} (hf : IsBoundedMeasurableFun f) (hf' : IsBoundedMeasurableFun f') : IsBoundedMeasurableFun (f + f') :=
  ⟨hf.1.add hf'.1, by
    obtain ⟨B, hB⟩ := hf.2; obtain ⟨C, hC⟩ := hf'.2
    exact ⟨B + C, fun x => (norm_add_le _ _).trans (add_le_add (hB x) (hC x))⟩⟩

theorem Phi_one (hC : Calc T μ hat) : Phi hC 1 = 1 := by
  refine Phi_eq hC 1 isBoundedMeasurableFun_one 1 fun a b => ?_
  show E μ (SL 1 a b) ⇑(1 : (ι → ℂ) →ᵇ ℂ) = _
  rw [K1' hC, hC.one]

theorem Phi_star (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) :
    Phi hC (star f) = star (Phi hC f) := by
  refine Phi_eq hC _ (isBoundedMeasurableFun_star hf) _ fun a b => ?_
  rw [sesquilinearForm_star_eq_conj hC f hf, ← Phi_inner hC f hf, inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem Phi_smul (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (c : ℂ) :
    Phi hC (c • f) = c • Phi hC f := by
  refine Phi_eq hC _ (isBoundedMeasurableFun_smul c hf) _ fun a b => ?_
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, Phi_inner hC f hf]
  exact E_smul_f μ c f _

theorem Phi_add (hC : Calc T μ hat) (f f' : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (hf' : IsBoundedMeasurableFun f') :
    Phi hC (f + f') = Phi hC f + Phi hC f' := by
  have := hC.fin
  refine Phi_eq hC _ (isBoundedMeasurableFun_add hf hf') _ fun a b => ?_
  rw [ContinuousLinearMap.add_apply, inner_add_right, Phi_inner hC f hf, Phi_inner hC f' hf']
  exact E_add_f μ f f' hf hf' _ (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one a b)

theorem borelCalculus_boundedContinuous_mul (hC : Calc T μ hat) (g₀ : (ι → ℂ) →ᵇ ℂ) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) :
    Phi hC (⇑g₀ * f) = hat g₀ * Phi hC f := by
  refine Phi_eq hC _ ((isBoundedMeasurableFun_boundedContinuous g₀).mul hf) _ fun a b => ?_
  rw [sesquilinearForm_mul_eq_adjoint hC g₀ f hf, ← Phi_inner hC f hf, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_left]

theorem Phi_mul (hC : Calc T μ hat) (f f' : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (hf' : IsBoundedMeasurableFun f') :
    Phi hC (f * f') = Phi hC f * Phi hC f' := by
  refine Phi_eq hC _ (hf.mul hf') _ fun a b => ?_
  rw [mul_comm f f', shuffle, ContinuousLinearMap.mul_apply, Phi_inner hC f hf]
  unfold sf
  refine tr hC (isBoundedMeasurableFun_of_mem_sesquilinearList hf' _ _) (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _) (fun g => ?_) f hf
  rw [← shuffle, show f' * ⇑g = ⇑g * f' from mul_comm _ _, ← Phi_inner hC _ ((isBoundedMeasurableFun_boundedContinuous g).mul hf'),
    borelCalculus_boundedContinuous_mul hC g f' hf', ContinuousLinearMap.mul_apply, K1' hC]

theorem Phi_norm (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (w : H) :
    ‖Phi hC f w‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ w := by
  have h2 : ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ w = ((∫ x, ‖f x‖ ^ 2 ∂μ w : ℝ) : ℂ) := integral_ofReal
  have h1 : ((‖Phi hC f w‖ ^ 2 : ℝ) : ℂ) = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ w := by
    have h0 : ⟪Phi hC f w, Phi hC f w⟫_ℂ = ((‖Phi hC f w‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
    rw [Complex.ofReal_pow, ← h0, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← Phi_star hC f hf, ← ContinuousLinearMap.mul_apply,
      ← Phi_mul hC _ _ (isBoundedMeasurableFun_star hf) hf, Phi_inner hC _ ((isBoundedMeasurableFun_star hf).mul hf), sesquilinearForm_self_eq_integral hC _ ((isBoundedMeasurableFun_star hf).mul hf)]
    congr 1; ext x
    simp only [Pi.mul_apply, Pi.star_apply]
    rw [Complex.ofReal_pow]
    exact Complex.conj_mul' (f x)
  exact_mod_cast h1.trans h2

theorem Phi_comm (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (A : H →L[ℂ] H)
    (hA : ∀ i, Commute A (T i) ∧ Commute A (star (T i))) : Commute A (Phi hC f) := by
  show A * Phi hC f = Phi hC f * A
  ext b; refine ext_inner_left ℂ fun a => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Phi_inner hC f hf,
    sesquilinearForm_adjoint_of_commute hC f hf A hA, ← ContinuousLinearMap.adjoint_inner_left, Phi_inner hC f hf]


def clampedCoordinate (i : ι) (R : ℝ) (hR : 0 < R) : (ι → ℂ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => x i / ((max 1 (‖x i‖ / R) : ℝ) : ℂ))
    ((continuous_apply i).div (Complex.continuous_ofReal.comp
      (continuous_const.max ((continuous_apply i).norm.div_const R)))
      (fun x => Complex.ofReal_ne_zero.2 (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))))) R
    (fun x => by
      have hm : 0 < max 1 (‖x i‖ / R) := lt_of_lt_of_le one_pos (le_max_left _ _)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le, div_le_iff₀ hm]
      have := le_max_right 1 (‖x i‖ / R)
      rw [div_le_iff₀ hR] at this
      linarith)

theorem clamp_eq (i : ι) (R : ℝ) (hR : 0 < R) (x : ι → ℂ) (h : ‖x i‖ ≤ R) :
    clampedCoordinate i R hR x = x i := by
  have : max 1 (‖x i‖ / R) = 1 := max_eq_left ((div_le_one hR).2 h)
  simp [clampedCoordinate, this]

theorem Phi_coord (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (i : ι)
    (hfi : IsBoundedMeasurableFun (fun x => x i * f x)) : Phi hC (fun x => x i * f x) = T i * Phi hC f := by
  have hR : (0 : ℝ) < ‖T i‖ + 1 := by positivity
  have hgen : hat (clampedCoordinate i _ hR) = T i :=
    hC.gen i _ (fun x hx => clamp_eq i _ hR x (by linarith))
  have hae : ∀ v, (fun x => x i * f x) =ᵐ[μ v] (⇑(clampedCoordinate i _ hR) * f) := fun v =>
    (hC.supp v).mono fun x hx => by
      simp only [Pi.mul_apply]; rw [clamp_eq i _ hR x (by linarith [hx i])]
  have h1 : Phi hC (fun x => x i * f x) = Phi hC (⇑(clampedCoordinate i _ hR) * f) :=
    Phi_eq hC _ hfi _ fun a b => by
      rw [Phi_inner hC _ ((isBoundedMeasurableFun_boundedContinuous _).mul hf)]; exact E_congr μ _ _ hae _
  rw [h1, borelCalculus_boundedContinuous_mul hC _ f hf, hgen]

theorem spec_of_calc (hC : Calc T μ hat) : ∃ Φ : ((ι → ℂ) → ℂ) → H →L[ℂ] H, Φ 1 = 1 ∧
    ∀ m, IsBoundedMeasurableFun m → (∀ w, ‖Φ m w‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ w) ∧ Φ (star m) = star (Φ m) ∧
      (∀ c : ℂ, Φ (c • m) = c • Φ m) ∧
      (∀ m', IsBoundedMeasurableFun m' → Φ (m * m') = Φ m * Φ m' ∧ Φ (m + m') = Φ m + Φ m') ∧
      (∀ i, IsBoundedMeasurableFun (fun x => x i * m x) → Φ (fun x => x i * m x) = T i * Φ m) ∧
      ∀ A : H →L[ℂ] H, (∀ i, Commute A (T i) ∧ Commute A (star (T i))) → Commute A (Φ m) :=
  ⟨Phi hC, Phi_one hC, fun m hm => ⟨Phi_norm hC m hm, Phi_star hC m hm, Phi_smul hC m hm,
    fun m' hm' => ⟨Phi_mul hC m m' hm hm', Phi_add hC m m' hm hm'⟩,
    fun i hi => Phi_coord hC m hm i hi, fun A hA => Phi_comm hC m hm A hA⟩⟩

end ArtinGaloisProofs.CommutingSpectralTheorem
