import Gln.AutomorphicForms.GeneralLinear.ArchimedeanBounds.Statement
import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

theorem sq_le {X : Type} [MeasurableSpace X] (ν : Measure X) (ρ G : X → ℝ≥0∞) (hρ : Measurable ρ) (hG : Measurable G) :
    (∫⁻ x, ρ x * G x ∂ν) ^ 2 ≤ (∫⁻ x, ρ x ∂ν) * ∫⁻ x, ρ x * G x ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two (f := fun x => ρ x ^ (1 / 2 : ℝ)) (g := fun x => ρ x ^ (1 / 2 : ℝ) * G x)
    (by fun_prop) (by fun_prop)
  have e1 : ∀ x, (ρ x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = ρ x := fun x => by rw [← ENNReal.rpow_mul]; norm_num
  have e2 : ∀ x, ρ x ^ (1 / 2 : ℝ) * (ρ x ^ (1 / 2 : ℝ) * G x) = ρ x * G x := fun x => by
    rw [← mul_assoc, ← sq, ← ENNReal.rpow_two, e1]
  have e3 : ∀ x, (ρ x ^ (1 / 2 : ℝ) * G x) ^ (2 : ℝ) = ρ x * G x ^ 2 := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e1, ENNReal.rpow_two]
  simp only [Pi.mul_apply, e1, e2, e3] at h
  refine (pow_le_pow_left' h 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num

theorem young {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure X) (lam : Measure Y) [SFinite ν] [SFinite lam]
    (ρ : X → ℝ≥0∞) (G : Y → X → ℝ≥0∞) (B : ℝ≥0∞) (hρ : Measurable ρ) (hG : Measurable (Function.uncurry G))
    (hB : ∀ x, ∫⁻ y, G y x ^ 2 ∂lam ≤ B) (hfin : ∀ x, ρ x ≠ ⊤) (hI : ∫⁻ x, ρ x ∂ν ≠ ⊤) :
    ∫⁻ y, (∫⁻ x, ρ x * G y x ∂ν) ^ 2 ∂lam ≤ (∫⁻ x, ρ x ∂ν) ^ 2 * B := by
  calc _ ≤ ∫⁻ y, (∫⁻ x, ρ x ∂ν) * ∫⁻ x, ρ x * G y x ^ 2 ∂ν ∂lam :=
        lintegral_mono fun y => sq_le ν ρ (G y) hρ (hG.of_uncurry_left)
    _ = (∫⁻ x, ρ x ∂ν) * ∫⁻ x, ∫⁻ y, ρ x * G y x ^ 2 ∂lam ∂ν := by
        rw [lintegral_const_mul' _ _ hI, lintegral_lintegral_swap]
        exact ((hρ.comp measurable_snd).mul (hG.pow_const 2)).aemeasurable
    _ ≤ (∫⁻ x, ρ x ∂ν) * ∫⁻ x, ρ x * B ∂ν := by
        gcongr with x
        rw [lintegral_const_mul' _ _ (hfin x)]; gcongr; exact hB x
    _ = _ := by rw [lintegral_mul_const _ hρ]; ring

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem lcG : LocallyCompactSpace (GL (Fin n) 𝕜) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (LocallyCompactSpace (_ → _ → _))
  infer_instance
theorem scG : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (_ → _ → _))
  exact sc_units _

theorem realDegree_pos₄ : 0 < dd 𝕜 := Module.finrank_pos
theorem realDegree_le_two : dd 𝕜 ≤ 2 := RCLike.finrank_le_two 𝕜

theorem det_ne (g : GL (Fin n) 𝕜) : ‖g.val.det‖ ≠ 0 := by
  simpa using g.det_ne_zero
theorem logDet_eq_mul_log_norm_det (g : GL (Fin n) 𝕜) : ld g = dd 𝕜 * Real.log ‖g.val.det‖ := by simp [ld, md]
theorem logDet_mul₃ (g h : GL (Fin n) 𝕜) : ld (g * h) = ld g + ld h := by
  simp only [logDet_eq_mul_log_norm_det, Units.val_mul, det_mul, norm_mul]; rw [Real.log_mul (det_ne g) (det_ne h)]; ring
theorem logDet_one₂ : ld (1 : GL (Fin n) 𝕜) = 0 := by simp [logDet_eq_mul_log_norm_det]
theorem continuous_logDet₂ : Continuous (ld : GL (Fin n) 𝕜 → ℝ) := by
  have : (ld : GL (Fin n) 𝕜 → ℝ) = fun g => dd 𝕜 * Real.log ‖g.val.det‖ := funext logDet_eq_mul_log_norm_det
  rw [this]
  exact continuous_const.mul ((Units.continuous_val.matrix_det.norm).log det_ne)
theorem ld_eq_zero_of_uni (hm : ReductionTheory.St_mat) (y : GL (Fin n) 𝕜) (hy : Uni y) : ld y = 0 := by
  have := congrArg Units.val (((hm 𝕜 n).z0 y).2.2.2.2.2.2 hy)
  rw [logDet_eq_mul_log_norm_det]; simp at this; simp [this]
theorem ld_dg_eq_mul_sum_log_norm (t : Fin n → 𝕜ˣ) : ld (dg t) = dd 𝕜 * ∑ i, Real.log ‖(t i).val‖ := by
  rw [logDet_eq_mul_log_norm_det, ← Real.log_prod (by simp)]; simp [dg, det_diagonal]
theorem norm_additiveChar (x : 𝕜) : ‖ek x‖ = 1 := by
  have : (2 * Real.pi * I * dd 𝕜 * (RCLike.re x : ℝ) : ℂ) = ((2 * Real.pi * dd 𝕜 * RCLike.re x : ℝ) : ℂ) * I := by push_cast; ring
  rw [ek, this, norm_exp_ofReal_mul_I]
theorem enorm_uni_mul_of_tyN {f : GL (Fin n) 𝕜 → ℂ} (h : TyN ek f) (y g) (hy : Uni y) : ‖f (y * g)‖ₑ = ‖f g‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, h y g hy, norm_mul, norm_additiveChar, one_mul]
theorem whittakerType_convolution (ν : Measure (GL (Fin n) 𝕜)) (α) {f : GL (Fin n) 𝕜 → ℂ} (h : TyN ek f) : TyN ek (cj ν (MonoidHom.id _) α f) := by
  intro y g hy
  simp only [AdaptedFunctions.cj, MonoidHom.id_apply, mul_assoc, h y _ hy]
  rw [← integral_const_mul]; congr 1; ext x; ring
theorem uni_conj (hm : ReductionTheory.St_mat) (t : Fin n → 𝕜ˣ) (y : GL (Fin n) 𝕜) (hy : Uni y) : ∃ y', Uni y' ∧ dg t * y = y' * dg t := by
  have h := (hm 𝕜 n).dg
  have e : dg t⁻¹ = (dg t)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← h.1, inv_mul_cancel]; ext; simp [dg, one_apply, diagonal]
  refine ⟨(dg t⁻¹)⁻¹ * y * dg t⁻¹, ((hm 𝕜 n).z0 _).2.1.2 (h.2.2.2 0 _ y (((hm 𝕜 n).z0 _).2.1.1 hy)), by rw [e]; group⟩
theorem enorm_convolution_le_lintegral (ν : Measure (GL (Fin n) 𝕜)) [ν.IsMulLeftInvariant] (α) (hα : IsContinuousCompactSupport₅ α) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (v : GL (Fin n) 𝕜 → ℂ) (a g : GL (Fin n) 𝕜) (Ω : Set (GL (Fin n) 𝕜)),
    MeasurableSet Ω → (∀ x ∈ tsupport α, g * x ∈ Ω) → ‖cj ν (MonoidHom.id _) α v (a * g)‖ₑ ≤ A * ∫⁻ z in Ω, ‖v (a * z)‖ₑ ∂ν := by
  obtain ⟨C, hC⟩ := hα.1.bounded_above_of_compact_support hα.2
  refine ⟨ENNReal.ofReal C, by simp, fun v a g Ω hΩ h => ?_⟩
  rw [← lintegral_indicator hΩ, ← lintegral_mul_left_eq_self _ g, ← lintegral_const_mul' _ _ (by simp)]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
  by_cases hx : x ∈ tsupport α
  · simp only [Set.indicator_of_mem (h x hx), enorm_mul, MonoidHom.id_apply, mul_assoc]
    gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC x)
  · simp [image_eq_zero_of_notMem_tsupport hx]

end GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound
