import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.TestFunctionUniqueness

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.Localisation₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.RightTriangularIntegral

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure]
  (hν : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν)
include hν

theorem loc2 (l : ℕ) (H₁ H₂ : (Fin l → Fin 1 → 𝕜) × 𝕜ˣ → ℂ) (c₁ : Continuous H₁) (c₂ : Continuous H₂)
    (hyp : ∀ (α : 𝕜 → ℂ) (η : (Fin l → Fin 1 → 𝕜) → ℂ), ContDiff ℝ ∞ α → HasCompactSupport α → 0 ∉ tsupport α → ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ v, η v * UnitsIntegral μ (fun τ => α τ.val * md τ.val * H₁ (v, τ)) ∂muM μ l 1 = ∫ v, η v * UnitsIntegral μ (fun τ => α τ.val * md τ.val * H₂ (v, τ)) ∂muM μ l 1) : H₁ = H₂ := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : (muM μ l 1).IsAddHaarMeasure := by
    unfold muM
    have : (Measure.pi fun _ : Fin 1 => μ).IsAddHaarMeasure := inferInstance
    have : SigmaFinite (Measure.pi fun _ : Fin 1 => μ) := inferInstance
    infer_instance
  have key : ∀ α : 𝕜 → ℂ, ContDiff ℝ ∞ α → HasCompactSupport α → 0 ∉ tsupport α → ∀ v : Fin l → Fin 1 → 𝕜,
      UnitsIntegral μ (fun τ => α τ.val * md τ.val * H₁ (v, τ)) = UnitsIntegral μ fun τ => α τ.val * md τ.val * H₂ (v, τ) := by
    intro α a1 a2 a3
    have f1 := Φcont μ ν hν α a1.continuous a2 a3 H₁ c₁
    have f2 := Φcont μ ν hν α a1.continuous a2 a3 H₂ c₂
    have h := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := muM μ l 1) (f1.sub f2).locallyIntegrable fun g g1 g2 => by
      have b1 : ContDiff ℝ ∞ fun t => (g t : ℂ) := Complex.ofRealCLM.contDiff.comp g1
      have b2 : HasCompactSupport fun t => (g t : ℂ) := g2.comp_left (g := Complex.ofReal) Complex.ofReal_zero
      have h := hyp α _ a1 a2 a3 b1 b2
      have i1 : Integrable (fun v => (g v : ℂ) * UnitsIntegral μ fun τ => α τ.val * md τ.val * H₁ (v, τ)) (muM μ l 1) := (b1.continuous.mul f1).integrable_of_hasCompactSupport (μ := muM μ l 1) b2.mul_right
      have i2 : Integrable (fun v => (g v : ℂ) * UnitsIntegral μ fun τ => α τ.val * md τ.val * H₂ (v, τ)) (muM μ l 1) := (b1.continuous.mul f2).integrable_of_hasCompactSupport (μ := muM μ l 1) b2.mul_right
      rw [← sub_eq_zero, ← integral_sub i1 i2] at h
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [Complex.real_smul, Pi.sub_apply, Pi.mul_apply]
      ring
    have h2 : (fun v => UnitsIntegral μ fun τ => α τ.val * md τ.val * H₁ (v, τ)) =ᵐ[muM μ l 1] fun v => UnitsIntegral μ fun τ => α τ.val * md τ.val * H₂ (v, τ) :=
      h.mono fun v hv => sub_eq_zero.1 hv
    exact fun v => congrFun ((f1.ae_eq_iff_eq (muM μ l 1) f2).1 h2) v
  funext p
  have := eq_of_forall_test_integral_units_eq μ ν hν (fun τ => H₁ (p.1, τ)) (fun τ => H₂ (p.1, τ)) (c₁.comp (Continuous.prodMk_right p.1)) (c₂.comp (Continuous.prodMk_right p.1))
    fun α a1 a2 a3 => key α a1 a2 a3 p.1
  exact congrFun this p.2

omit hν [BorelSpace 𝕜] [BorelSpace 𝕜ˣ] [MeasurableSpace 𝕜] [μ.IsAddHaarMeasure] [ν.IsHaarMeasure] in
theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → EqOfTestIntegralsEq := by
  intro hch hhu 𝕜 _ _ _ μ hμ l x c₁ c₂ a h₁ h₂ hyp p
  obtain ⟨hb, ν, hH, hν⟩ := hhu 𝕜 μ hμ
  have chc : Continuous (ArchimedeanWhittaker.ch x : 𝕜ˣ → ℂ) := ((hch 𝕜).2.2.2.1 x).1
  have chne : ∀ t : 𝕜ˣ, ArchimedeanWhittaker.ch x t ≠ 0 := fun t => (((hch 𝕜).2.2.2.1 x).2.2 t 1).2.1
  have cc : ∀ c : (Fin l → Fin 1 → 𝕜) × 𝕜ˣ → ℂ, Continuous c → Continuous fun q : (Fin l → Fin 1 → 𝕜) × 𝕜ˣ => c (q.1, a / q.2) / ArchimedeanWhittaker.ch x q.2 := fun c hc =>
    (hc.comp (continuous_fst.prodMk (continuous_const.div' continuous_snd))).div (chc.comp continuous_snd) fun q => chne _
  have e : ∀ (c : (Fin l → Fin 1 → 𝕜) × 𝕜ˣ → ℂ) (α : 𝕜 → ℂ) (v : Fin l → Fin 1 → 𝕜),
      (fun τ : 𝕜ˣ => α τ.val * md τ.val * (c (v, a / τ) / ArchimedeanWhittaker.ch x τ)) = fun τ => α τ.val * md τ.val / ArchimedeanWhittaker.ch x τ * c (v, a / τ) := fun c α v => by
    funext τ; ring
  have := loc2 μ ν hν l _ _ (cc c₁ h₁) (cc c₂ h₂) fun α η a1 a2 a3 b1 b2 => by
    simp only [e]
    exact hyp α η a1 a2 a3 b1 b2
  have h := congrFun this (p.1, a / p.2)
  simp only [div_div_cancel] at h
  exact (div_left_inj' (chne _)).1 h

end GeneralLinearForms.Proofs₂.Localisation₂
