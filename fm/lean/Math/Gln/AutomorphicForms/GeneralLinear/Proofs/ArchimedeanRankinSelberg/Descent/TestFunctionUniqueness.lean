import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Localisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightFiniteness

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.Localisation₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.RightTriangularIntegral

variable {𝕜 : Type} [RCLike 𝕜]

theorem modulus_continuous₃ : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop

theorem csα (α : 𝕜 → ℂ) (hc : HasCompactSupport α) (h0 : 0 ∉ tsupport α) : IsCompact (Units.val ⁻¹' tsupport α : Set 𝕜ˣ) :=
  (Units.isOpenEmbedding_val.isInducing.isCompact_preimage_iff
    (fun t ht => ⟨Units.mk0 t (fun h => h0 (h ▸ ht)), rfl⟩)).2 hc

theorem k0 (α : 𝕜 → ℂ) (h : 𝕜ˣ → ℂ) (τ : 𝕜ˣ) (hτ : τ ∉ (Units.val ⁻¹' tsupport α : Set 𝕜ˣ)) : α τ.val * md τ.val * h τ = 0 := by
  rw [image_eq_zero_of_notMem_tsupport hτ, zero_mul, zero_mul]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure]
  (hν : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν)

omit [BorelSpace 𝕜] in
theorem int_k (α : 𝕜 → ℂ) (hα : Continuous α) (hc : HasCompactSupport α) (h0 : 0 ∉ tsupport α) (h : 𝕜ˣ → ℂ) (hh : Continuous h) :
    Integrable (fun τ : 𝕜ˣ => α τ.val * md τ.val * h τ) ν := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro (csα α hc h0) fun τ hτ => k0 α h τ hτ)
  exact ((hα.comp Units.continuous_val).mul (Complex.continuous_ofReal.comp (modulus_continuous₃.comp Units.continuous_val))).mul hh

include hν

theorem Φcont {V : Type} [TopologicalSpace V] [FirstCountableTopology V] [LocallyCompactSpace V] (α : 𝕜 → ℂ) (hα : Continuous α) (hc : HasCompactSupport α)
    (h0 : 0 ∉ tsupport α) (H : V × 𝕜ˣ → ℂ) (hH : Continuous H) : Continuous fun v => UnitsIntegral μ fun τ => α τ.val * md τ.val * H (v, τ) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : LocallyCompactSpace 𝕜ˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  have e : (fun v => UnitsIntegral μ fun τ => α τ.val * md τ.val * H (v, τ)) = fun v => ∫ τ in (Units.val ⁻¹' tsupport α : Set 𝕜ˣ), α τ.val * md τ.val * H (v, τ) ∂ν := by
    funext v
    rw [(hν _).2, setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => k0 α (fun τ => H (v, τ)) τ hτ]
  rw [e]
  refine continuous_parametric_integral_of_continuous (f := fun v τ => α τ.val * md τ.val * H (v, τ)) ?_ (csα α hc h0)
  exact ((hα.comp (Units.continuous_val.comp continuous_snd)).mul (Complex.continuous_ofReal.comp (modulus_continuous₃.comp (Units.continuous_val.comp continuous_snd)))).mul hH

theorem eq_of_forall_test_integral_units_eq (h₁ h₂ : 𝕜ˣ → ℂ) (c₁ : Continuous h₁) (c₂ : Continuous h₂)
    (hyp : ∀ α : 𝕜 → ℂ, ContDiff ℝ ∞ α → HasCompactSupport α → 0 ∉ tsupport α → UnitsIntegral μ (fun τ => α τ.val * md τ.val * h₁ τ) = UnitsIntegral μ fun τ => α τ.val * md τ.val * h₂ τ) :
    h₁ = h₂ := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  set f : 𝕜 → ℂ := fun t => if h : t = 0 then 0 else h₁ (Units.mk0 t h) - h₂ (Units.mk0 t h) with hf
  have hfv : f ∘ Units.val = fun τ : 𝕜ˣ => h₁ τ - h₂ τ := by
    funext τ
    simp [hf, Function.comp]
  have hU : IsOpen ({0}ᶜ : Set 𝕜) := isOpen_compl_singleton
  have fc : ContinuousOn f {0}ᶜ := fun t ht => by
    have h1 : ContinuousAt (f ∘ Units.val) (Units.mk0 t ht) := by rw [hfv]; exact (c₁.sub c₂).continuousAt
    exact ((Units.isOpenEmbedding_val (R := 𝕜)).continuousAt_iff.1 h1).continuousWithinAt
  have key := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ) (fc.locallyIntegrableOn hU.measurableSet) fun g g1 g2 g3 => by
    have a1 : ContDiff ℝ ∞ fun t => (g t : ℂ) := Complex.ofRealCLM.contDiff.comp g1
    have a2 : HasCompactSupport fun t => (g t : ℂ) := g2.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    have a3 : 0 ∉ tsupport fun t => (g t : ℂ) := fun h => by
      have := g3 (closure_mono (Function.support_comp_subset Complex.ofReal_zero g) h)
      exact this rfl
    have h := hyp _ a1 a2 a3
    have i1 := (hν _).1.2 (int_k ν _ a1.continuous a2 a3 h₁ c₁)
    have i2 := (hν _).1.2 (int_k ν _ a1.continuous a2 a3 h₂ c₂)
    unfold UnitsIntegral at h
    unfold IUc at i1 i2
    rw [← sub_eq_zero, ← integral_sub i1 i2] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t = 0
    · simp [hf, ht]
    · have : (md t : ℂ) ≠ 0 := by exact_mod_cast (md_pos ht).ne'
      simp only [hf, dif_neg ht, Complex.real_smul, Units.val_mk0]
      field_simp
  have h2 : f =ᵐ[μ.restrict {0}ᶜ] 0 := (ae_restrict_iff' hU.measurableSet).2 key
  have h3 := Measure.eqOn_open_of_ae_eq h2 hU fc continuousOn_const
  funext τ
  have := h3 (show τ.val ∈ ({0}ᶜ : Set 𝕜) from τ.ne_zero)
  have e := congrFun hfv τ
  simp only [Function.comp] at e
  rw [e] at this
  exact sub_eq_zero.1 this

end GeneralLinearForms.Proofs₂.Localisation₂
