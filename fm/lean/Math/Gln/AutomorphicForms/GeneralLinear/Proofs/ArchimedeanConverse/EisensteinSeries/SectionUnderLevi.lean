import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.Embedding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSections
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.RealCapelliEigenvalues (split)
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk (unipotentBlock_zero)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (blockDiag_one₃ blockDiag_mul₄ shiftD)
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (ch0)
variable {k : Type} [Field k] [NumberField k] {i l n : ℕ}

lemma sec_levi (hb : St_base) (hF : BigCellSectionWellDefined) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (hS : SecD S M b Φ Φ')
    (G₁ : G k (i + l)) : ∃ (K : ℂ) (a₁ : G k i) (d₁ : G k l), ∀ a₀ d₀, sec S M b Φ Φ' z (bl a₀ d₀ * G₁) =
      K * exp (((l : ℂ) * lnd a₀ - i * lnd d₀) / 2 - z * lnd d₀) * Φ (a₀ * a₁) * Φ' (d₀ * d₁) := by
  by_cases hg : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = G₁
  · obtain ⟨D, oD, rfl⟩ := hg
    refine ⟨exp (((l : ℂ) * lnd D.a - i * lnd D.d) / 2 - z * lnd D.d) * rho S M b D.x, D.a, D.d, fun a₀ d₀ => ?_⟩
    obtain ⟨u₁, hu⟩ := shiftD D 0 a₀ d₀
    rw [unipotentBlock_zero, one_mul] at hu
    rw [hu, hF k i l S M b Φ Φ' z hS _ (show BigCellDecomposition₂.IsAdaptedToPlaces S ⟨u₁, a₀ * D.a, d₀ * D.d, D.x, D.κ⟩ from oD)]
    show exp (((l : ℂ) * lnd (a₀ * D.a) - i * lnd (d₀ * D.d)) / 2 - z * lnd (d₀ * D.d)) * Φ (a₀ * D.a) * Φ' (d₀ * D.d) * rho S M b D.x = _
    rw [(hb.om k i).lnd.2.1, (hb.om k l).lnd.2.1]
    have e : exp (((l : ℂ) * ((lnd a₀ + lnd D.a : ℝ) : ℂ) - i * ((lnd d₀ + lnd D.d : ℝ) : ℂ)) / 2 - z * ((lnd d₀ + lnd D.d : ℝ) : ℂ)) =
        exp (((l : ℂ) * lnd D.a - i * lnd D.d) / 2 - z * lnd D.d) * exp (((l : ℂ) * lnd a₀ - i * lnd d₀) / 2 - z * lnd d₀) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e]; ring
  · refine ⟨0, 1, 1, fun a₀ d₀ => ?_⟩
    have : ¬ ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = bl a₀ d₀ * G₁ := by
      rintro ⟨D, oD, hD⟩
      obtain ⟨u₁, hu⟩ := shiftD D 0 a₀⁻¹ d₀⁻¹
      rw [unipotentBlock_zero, one_mul, hD, ← mul_assoc, ← blockDiag_mul₄, inv_mul_cancel, inv_mul_cancel, blockDiag_one₃, one_mul] at hu
      exact hg ⟨_, (show BigCellDecomposition₂.IsAdaptedToPlaces S ⟨u₁, a₀⁻¹ * D.a, d₀⁻¹ * D.d, D.x, D.κ⟩ from oD), hu.symm⟩
    unfold sec; rw [dif_neg this]; simp

variable {ι : Type} [Fintype ι]

lemma gaugeCondition_restrict_archEmbedding_mul (hP : WeakEquationPermTranslateInvariance) (hsd : IsSelfDualMeasure (volume : Measure ℝ)) (A : UniformInfinitePlaces k ℝ ι) (τ : ι) (L : List CharacterEntry) (w : G k n → ℂ)
    (hw : GG volume (jA A τ) L w) (a₁ : G k n) : GG volume (MonoidHom.id _) L fun x : GL (Fin n) ℝ => w (jA A τ x * a₁) := by
  obtain ⟨y, h, rfl, hc⟩ := split A τ a₁
  have h1 := (hP ℝ volume hsd n (G k n) (jA A τ) L w hw).2.1 y
  refine gaugeCondition_congr volume _ L (gg_id_comp_mul volume (jA A τ) L _ h1 h) fun x => ?_
  show w (jA A τ x * (h * jA A τ y)) = w (h * jA A τ x * jA A τ y)
  rw [hc x, mul_assoc]

lemma translate_comp_class_id {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (w : H → ℂ) (hw : LG j w) (h : H) :
    LG (MonoidHom.id _) fun x => w (h * j x) := by
  obtain ⟨r, hr⟩ := hw
  refine ⟨r, fun g => ?_⟩
  have := hr (h * j g)
  simpa only [MonoidHom.id_apply, map_mul, mul_assoc] using this

lemma gg_mul_mp_det (hP : WeakEquationPermTranslateInvariance) (hsd : IsSelfDualMeasure (volume : Measure ℝ)) (L : List CharacterEntry) (w : GL (Fin n) ℝ → ℂ) (hw : GG volume (MonoidHom.id _) L w) (z : ℂ) :
    GG volume (MonoidHom.id _) (shiftExponents L (-z)) fun x => w x * mp x.val.det (-z) := by
  have h1 := (hP ℝ volume hsd n _ (MonoidHom.id _) L w hw).2.2.2 GeneralLinearGroup.det ((0 : ℤ), -z) fun y => rfl
  have e : L.map (· + ((0 : ℤ), -z)) = shiftExponents L (-z) := by
    unfold shiftExponents; congr 1; funext x; exact Prod.ext (by simp) (by simp)
  rw [e] at h1
  refine gaugeCondition_congr volume _ _ h1 fun x => ?_
  rw [ch0]; rfl

end GeneralLinearForms.Proofs₂.EisensteinSections
