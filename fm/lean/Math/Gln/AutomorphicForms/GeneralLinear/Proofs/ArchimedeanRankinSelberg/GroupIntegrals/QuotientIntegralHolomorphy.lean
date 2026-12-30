import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.HolomorphicFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.IwasawaMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegrandMeasurability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.IwasawaIntegrationMeasure

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {r : ℕ}

theorem inI_eq_ite (F : GL (Fin r) 𝕜 → ℂ) (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) :
    inI F o t = if (∀ i, t i ≠ 0) then F (gm (of.symm (diagonal t)) * o) * ∏ i : Fin r, mp (t i) (2 * i.val - r) else 0 := by
  unfold inI
  by_cases h : ∀ i, t i ≠ 0
  · rw [dif_pos h, if_pos h]
    congr 3
    symm
    apply GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_eq
    show diagonal t = (dg fun i => Units.mk0 _ (h i)).val
    simp [dg]
  · rw [dif_neg h, if_neg h]

theorem measurable_modulusPow (c : ℂ) : Measurable fun t : 𝕜 => mp t c := by
  unfold mp md
  have h1 : Measurable fun t : 𝕜 => Real.log (‖t‖ ^ dd 𝕜) := Real.measurable_log.comp (measurable_norm.pow_const _)
  exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp h1))

theorem measurable_inI_of_continuous (F : GL (Fin r) 𝕜 → ℂ) (hF : Continuous F) : Measurable fun p : GL (Fin r) 𝕜 × (Fin r → 𝕜) => inI F p.1 p.2 := by
  simp only [inI_eq_ite]
  have hV : MeasurableSet {p : GL (Fin r) 𝕜 × (Fin r → 𝕜) | ∀ i, p.2 i ≠ 0} := by
    have : {p : GL (Fin r) 𝕜 × (Fin r → 𝕜) | ∀ i, p.2 i ≠ 0} = ⋂ i, {p | p.2 i ≠ 0} := by ext p; simp
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    exact (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const).compl
  refine Measurable.ite hV ?_ measurable_const
  have hd : Measurable fun t : Fin r → 𝕜 => (of.symm (diagonal t) : Mx r 𝕜) := by
    refine measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_
    show Measurable fun t : Fin r → 𝕜 => diagonal t a b
    by_cases hab : a = b
    · subst hab; simpa using measurable_pi_apply a
    · simp [Matrix.diagonal_apply_ne _ hab]
  have hg : Measurable fun p : GL (Fin r) 𝕜 × (Fin r → 𝕜) => gm (of.symm (diagonal p.2)) * p.1 :=
    ((GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_meas.comp hd).comp measurable_snd).mul measurable_fst
  refine (hF.measurable.comp hg).mul ?_
  exact Finset.measurable_prod _ fun i _ => (measurable_modulusPow _).comp ((measurable_pi_apply i).comp measurable_snd)

theorem main : JacquetFunctionals.St_hint → IwasawaDecompositionBounds₂ → IntegralHolomorphicUnderMajorant := by
  intro hint hiw 𝕜 _ _ _ μ hμ r ν hν Φ U G hU hc hd hG hb
  have := hν.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hK : MeasurableSet {p : GL (Fin r) 𝕜 × (Fin r → 𝕜) | IsUnitaryGL p.1} :=
    measurable_fst ((hiw 𝕜 r).1.isClosed.measurableSet)
  have hae : ∀ᵐ p ∂ν.prod (Measure.pi fun _ : Fin r => μ), IsUnitaryGL p.1 := Measure.quasiMeasurePreserving_fst.ae hν.2.1
  have hi : ∀ s ∈ U, INi μ ν (Φ s) := fun s hs =>
    Integrable.mono' hG (measurable_inI_of_continuous _ (hc s hs)).aestronglyMeasurable (hae.mono fun p hp => hb s hs p hp)
  have hIN : ∀ s ∈ U, UnipotentQuotientIntegral₄ μ ν (Φ s) = ∫ p, inI (Φ s) p.1 p.2 ∂ν.prod (Measure.pi fun _ : Fin r => μ) := fun s hs => (integral_prod _ (hi s hs)).symm
  have hcut : ∀ s ∈ U, UnipotentQuotientIntegral₄ μ ν (Φ s) = ∫ p, (if IsUnitaryGL p.1 then inI (Φ s) p.1 p.2 else 0) ∂ν.prod (Measure.pi fun _ : Fin r => μ) := by
    intro s hs
    rw [hIN s hs]
    exact integral_congr_ae (hae.mono fun p hp => by simp only [if_pos hp])
  refine ⟨hi, fun s₀ hs₀ => ?_, fun s hs => ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
    have hD := hint _ (ν.prod (Measure.pi fun _ : Fin r => μ)) (fun p s => if IsUnitaryGL p.1 then inI (Φ s) p.1 p.2 else 0) (fun p => if IsUnitaryGL p.1 then G p else 0) s₀ ε hε
      (by
        have := hG.indicator hK
        refine this.congr (Filter.Eventually.of_forall fun p => ?_)
        simp only [Set.indicator, Set.mem_setOf_eq])
      (fun s hs => (Measurable.ite hK (measurable_inI_of_continuous _ (hc s (hball hs))) measurable_const).aestronglyMeasurable)
      (fun p => by
        by_cases hp : IsUnitaryGL p.1
        · simp only [if_pos hp, inI_eq_ite]
          by_cases ht : ∀ i, p.2 i ≠ 0
          · simp only [if_pos ht]
            exact ((hd _).mono hball).mul_const _
          · simp only [if_neg ht]; exact differentiableOn_const _
        · simp only [if_neg hp]; exact differentiableOn_const _)
      (fun p s hs => by
        by_cases hp : IsUnitaryGL p.1
        · simp only [if_pos hp]; exact hb s (hball hs) p hp
        · simp only [if_neg hp, norm_zero, le_refl])
    refine (hD.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hU.mem_nhds hs₀] with s hs
    exact hcut s hs
  · rw [hIN s hs]
    exact norm_integral_le_of_norm_le hG (hae.mono fun p hp => hb s hs p hp)

end GeneralLinearForms.Proofs₂.IwasawaIntegrandMeasurability
