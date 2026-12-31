import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.ElementFromComponents
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.IntegralClopen
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AdelicKernels

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.OrthogonalComplementPartTwo
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem main : SmoothVectors₃.AllRightTranslationProperties → LevelConvolutionPreservesSpace := by
  intro hrt k _ _ _ f M 𝒰 α hCS hα v hv
  have R := hrt k f.n
  have cg : Continuous (glInfiniteComponent : G k f.n → GL (Fin f.n) (EE k)) := GeneralLinearForms.Proofs₂.AdelicGroupComponents.cont_map _ GeneralLinearForms.Proofs₂.AdeleNormBasics.continuous_infinitePart₃
  obtain ⟨-, hLev, hc, hm⟩ := hCS.2 v hv
  haveI : CompleteSpace 𝒰 := hCS.1.completeSpace_coe
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : G k f.n → 𝒰, Φ = fun y => ⟨(α y : ℂ) • RightTranslationOperator₂ (jE (glInfiniteComponent y)) v, 𝒰.smul_mem _ (hm _)⟩ := ⟨_, rfl⟩
  have c1 : Continuous Φ := by
    rw [hΦ]
    exact Continuous.subtype_mk ((Complex.continuous_ofReal.comp hα.cont).smul (hc.comp cg)) _
  have c2 : HasCompactSupport Φ := by
    refine hα.cpt.mono fun y hy h0 => hy ?_
    have h0' : α y = 0 := h0
    rw [hΦ]
    apply Subtype.ext
    simp [h0']
  have hint : Integrable Φ Measure.haar := c1.integrable_of_hasCompactSupport c2
  refine ⟨(∫ y, Φ y ∂Measure.haar : 𝒰), Subtype.property _, ?_⟩
  funext g
  have h1 := ((BoundedContinuousFunction.evalCLM ℂ g).comp 𝒰.subtypeL).integral_comp_comm hint
  have h2 : ((BoundedContinuousFunction.evalCLM ℂ g).comp 𝒰.subtypeL) (∫ y, Φ y ∂Measure.haar) = ((∫ y, Φ y ∂Measure.haar : 𝒰) : AdelicBoundedContinuous k f.n) g := rfl
  rw [← h2, ← h1]
  unfold cv
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h3 : ((BoundedContinuousFunction.evalCLM ℂ g).comp 𝒰.subtypeL) (Φ y) = (α y : ℂ) * RightTranslationOperator₂ (jE (glInfiniteComponent y)) v g := by rw [hΦ]; rfl
  simp only [h3]
  by_cases h0 : α y = 0
  · simp [h0]
  · have := hLev _ (g * jE (glInfiniteComponent y)) (hα.fin y h0)
    rw [R.app, ← this, mul_assoc, mul_inv_cancel_left]

end GeneralLinearForms.Proofs₂.OrthogonalComplementPartTwo
