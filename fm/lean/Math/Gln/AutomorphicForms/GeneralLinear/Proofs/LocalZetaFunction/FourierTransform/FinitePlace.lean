import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.Biinvariance
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierFinitePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded uniformlyLocallyConstant_of_aux isLocallyConstant_and_hasCompactSupport_of_ul)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → LocalTransformsPreserveTestFunctions := by
  intro hb hp lcF2 hlin _ _ lcF _ _ _ _ k _ _ v n μ _ t ρ h ht ht1
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  refine ⟨fun Ψ hΨ => ?_, two (hb k) (hp k).2.1 μ h ht ht1⟩
  have u := UL_Fv_of_UL (hb k) μ h ht ht1 (uniformlyLocallyConstant_of_aux hΨ.1 hΨ.2)
  exact ⟨isLocallyConstant_and_hasCompactSupport_of_ul u, isLocallyConstant_and_hasCompactSupport_of_ul (UL_Fb_of_UL_Fv u), bi hlin μ (lcF2 k v μ inferInstance)⟩

end GeneralLinearForms.Proofs₂.FourierFinitePlace
