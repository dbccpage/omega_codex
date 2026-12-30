import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InductionStep.UnfoldingIntegral
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionStepUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.EisensteinSums

theorem main : AdelicAnalysis.St_bas → GodementJacquet.St_ht → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.BigCellSectionInvariance → EisensteinSums.BigCellSectionContinuous → EisensteinSums.EisensteinSumAutomorphic → EisensteinSums.BigCellUnfolding₃ → EisensteinSums.BigCellSectionWhittaker → GeneralLinearForms.LocalZetaFunction.AveragingKeepsWhittakerCoefficient → GeneralLinearForms.LocalZetaFunction.EisensteinSumOverOpenCell → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GeneralLinearForms.LocalZetaFunction.St_mod → GeneralLinearForms.LocalZetaFunction.ModulusWithGivenComponent → GeneralLinearForms.LocalZetaFunction.LevelIffLocalLevel → GeneralLinearForms.LocalZetaFunction.EisensteinWhittakerUnfolding := by
  intro hbas hht h1 _ hsecI hsecC heisA hunf hsecW hcoN hbigV _ _ _ _ _ _ _ _ _ k _ _ _ _ v i c S M b Φ z V r m g y _ hD hΦ hV hVb hUU hNP hsup hy
  obtain ⟨U, r', hU, hUb⟩ := hUU
  have hs : Continuous (sec S M b Φ constOneGLOne z) := (hsecC k i 1 S M b Φ constOneGLOne hD).comp (continuous_const.prodMk continuous_id)
  have hI := hsecI k i 1 S M b Φ constOneGLOne z hD
  have hone : IsInvariantRationalUnipotentFromRow 1 (constOneGLOne : G k 1 → ℂ) := fun _ _ _ => rfl
  have hca : ca c (sec S M b Φ constOneGLOne z) = sec S M b (co c 0 Φ) constOneGLOne z := by
    have e := hsecW k i 1 c S M b Φ constOneGLOne z hD
    rw [cd1 h1, (h1 k 1 c).top 0 constOneGLOne le_rfl] at e
    exact e
  exact core hbas hht h1 heisA hunf hcoN hbigV v i c _ _ hs hI.1 (hI.2.1 hΦ hone) hca V r m g y hV hVb U r' hU hUb hNP hsup hy

end GeneralLinearForms.Proofs₂.InductionStepUnfolding
