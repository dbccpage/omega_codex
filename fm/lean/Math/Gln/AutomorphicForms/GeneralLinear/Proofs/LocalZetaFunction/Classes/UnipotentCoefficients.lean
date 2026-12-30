import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.LevelOfTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.ZetaIntegral.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClassUnipotentCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalZetaLinearCombination

theorem main : AdelicAnalysis.St_bas → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → AdelicAnalysis.AllIdeleLogNormProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → LocalZetaFunction.AveragingKeepsWhittakerCoefficient := by
  intro hbas _ hcoC hcmp _ _ _ _ _ _ _ _ _ _ _ hcoL _ _ k _ _ _ v n c Θ m hΘ hI hNP y hy
  have hmat := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main
  unfold aJ
  rw [hcoL k n c 0 _ Θ hΘ, act_mapDomain_eq_linearCombination, Finsupp.linearCombination_apply]
  have hterm : ∀ x ∈ m.support, co c 0 Θ (y * finitePlaceEmbedding v x) = psi (algebraMap k _ c * ev v (sup 0 x)) * co c 0 Θ y := by
    intro x hx
    obtain ⟨hU, hs⟩ := GeneralLinearForms.Proofs₂.LocalZetaIntegral.unipotent_localEmbedding₂ (hbas k) v (hNP.1 x hx)
    obtain ⟨j1, j2, j3⟩ := (hcmp k n).jF v x
    have hc : y * finitePlaceEmbedding v x = finitePlaceEmbedding v x * y := by
      refine (hcmp k n).ext _ _ (by rw [map_mul, map_mul, j1, mul_one, one_mul]) fun w => ?_
      rw [map_mul, map_mul]
      by_cases hw : w = v
      · subst hw; rw [hy, mul_one, one_mul]
      · rw [j3 w hw, mul_one, one_mul]
    rw [hc, ((hcoC k n c Θ 0 hΘ hI 0 le_rfl).2.2.1 _ y (((hmat (Ad k) n).z0 _).2.2.1.1 hU)), hs]
  rw [Finsupp.sum, Finset.sum_congr rfl fun x hx => by rw [hterm x hx]]
  have := hNP.2
  rw [Finsupp.sum] at this
  simp only [smul_eq_mul, ← mul_assoc]
  rw [← Finset.sum_mul, this, one_mul]

end GeneralLinearForms.Proofs₂.ClassUnipotentCoefficients
