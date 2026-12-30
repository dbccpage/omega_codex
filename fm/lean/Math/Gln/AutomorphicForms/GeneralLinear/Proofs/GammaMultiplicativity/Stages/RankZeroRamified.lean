import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Stages.RankZero

open NumberField IsDedekindDomain RamanujanSelberg Matrix Filter MeasureTheory
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.Proofs₂.RankZeroStage

namespace GeneralLinearForms.Proofs₂.RankZeroRamified

theorem main : GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → RankZeroCoefficientsVanish := by
  intro _ _ _ _ k _ _ v μ _ ϖ t n i h F c hF hSer η e he
  obtain ⟨g, hg⟩ : ∃ g, F g ≠ 0 := by
    by_contra hh; push Not at hh; exact hF (funext hh)
  obtain ⟨R, hR⟩ := ((hSer η).2 g).exists
  have h1 := hR e 1
  have hz : restrictToDetValuation e (TruncatedTraceCharacter₂ v 0 R) = 0 := by
    funext x
    unfold restrictToDetValuation
    rw [if_neg]
    · rfl
    · rw [Matrix.det_isEmpty, map_one, ← WithZero.exp_zero]
      intro hh
      have := WithZero.exp_injective hh
      omega
  have h0 : LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v 0 R)) (NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F) g) 1 = 0 := by
    unfold LocalMatrixIntegral; rw [hz]; simp
  rw [h0] at h1
  have hL : NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F) g 1 ≠ 0 := by
    unfold NormalizedBlockRestriction auxiliaryLocalDatum₂
    rw [lo_one, one_mul, map_one]
    have hc : cx v η.1⁻¹ (GeneralLinearGroup.det g) ≠ 0 := by
      unfold cx
      exact Units.ne_zero _
    simpa using ⟨hg, hc⟩
  exact (mul_eq_zero.mp h1.symm).resolve_right hL

end GeneralLinearForms.Proofs₂.RankZeroRamified
