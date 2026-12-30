import Gln.AutomorphicForms.GeneralLinear.RankinSelbergFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.DeterminantCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.Growth.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.FunctionalEquationLevelRaising
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.FunctionalEquationLevel GeneralLinearForms.LocalLevelBound

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.St_base → LocalZetaFunction.TruncatedZetaOperatorStability → LevelFunctionalEquation.St_up := by
  intro hq1 hb hstR k _ _ _ v μ _ f c a φ t D hD hGs hO hCl hLj ht0 ht1
  have hChr := (GeneralLinearForms.Proofs₂.FunctionalEquationGrowth.chrD (hb.bas k) (hb.psi k).1 D hD v).1
  have htp : 0 < ‖t‖ := norm_pos_iff.2 ht0
  by_contra hcon
  push Not at hcon
  refine hO.1 ?_
  obtain ⟨hcusp, -, -⟩ := id hCl
  obtain ⟨C, hC⟩ := hcusp.bdd
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hcusp.ne
  obtain ⟨R', hR', hR'2⟩ := ((hGs.2 φ hCl).and (eventually_ge_atTop (‖pv v D.val‖ / ‖t‖))).exists
  have e1 : ‖pv v D.val‖ ≤ ‖t‖ * (‖pv v D.val‖ / ‖t‖) := by rw [mul_div_cancel₀ _ htp.ne']
  have h1 := hstR k v f.n μ (G k f.n) (finitePlaceEmbedding v) φ _ _ t C (‖pv v D.val‖ / ‖t‖) R' hChr ht0 ht1 hLj hC e1
    (e1.trans (mul_le_mul_of_nonneg_left hR'2 htp.le)) (-(a : ℤ)) g
  rw [← GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore.ballChar_eq_indicatorChar, ← GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore.ballChar_eq_indicatorChar, hR' _ g,
    GeneralLinearForms.Proofs₂.LevelDeterminantCutoff.cut_zero (hb.bas k) v f.n _ (by positivity) _ (by
      rw [neg_neg, zpow_natCast]; exact hcon)] at h1
  have h2 : c (-(a : ℤ)) * φ g = 0 := by rw [← h1]; simp [LocalMatrixIntegral]
  exact (mul_eq_zero.1 h2).resolve_right hg

end GeneralLinearForms.Proofs₂.FunctionalEquationLevelRaising
