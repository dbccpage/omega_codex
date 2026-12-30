import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TwistedForms.NormTwistExistence
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.DeterminantTwist

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantNormTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.RealGroupAdmissibility (sd_vol)
open GeneralLinearForms.Proofs₂.EisensteinVerticalLines (gg_exp_lnd_mul)

theorem main : TwistsAndSmoothing.DetTwistPreservesCuspForms → GodementJacquet.St_ht → GodementJacquet.St_ht2 → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_dif → AdelicAnalysis.TrivialExtensionDatumExists → AdelicAnalysis.St_cusp → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → RankinSelbergIntegrals.ExistsPreparedData → ArchimedeanParameters.St_cs → ArchimedeanModels.PrincipalSeriesModelExists → ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → CuspFormArchimedeanListsExist := by
  intro htw hht hht2 hln hdif hdat hcusp _ hc hm hprep hcs hmod hP k _ _ _ _ A e S b y _ hPar
  obtain ⟨M, 𝒰, -, hCS, hne, -⟩ := hcs k e S b hPar
  obtain ⟨L, hL, -⟩ := hmod k ℝ volume (k →+* ℂ) A 1 e M 𝒰 sd_vol (Or.inl rfl) hCS hne
  refine ⟨L, hL, fun S' hS' _ hU => ?_⟩
  obtain ⟨φ, hCl, hAA⟩ := core htw hht hht2 hln hdif hdat hcusp hm hprep k e S' b 1 (-y) (fun v hv => hPar v fun h => hv (hS' h)) hU
  simp only [neg_neg] at hAA
  have e1 : (fun g => exp (-(y : ℂ) * lnd g) * φ g) = fun g => φ g * Real.exp (-y * lnd g) := funext fun g => by
    push_cast; ring
  refine ⟨fun g => exp (-(y : ℂ) * lnd g) * φ g, by rw [e1]; exact hAA, fun τ => gg_exp_lnd_mul hc hln hP A τ (L τ) φ (hL.2 φ hCl τ).1 y⟩

end GeneralLinearForms.Proofs₂.DeterminantNormTwist
