import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Cutoff.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelCutOnPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts
open GeneralLinearForms.EigenvectorFromZeros (uh)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (near_one near_mono o_lev)
open GeneralLinearForms.Proofs₂.CutoffWhittakerCoefficient (z00 whittaker_coefficient_act_eq_mul)

theorem main : ConverseTheoremPreliminaries.St_base → EigenvectorFromZeros.AdelicBasicFactsHold → RecurrencesAndSeparation.CoefficientTranslationLinearity → EisensteinSums.MirabolicCoefficientProperties → LevelCuts.St_cut → LevelCuts.FiniteTranslateCutOperator := by
  intro _ K hL hC hcut k _ _ _ _ _ S M _ hD _ m
  obtain ⟨μ, U, _, hM', hμ, hU, hU4, hΛ⟩ := hcut k m S M hD
  have hM := hD.2.1
  have hon : ∀ y ∈ μ.support, IsTrivialOffPlaces S y := fun y hy => (hμ y hy).1
  refine ⟨μ, EigenvectorFromZeros.aS 1 U, hon, ?_, fun Θ hc hi hlv => ?_⟩
  · obtain ⟨b, η', hη', hb, _, e⟩ := hU4 1 (near_one _ _) ((K.mat _ _).qs m).1
    have E : ∃ b : G k (m + 1), Uni b ∧ ∃ η ∈ U, uh (1 : G k m) = b * η :=
      ⟨b, ((K.mat _ _).z0 b).1.2 hb, η', hη', by rw [map_one]; exact e⟩
    rw [EigenvectorFromZeros.aS, dif_pos E]
    intro h0
    have := GeneralLinearForms.Proofs₂.UnipotentMeanFiniteSum.norm_psi (k := k) (algebraMap k _ 1 * sup 0 E.choose)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · have hl : Lev S M Θ := fun y g hy => hlv y g (near_mono hy (Set.subset_univ _) fun u => le_rfl)
    exact ⟨o_lev K.cmp hon hc hM hM' hlv (hΛ Θ hl).1,
      z00 K hC hL hc hi hl fun Λ h g x hg hq hx => ((hΛ Λ h).2 g x hg hq hx).1,
      fun h y hh hy => whittaker_coefficient_act_eq_mul K hC hL hc hi hl hU (fun Λ h g x hg hq hx => ((hΛ Λ h).2 g x hg hq hx).2) h y hh hy⟩

end GeneralLinearForms.Proofs₂.LevelCutOnPlaces
