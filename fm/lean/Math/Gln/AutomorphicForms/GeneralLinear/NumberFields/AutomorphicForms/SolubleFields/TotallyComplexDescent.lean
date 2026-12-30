import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Automorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.BothDirections
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Ranks
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open Module (finrank)
open GeneralLinearForms.Descent

theorem s_complex [Footing] (Z : Scene) : St_complex := by
  intro k K _ _ _ _ _ _ p c g
  refine s_swap Z k K p g (.inl fun S n => ?_)
  have r := (Z.rules.ring k).1
  induction n generalizing S with
  | zero => exact fun a => Z.rules.low k S a 0 (by omega)
  | succ n ih =>
    intro a ha
    obtain l | l := le_or_gt (n + 1) 2
    · exact Z.rules.low k S a _ l ha
    obtain h | ⟨m, ρ, hρ, i⟩ := s_ranks Z k K p g S _ a ha
    · exact h
    obtain ⟨wa, u⟩ := (was k).cuspCondition₂ _ _ ha.cuspCondition₂
    obtain ⟨t, ht⟩ := Swap.pick ((auxiliary_assembly_step_holds k).tm _ ha.cuspCondition₂.tm) (fun t => r.tm _ (hρ t).1) .rfl fun z => one_ne_zero (Pair.unique i z)
    exact r.congr _ _ (hρ t).1 (eventuallyEq_of_weaklyAutomorphic_of_pairing_ne_zero (s_automorphic Z k c n _ ⟨by omega, ih, hρ t⟩) wa (hρ t).2.1 u ht)

end GeneralLinearForms.OneLevel
