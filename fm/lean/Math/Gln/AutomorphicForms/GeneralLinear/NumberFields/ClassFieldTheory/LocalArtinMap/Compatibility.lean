import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.TwistsAndDuals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.GrunwaldWang
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Existence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)
open GeneralLinearForms.GodementJacquetLocalFactors ArtinMapAndLocalConstantLaws TwistAndDualComponents

theorem s_compatible [Footing] (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_compatible K := by
  intro R k hR p t v a f V _ _ π i ha c
  obtain ⟨R₀, L⟩ := s_laws
  obtain ⟨⟨a₀, g, -⟩, -⟩ := s_artin K R₀ p t v L ha.1
  obtain rfl := (s_unique K R₀ p t v L ha.1 a₀ g a).1 ha
  obtain ⟨A, H⟩ := L.2
  obtain ⟨H, -, l⟩ := H K
  replace l := l p t
  have hf := (s_model K _ _ _ _ _ c).1
  have u {f : Form K} (hf : Eigen f) : ∀ x ∈ CompletionLanglandsSubgroup t, R t (FunctorialLifts₂.sat f) x = R₀ t (FunctorialLifts₂.sat f) x := (H k).1.parameters.2.1 R₀ R (H k).1.parameters.1 hR p t _ (weaklyAutomorphic_satake_of_eigen hf)
  refine ⟨fun ρ hρ x => ?_, fun ξ => ?_, ?_⟩
  · obtain ⟨χ, h⟩ := Pairs.Twists.exists_centre f
    rw [centre c h, par_det l k (H k).1.functoriality.2.2.1 hf h ρ fun x => (hρ x).trans (u hf x x.2)]
    exact congrArg (· • 1) (g χ ⟨x.1.1, x.2⟩ x.1.2 h.1).symm
  · obtain ⟨χ, h, e⟩ := ((s_grunwald K).2 v ξ).1
    refine ⟨_, _, _, _, Pairs.Twists.component c hf h, fun y => congrArg (· • π y) (e _), fun w x => ?_⟩
    beta_reduce
    rw [u (EpsilonFactors₂.DeepTwists.eigen_twistForm h hf) (w.1, x) w.2, u hf (w.1, x) w.2, par_twist l k hf h, ← e, ← g χ w x h]; rfl
  · obtain ⟨V', π', d, e⟩ := exists_dual c
    refine ⟨_, _, V', π', d, e, fun x m => ?_⟩
    beta_reduce
    rw [u (Pairs.Locality.bar_eigen hf) x m, par_bar l k hf, Pi.star_apply, ← u hf x m]
    exact ((hR.char p t _ _ (has_sat hf)).map_inv ⟨x, m⟩).symm

end GeneralLinearForms.Deligne
