import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.IndependenceOfNumberField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LocalFields.Completions.SolubleGlobalisation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.SolubleTowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open RamanujanSelberg

namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local

theorem finalOf [Footing] : Result ∧ EveryField ∧ Deligne.EndClass ∧ Deligne.EndConstants ∧ Correspondence ∧ Uniqueness :=
  ⟨resultOf, s_everyField, Deligne.endClassOf, Deligne.endConstantsOf, s_correspondence, s_unique⟩

theorem final : Result ∧ EveryField ∧ Deligne.EndClass ∧ Deligne.EndConstants ∧ Correspondence ∧ Uniqueness := @finalOf Footing.free

theorem over_rat (p : Nat.Primes) (t : ℚ →+* PadicAlgCl p) (v : Pl ℚ) (hv : PlaceOf t v) :
    ∃ a, ∃ (ε : Deligne.Constants) (par : Map v t), Deligne.IsArtinMap t v a ∧ Deligne.IsDeligneLanglands ε ∧ IsCorrespondence a ε par := have := Footing.free;
  have ⟨a, ha, _⟩ := ((Deligne.endClass.2 ℚ).1 p t v hv).1
  have ⟨ε, hε, _⟩ := Deligne.endConstants
  have ⟨par, h, _⟩ := s_correspondence ℚ p t v a ε Fields.final.1.2.2.1 ha hε
  ⟨a, ε, par, ha, hε, h⟩

end GeneralLinearForms.LocalBijection
