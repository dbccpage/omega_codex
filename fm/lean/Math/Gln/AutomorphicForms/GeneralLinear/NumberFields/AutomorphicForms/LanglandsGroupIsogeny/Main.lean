import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.PontryaginDuality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Centre
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CharacterStabiliser
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Pieces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Corestriction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CharacterFactorisation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.FlatSubgroup
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.LocallyTrivialCocycles
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.AbelianPart
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ActionOnSimpleRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.DynkinAutomorphisms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.OuterAutomorphisms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.CartanHighestWeightTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.StableRepresentation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.TateCharacter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.InvariantCentralCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.SimpleFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CentralCharactersOfFactor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.ProjectiveLifting
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Isogeny
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.ChevalleyUnits
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.WeilCriterion
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.WeilInfinityTypes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.HilbertNinetyIdeleClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.ArtinHeckeCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.LevelOneAction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.ModelProperties
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Composition

namespace GeneralLinearForms.Unique
theorem t_dual : St_dual := s_dual t_char
theorem t_centre : St_centre := s_centre t_char t_small
theorem t_s : St_s := s_s t_cliff
theorem t_piece : St_piece := s_piece t_s
theorem t_cor : St_cor := s_cor
theorem t_cut : St_cut := s_cut t_dual t_piece t_cor
theorem t_iso : St_iso := s_iso
theorem locallyTrivialCocycleTrivial_holds : LocallyTrivialCocycleTrivial := locallyTrivialCocycleTrivial_of_dual t_dual
theorem t_abel : St_abel := s_abel t_centre
theorem t_chamber : St_chamber := s_chamber t_indep t_roots t_ext t_inner
theorem t_tree : St_tree := s_tree
theorem t_six : St_six := s_six t_roots t_pin t_top t_inner t_chamber t_tree
theorem t_cartan : St_cartan := s_cartan t_words t_top
theorem t_stable : St_stable := s_stable t_roots t_pin t_top satoTateComponentsRichField_holds t_inner t_dual t_chamber t_cartan
theorem t_tate : St_tate := s_tate t_dual t_centre
theorem t_real : St_real := s_real t_char t_centre t_stable t_tate
theorem t_factor : St_factor := s_factor t_centre t_six
theorem t_flat : St_flat := s_flat t_centre t_real t_factor
theorem t_lifts : St_lifts := s_lifts t_char t_centre
theorem t_isog : St_isog := s_isog t_char t_rigid t_centre t_s t_cut t_iso locallyTrivialCocycleTrivial_holds t_abel t_flat
theorem chevalleySUnitCongruence_holds : ChevalleySUnitCongruence := chevalleySUnitCongruence_holds_schinzel
theorem t_crit : St_crit := s_crit chevalleySUnitCongruence_holds
theorem t_weil : St_weil := s_weil t_crit
theorem heckeCharacterHilbertNinety_holds : HeckeCharacterHilbertNinety := heckeCharacterHilbertNinety_of_duality t_char t_dual
theorem heckeCharacterArtinEquiv_holds : HeckeCharacterArtinEquiv := hecke_character_artin_equiv
theorem t_moves : St_moves := s_moves
theorem t_feed : St_feed := s_feed t_weil heckeCharacterHilbertNinety_holds heckeCharacterArtinEquiv_holds t_moves

theorem joinIsogeny : JoinIsogeny := isogeny_of joinUnique t_kummer t_generic modelComparisonOverRationals_holds t_lifts t_isog t_feed

end GeneralLinearForms.Unique
