import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.GenericCuspidalSystem
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.RankTwoPatching

namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent

theorem s_two : St_two := by
  intro F R K
  obtain ⟨h, H⟩ := Two.seed F K
  refine ⟨12 * h + 2, fun w S c iw hw hc rc g => H S c hc rc (CuspidalSystemBaseChange.irreducible_res_gaussian_of_generic K.unr K.ex iw hw hc (CuspidalSystemBaseChange.gen_mono g (Nat.le_add_left _ _))) fun X i => ?_⟩
  obtain ⟨S', h1, h2⟩ := CuspidalSystemBaseChange.exists_cuspidal_res_and_generic K.unr K.ex X.E X.le hw hc i (CuspidalSystemBaseChange.gen_mono g (Nat.le_add_right _ _))
  exact ⟨S', _, h1, .rfl, h2⟩

end UnramifiedPlaces.PotentialAutomorphy
