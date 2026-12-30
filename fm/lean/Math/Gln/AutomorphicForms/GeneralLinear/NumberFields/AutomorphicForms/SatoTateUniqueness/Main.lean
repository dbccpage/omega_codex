import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.CommutingGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.SquareDividesDimension
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.FlatSubgroupOrder
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.CliffordCentre
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Sylow
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.CharacterGroupKernel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.ConjugateImages
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Main

namespace GeneralLinearForms.Unique.Image
theorem t_canon : St_canon := s_canon t_centre t_s t_cut t_abel t_flat
  (s_good t_dual t_flat (s_order t_char t_centre (s_square t_centre s_two)) s_eig (s_sylow t_real) s_mix) (s_conj t_char)

theorem joinImage : JoinImage := image_of joinUnique t_kummer t_generic t_feed t_canon

theorem lowRank_of_le {n : ℕ} (h : n ≤ 15) : LowRank n := fun l p _ => by
  have := Nat.pow_le_pow_left p.two_le 3
  omega
theorem lowRank_of_squarefree {n : ℕ} (h : Squarefree n) : LowRank n := fun l p d => (p.not_isUnit (h l (pow_two l ▸ d))).elim

end GeneralLinearForms.Unique.Image
