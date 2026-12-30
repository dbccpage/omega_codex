import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Statement
import Gln.AnabelianGeometry.Foundations.GroupTheory.FreeTorsionModule.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

namespace PadicSections
namespace G
namespace UnramifiedCoverNorm

open B

theorem free_holds : PicZeroTorsionFree := by
  intro k F _ _ _ _ hFb hF l c hl hc hlk
  obtain ⟨g, hg⟩ := K.exists_isGenus_of_isFunField k F hF
  have hlc : ((l ^ c : ℕ) : k) ≠ 0 := by push_cast; exact pow_ne_zero _ hlk
  obtain ⟨hfin, hcard⟩ := K.picZero_torsion_card_finiteField_closure k F hFb hF g hg (l ^ c) (Nat.one_le_pow _ _ hl.pos) hlc
  obtain ⟨-, hcard1⟩ := K.picZero_torsion_card_finiteField_closure k F hFb hF g hg l hl.one_lt.le hlk
  exact ⟨2 * g, subgroup_nonempty_addEquiv_pi_zmod (Pic0Tors k F (l ^ c)) (Pic0Tors k F l) l c (2 * g) hl hc
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) hfin hcard hcard1⟩

end UnramifiedCoverNorm
end G
end PadicSections
