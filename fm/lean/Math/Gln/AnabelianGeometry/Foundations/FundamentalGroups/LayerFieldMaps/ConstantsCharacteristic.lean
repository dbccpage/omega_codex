import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.LayerConstants

noncomputable section

namespace PadicSections
namespace G

open B

theorem rangeRestrictField_constants_injective (k L E : Type) [Field k] [Field L] [Algebra k L] [Field E] [Algebra L E] :
    Function.Injective (((algebraMap L E).comp (algebraMap k L)).rangeRestrictField) :=
  fun a b h => ((algebraMap L E).comp (algebraMap k L)).injective (congrArg Subtype.val h)

theorem constantsImageCharP_holds : ConstantsImageCharP := by
  intro p l k L E _ _ _ _ _ hp hl hlp hck
  have : CharP (constantsImageSubfield k L E) p := charP_of_injective_ringHom (rangeRestrictField_constants_injective k L E) p
  refine ⟨ringChar.eq (constantsImageSubfield k L E) p, ?_⟩
  intro h0
  rw [CharP.cast_eq_zero_iff (constantsImageSubfield k L E) p] at h0
  exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h0).symm

end G
end PadicSections

end
