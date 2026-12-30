import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.LayerData

noncomputable section

namespace PadicSections
namespace G

open B

theorem placeBijectionKeepsPrincipal_holds : PlaceBijectionKeepsPrincipal := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al be _ hL H hO bH hW D
  refine hL H hO D (DivisorPushforward bH D) ?_
  intro W V V' h1 h2
  obtain ⟨V0, h3, h4⟩ := hW W
  have e1 : V = V0 := Subtype.ext (h1.symm.trans h3)
  have e2 : V' = bH V0 := Subtype.ext (h2.symm.trans h4)
  subst e1 e2
  simp only [DivisorPushforward, Finsupp.mapDomain.addMonoidHom_apply]
  exact (Finsupp.mapDomain_apply_of_injective bH.injective D V).symm

end G
end PadicSections

end
