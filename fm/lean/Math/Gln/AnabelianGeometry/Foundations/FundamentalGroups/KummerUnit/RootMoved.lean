import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.LocalDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.KummerRootMoved
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.KummerRootExists

noncomputable section

namespace PadicSections
namespace G

open B

theorem stabilizerMovesRootOfOrderCoprime_holds : StabilizerMovesRootOfOrderCoprime := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H hH W V t f y m hV ht _ hy hm hnm
  refine ramifiedRootMoved_holds p l k L A hp hl hlp hs W H hH f y m hy ?_ hnm
  rw [hV]
  exact ⟨t, ht.1, ht.2, hm⟩

theorem towerClosedUnderLthRoots_holds : TowerClosedUnderLthRoots := towerPrimeRootExists_holds

end G
end PadicSections

end
