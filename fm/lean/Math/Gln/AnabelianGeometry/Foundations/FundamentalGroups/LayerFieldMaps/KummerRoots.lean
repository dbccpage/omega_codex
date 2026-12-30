import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.KummerCovers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerRelation.TowerDivisible

namespace PadicSections
namespace G

theorem towerHasLthRoots_holds : TowerHasLthRoots := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs h
  obtain ⟨hk, hc, -, hA, hAl, -⟩ := hs
  have hl0 : (l : k) ≠ 0 := by
    intro e
    rw [CharP.cast_eq_zero_iff k p] at e
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 e).symm
  exact exists_pow_prime_eq_tower hk hA hAl hl hl0 h

end G
end PadicSections
