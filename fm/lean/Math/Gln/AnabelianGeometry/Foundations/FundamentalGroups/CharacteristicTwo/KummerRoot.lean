import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Ordinarity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerRelation.TowerDivisible

noncomputable section

namespace PadicSections
namespace G

theorem layerPrimeRootExists_holds : LayerPrimeRootExists := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs f
  obtain ⟨hk, hc, -, hA, hAl, -⟩ := hs
  have := hc
  obtain ⟨y, hy⟩ := towerPrimeDivisible_holds l k L A hk hA hAl hl (natCast_prime_ne_zero_of_ne_char₂ hp hl hlp) f 1
  exact ⟨y, by simpa using hy⟩

end G
end PadicSections

end
