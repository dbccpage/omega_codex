import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.KummerCovers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerStep
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.KummerStep

namespace PadicSections
namespace G

theorem rootStabilizerOpen_holds : RootStabilizerOpen := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H hO h hh y hy hnp
  obtain ⟨hSo, hSe⟩ := kummerStepLayer_gen H hO y
  have hyS : y ∈ fixedLayer (stabilizerIn H y) := by
    show y ∈ fixedLayer (stabilizerIn₂ H y)
    rw [hSe]
    exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hnp' : ¬ ∃ c : fixedLayer H, c ^ l = ⟨h, hh⟩ := by
    rintro ⟨c, hc⟩
    exact hnp ⟨c, c.2, by rw [← SubmonoidClass.coe_pow, hc]⟩
  obtain ⟨-, hdeg⟩ := kummer_extension_of_not_pow (fixedLayer H) (fixedLayer (stabilizerIn H y)) (fixedLayer_le_of_le (stabilizerIn_le H y)) y
    hSe hl ⟨h, hh⟩ hy hnp' hyS
  exact ⟨hSo, hyS, hdeg⟩

end G
end PadicSections
