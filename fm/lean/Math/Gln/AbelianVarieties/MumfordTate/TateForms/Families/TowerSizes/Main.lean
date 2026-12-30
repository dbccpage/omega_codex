import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.TowerFromFrame
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.Main

namespace MumfordTateTateForms.LG

theorem Raw.Fam.wide {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} (h : Φ.Fam l) : Φ.Fam (𝔉 := .wide) l :=
  ⟨h.toBase, fun _ a b ν => ⟨(tow_gen ⟨h, a, b⟩ ν).choose⟩, fun p K => have := Fact.mk p; torsionTower_of_generic_of_frame genericTower_holds torsionTowerFrame_holds _ _ _ l Φ K h,
    Φ.b, Φ.d, h, fun _ _ _ f m => ⟨1, one_ne_zero, by rwa [Nat.cast_one, one_mul]⟩⟩
theorem torsionTower_holds : @TowerBasePointsProperty .wide := fun _ _ _ _ p _ K h => h.frames p.out K

end MumfordTateTateForms.LG
