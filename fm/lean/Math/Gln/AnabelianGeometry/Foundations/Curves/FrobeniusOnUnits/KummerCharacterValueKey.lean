import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.KummerPrimeLevelKey
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PlaceExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.LayerLemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

theorem secondnorKey_key {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (hT : twTowHyp k L A l S) (z : ℕ → k) (hz : twRoots k l z)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) l, ∀ ch : H →* Multiplicative (ZMod l),
      isKummerCharacterOf z H (f : towerLayerField H) ch →
      ∀ D : HDiv k (towerLayerField H), IsDivOf k (towerLayerField H) (f : towerLayerField H) D →
      ∀ (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S), twCan z W si →
      ∀ V : HPlace k (towerLayerField H), W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 →
        (sdEval H ch (placeElement₂ H si 1) = 0 ↔ (l : ℤ) ∣ D V) := by
  letI := layerConstantAlgebra H
  intro f hf ch hrel D hD W si hsi V hW
  have hB : twBase k L A l :=
    ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩
  obtain ⟨-, -, -, -, -, hvi⟩ := towerKummerTheory_of_layerTowerEqTower twLayer k L A l S hB z hz H hH 1
  have hf1 : f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ 1) := by rw [pow_one]; exact hf
  have hrel1 : IsLayerKummerCharacter z 1 H (f : towerLayerField H) ((KummerCharacterModPrime.up l).comp ch) := by
    intro g y hy
    rw [MonoidHom.comp_apply, KummerCharacterModPrime.up_val]
    exact hrel g y (by rw [pow_one] at hy; exact hy)
  have h6 := hvi f hf1 _ hrel1 W si hsi V hW
  haveI := hB.1
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hB.1 hB.2.1 H hH
  obtain ⟨-, hUn, -⟩ := PadicSections.V.CBaseT_base k (towerLayerField H) hFH
  rw [ordAt_eq_of_isDivOf₂ hUn hD V] at h6
  set e := ZMod.ringEquivCongr (pow_one l).symm
  have hev : sdEval H ((KummerCharacterModPrime.up l).comp ch) (placeElement₂ H si 1) =
      e (sdEval H ch (placeElement₂ H si 1)) := by
    unfold sdEval
    split_ifs with h
    · rfl
    · exact (map_zero e).symm
  rw [hev] at h6
  calc sdEval H ch (placeElement₂ H si 1) = 0 ↔ e (sdEval H ch (placeElement₂ H si 1)) = 0 :=
        (map_eq_zero_iff e e.injective).symm
    _ ↔ ((D V : ℤ) : ZMod (l ^ 1)) = 0 := by rw [h6]
    _ ↔ ((l ^ 1 : ℕ) : ℤ) ∣ D V := ZMod.intCast_zmod_eq_zero_iff_dvd _ _
    _ ↔ (l : ℤ) ∣ D V := by rw [pow_one]

end G
end PadicSections

end
