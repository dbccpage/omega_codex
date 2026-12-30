import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.PairingDefsKey
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem exists_root_in_tower (hT : twTowHyp k L A l S) (z : ℕ → k) (hz : twRoots k l z)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    ∀ (f0 : towerLayerField H) (D0 : HDiv k (towerLayerField H)), f0 ≠ 0 → IsDivOf k (towerLayerField H) f0 (l • D0) →
      ∃ y : twT k L A l S, y ^ l = (f0 : twT k L A l S) := by
  letI := layerConstantAlgebra H
  intro f0 D0 hf0 hfD
  have hb : twBase k L A l :=
    ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩
  have hK := (towerKummerTheory_of_layerTowerEqTower twLayer k L A l S hb z hz H hH 1).1
  have hmem : Units.mk0 f0 hf0 ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ 1) := by
    refine ⟨l • D0, hfD, fun V _ => ?_⟩
    rw [pow_one]
    exact ⟨D0 V, by simp [Finsupp.smul_apply]⟩
  obtain ⟨y, hy⟩ := hK _ hmem
  exact ⟨y, by simpa [pow_one] using hy⟩

theorem root_mem_fixedField_of_ker (z : ℕ → k) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f0 : towerLayerField H)
    (ch0 : H →* Multiplicative (ZMod l)) (hrel : isKummerCharacterOf z H f0 ch0)
    (H₁ : Subgroup (towerGaloisGroup₂ k L A l S)) (h1 : H₁ ≤ H) (hker : H₁.subgroupOf H = ch0.ker)
    (y : twT k L A l S) (hy : y ^ l = (f0 : twT k L A l S)) : y ∈ IntermediateField.fixedField H₁ := by
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  have hk : (⟨g, h1 hg⟩ : H) ∈ ch0.ker := by
    rw [← hker, Subgroup.mem_subgroupOf]; exact hg
  rw [MonoidHom.mem_ker] at hk
  have := hrel ⟨g, h1 hg⟩ y hy
  rw [hk] at this
  simpa using this

end G
end PadicSections

end
