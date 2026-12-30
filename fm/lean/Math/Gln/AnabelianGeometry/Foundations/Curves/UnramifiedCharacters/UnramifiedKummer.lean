import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.TrivialOnInertia
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.DivisibleDivisor
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedKummerCharacter

open B

theorem unramified_kummer_character {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (hk : IsAlgClosed k) (hL : IsFunField k L) (hA : IsAlgClosed A)
    (halg : Algebra.IsAlgebraic L A) (hl : l.Prime) (hl0 : (l : k) ≠ 0) (z : ℕ → k) (hz : twRoots k l z)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (f : IntermediateField.fixedField H) (hf : f ≠ 0)
    (hmem : letI := layerConstantAlgebra H; Units.mk0 f hf ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ 1))
    (ch : H →* Multiplicative (ZMod (l ^ 1))) (hch : IsLayerKummerCharacter z 1 H f ch) :
    ((∀ (W : towerPlace k L A l S) (x : H), (x : towerGaloisGroup₂ k L A l S) ∈ twStab W → ch x = 1) ↔
      ∀ D : HDiv (KummerCharacterVanishing.cst (IntermediateField.fixedField H)) (IntermediateField.fixedField H),
        IsDivOf _ _ (f : IntermediateField.fixedField H) D → ∀ V, (l : ℤ) ∣ D V) := by
  haveI := halg
  haveI := hk
  letI := layerConstantAlgebra H
  have hb : twBase k L A l := ⟨hk, hL, hA, halg, hl, hl0⟩
  have hK := (towerKummerTheory_of_layerTowerEqTower twLayer k L A l S hb z hz H hH 1).1
  obtain ⟨y, hy⟩ := hK _ hmem
  have hy1 : y ^ l = ((f : towerLayerField H) : twT k L A l S) := by simpa [pow_one] using hy
  have hfM : ((f : towerLayerField H) : twT k L A l S) ≠ 0 := fun h => hf (by simpa using h)
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hfM; rw [← hy1, zero_pow hl.ne_zero]
  exact ⟨fun hLHS => UnramifiedKummerDirect.fwd hb hz hH hch hy hy1 hy0 hLHS,
    fun hR W x hx => UnramifiedKummerConverse.bwd hb hz hH hf hch hy hy1 hy0 hR W x hx⟩

end UnramifiedKummerCharacter
end G
end PadicSections

end
