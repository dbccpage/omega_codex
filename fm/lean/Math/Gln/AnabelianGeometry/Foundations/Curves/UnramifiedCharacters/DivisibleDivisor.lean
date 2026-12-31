import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.KummerCharacter
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.InertiaMovesRoot
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PlaceExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedKummerDirect

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ} {S : Set (HPlace k L)}

theorem fwd (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {H : Subgroup (towerGaloisGroup₂ k L A l S)} (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    {f : IntermediateField.fixedField H}
    {ch : H →* Multiplicative (ZMod (l ^ 1))} (hch : IsLayerKummerCharacter z 1 H f ch)
    {y : twT k L A l S} (hy : y ^ (l ^ 1) = ((f : IntermediateField.fixedField H) : twT k L A l S))
    (hy1 : y ^ l = ((f : IntermediateField.fixedField H) : twT k L A l S)) (hy0 : y ≠ 0)
    (hLHS : ∀ (W : towerPlace k L A l S) (x : H), (x : towerGaloisGroup₂ k L A l S) ∈ twStab W → ch x = 1)
    (D : HDiv (KummerCharacterVanishing.cst (IntermediateField.fixedField H)) (IntermediateField.fixedField H))
    (hD : IsDivOf _ _ (f : IntermediateField.fixedField H) D) (V) : (l : ℤ) ∣ D V := by
  obtain ⟨hk, hL, hA, halg, hl, hl0⟩ := hb
  haveI := halg
  haveI := hk
  letI := layerConstantAlgebra H
  have hF : IsFunField k (towerLayerField H) := isFunField_openLayer hk hL H hH
  by_contra hV
  let V' : HPlace k (towerLayerField H) := ⟨V.1, fun c => V.2.1 ⟨_, c, rfl⟩, V.2.2⟩
  obtain ⟨W, hW⟩ := layerPlace_extends_to_tower H V'
  obtain ⟨t, ht⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).1 V'
  have hWV : W.1.comap ((IntermediateField.fixedField H)).val.toRingHom = V.1 := hW
  have hm : HasOrderAtValuationSubring (W.1.comap ((IntermediateField.fixedField H)).val.toRingHom) f (D V) := by
    rw [hWV]
    exact ⟨t, ht.1, ht.2, hD V t ht⟩
  obtain ⟨g, hgH, hgW, hgy⟩ := InertiaMovesRoot.mv hl hk hL halg W H hH f y (D V) hy1 hm hV
  exact hgy ((KummerCharacterVanishing.fix hl hz hch hy hy0 ⟨g, hgH⟩).1 (hLHS W ⟨g, hgH⟩ hgW))

end UnramifiedKummerDirect
end G
end PadicSections

end
