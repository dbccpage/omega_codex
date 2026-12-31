import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Ordinarity

noncomputable section

namespace PadicSections
namespace G

theorem nestedLayerConstantsAgree_eqv {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ} (H : Subgroup (fullTowerGaloisGroup k L A l)) :
    ∃ e : k ≃+* fullTowerLayerConstants (fixedLayer H), ∀ c, ((e c : fixedLayer H) : maximalProLExtension k L A l) = proLTowerConstant k L A l c := by
  let φ : k →+* fixedLayer H := (algebraMap L (fixedLayer H)).comp (algebraMap k L)
  refine ⟨RingEquiv.ofBijective φ.rangeRestrictField
    ⟨fun a b hab => φ.injective (congrArg Subtype.val hab), fun x => by
      obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.1 x.2
      exact ⟨c, Subtype.ext hc⟩⟩,
    fun c => rfl⟩

theorem nestedLayerConstantsAgree_holds : NestedLayerConstantsAgree := by
  intro k L A _ _ _ _ _ l G H _
  obtain ⟨eH, hH⟩ := nestedLayerConstantsAgree_eqv (L := L) (A := A) H
  obtain ⟨eG, hG⟩ := nestedLayerConstantsAgree_eqv (L := L) (A := A) G
  refine ⟨eH.symm.trans eG, fun x => ?_⟩
  obtain ⟨c, rfl⟩ := eH.surjective x
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_apply, hG, hH]

end G
end PadicSections

end
