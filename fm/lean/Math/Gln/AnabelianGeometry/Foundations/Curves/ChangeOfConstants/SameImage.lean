import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.GenusReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem isoOfSameRange_holds : IsoOfSameRange := by
  intro K₁ K₂ F _ _ _ _ _ h
  have hr : (algebraMap K₁ F).range = (algebraMap K₂ F).range := by
    ext x; exact h x
  let e₁ : K₁ ≃+* (algebraMap K₁ F).range :=
    RingEquiv.ofBijective (algebraMap K₁ F).rangeRestrict
      ⟨fun a b hab => (algebraMap K₁ F).injective (congrArg Subtype.val hab),
        (algebraMap K₁ F).rangeRestrict_surjective⟩
  let e₂ : K₂ ≃+* (algebraMap K₂ F).range :=
    RingEquiv.ofBijective (algebraMap K₂ F).rangeRestrict
      ⟨fun a b hab => (algebraMap K₂ F).injective (congrArg Subtype.val hab),
        (algebraMap K₂ F).rangeRestrict_surjective⟩
  refine ⟨(e₁.trans (RingEquiv.subringCongr hr)).trans e₂.symm, fun x => ?_⟩
  have key : ∀ y : (algebraMap K₂ F).range, algebraMap K₂ F (e₂.symm y) = (y : F) := by
    intro y
    have := congrArg Subtype.val (e₂.apply_symm_apply y)
    exact this
  rw [RingEquiv.trans_apply, key]
  rfl

end G
end PadicSections

end
