import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.ReciprocityMap

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem cFRecL0_of (hId : BId) (hRD : GaloisCharacterReciprocity) (hF : FrobeniusValueUnique) : ArtinReciprocityCharacters := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi M n hn hnp et het
  obtain ⟨hop, hin, hpow⟩ := het
  have hdiv : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) → frobeniusDivisorProd M et D = 1 := by
    intro a D ha hD hM
    have hR := hRD l p hp hlp ka K hK M et hop hin ⟨n, hn, hnp, hpow⟩ a D ha hD hM
    unfold frobeniusDivisorProd Finsupp.prod
    rw [← hR]
    refine Finset.prod_congr rfl fun x hx => ?_
    dsimp only
    split_ifs with hxM
    · exact absurd (divisor_apply_eq_zero_of_sub_one_lt_one pi hpi hD (hM x hxM)) (Finsupp.mem_support_iff.1 hx)
    · rfl
  obtain ⟨ch, hH, hval, -⟩ := hId ka K hK l pi hpi M (frobeniusDivisorProd M et)
    (frobeniusDivisorProd_add M et) ⟨n, hn, frobeniusDivisorProd_pow M et n hpow⟩ hdiv
  obtain ⟨c1, -, -, hu⟩ := hId ka K hK l pi hpi M (fun _ => 1) (fun _ _ => by simp)
    ⟨1, one_pos, fun _ => by simp⟩ (fun _ _ _ _ _ => rfl)
  have h1 : IsHecke M (1 : Ide ka K →* (PadicAlgCl l)ˣ) :=
    ⟨⟨1, one_pos, fun _ => by simp⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have e1 := hu 1 h1 (fun _ _ => rfl)
  have e2 := hu ((powMonoidHom n).comp ch) (isHecke_powMonoidHom_comp hH n) (fun D hD => by
    simp only [MonoidHom.comp_apply, powMonoidHom_apply]
    rw [hval D hD, frobeniusDivisorProd_pow M et n hpow])
  refine ⟨ch, ⟨hH, fun x => ?_⟩, hop, hin, fun x hx g hg => ?_⟩
  · have := congrArg (fun f : Ide ka K →* (PadicAlgCl l)ˣ => f x) (e2.trans e1.symm)
    simpa using this
  · have hxD : ∀ v ∈ M, (Finsupp.single x (1 : ℤ)) v = 0 := fun v hv => by
      rw [Finsupp.single_apply, if_neg]
      rintro rfl
      exact hx hv
    rw [hval _ hxD, frobeniusDivisorProd_single M et x hx]
    refine hF p hp ka K hK _ et x (fun w hw hb i hi => hin w hw (fun y hy hby => ?_) i hi) g
      (frX x) hg (isFrobeniusOverPlace_chosenFrobenius hp hK x)
    have : y = x := Subtype.ext (hby.symm.trans hb)
    exact hx (this ▸ hy)

end FunctionFieldLFunctionRoots
end G
end PadicSections
