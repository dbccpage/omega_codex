import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statement

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k k' L : Type} [Field k] [Field k'] [Field L] [Algebra k L] [Algebra k' L]

def PlaceOfConstantFieldEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (V : HPlace k' L) : HPlace k L :=
  ⟨V.1, fun c => by rw [← he]; exact V.2.1 _, V.2.2⟩

theorem placeOfConstantFieldEquiv_val (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (V : HPlace k' L) : (PlaceOfConstantFieldEquiv e he V).1 = V.1 := rfl

theorem placeOfConstantFieldEquiv_inj (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c) :
    Function.Injective (PlaceOfConstantFieldEquiv e he) :=
  fun V V' h => Subtype.ext (congrArg (fun x : HPlace k L => x.1) h)

theorem forall_algebraMap_iff_of_constantEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (P : L → Prop) : (∀ c : k, P (algebraMap k L c)) ↔ ∀ c : k', P (algebraMap k' L c) := by
  constructor
  · intro h c
    have := h (e.symm c)
    rwa [← he, e.apply_symm_apply] at this
  · intro h c
    rw [← he]; exact h _

theorem placeOfConstantFieldEquiv_surj (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c) :
    Function.Surjective (PlaceOfConstantFieldEquiv e he) := by
  intro V
  refine ⟨⟨V.1, (forall_algebraMap_iff_of_constantEquiv e he (· ∈ V.1)).1 V.2.1, V.2.2⟩, rfl⟩

variable (A : Type) [Field A] [Algebra L A]

theorem twOverSet_image_placeOfConstantFieldEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (S : Set (HPlace k' L)) (E : Type) [Field E] [Algebra L E] (W : ValuationSubring E) :
    twOverSet k L (PlaceOfConstantFieldEquiv e he '' S) E W ↔ twOverSet k' L S E W := by
  constructor
  · rintro ⟨_, ⟨V, hV, rfl⟩, h⟩; exact ⟨V, hV, h⟩
  · rintro ⟨V, hV, h⟩; exact ⟨_, ⟨V, hV, rfl⟩, h⟩

theorem twUnramOff_image_placeOfConstantFieldEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (S : Set (HPlace k' L)) (E : IntermediateField L A) :
    twUnramOff k L A (PlaceOfConstantFieldEquiv e he '' S) E ↔ twUnramOff k' L A S E := by
  unfold twUnramOff
  constructor
  · intro h W hW hc hov
    exact h W hW ((forall_algebraMap_iff_of_constantEquiv e he (fun x => algebraMap L E x ∈ W)).2 hc)
      ((twOverSet_image_placeOfConstantFieldEquiv e he S E W).not.2 hov)
  · intro h W hW hc hov
    exact h W hW ((forall_algebraMap_iff_of_constantEquiv e he (fun x => algebraMap L E x ∈ W)).1 hc)
      ((twOverSet_image_placeOfConstantFieldEquiv e he S E W).not.1 hov)

theorem twT_image_placeOfConstantFieldEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (l : ℕ) (S : Set (HPlace k' L)) :
    twT k L A l (PlaceOfConstantFieldEquiv e he '' S) = twT k' L A l S := by
  unfold twT
  apply le_antisymm
  · refine iSup_le fun E => ?_
    exact le_iSup_of_le ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1,
      (twUnramOff_image_placeOfConstantFieldEquiv A e he S E.1).1 E.2.2.2.2⟩ le_rfl
  · refine iSup_le fun E => ?_
    exact le_iSup_of_le (ι := {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A (PlaceOfConstantFieldEquiv e he '' S) E})
      ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, (twUnramOff_image_placeOfConstantFieldEquiv A e he S E.1).2 E.2.2.2.2⟩ le_rfl

end

end G
end PadicSections
