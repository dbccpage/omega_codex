import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.CoverInvariantsReduction
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.InvariantsReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def PlaceDegreeConstantsChange : Prop :=
  ∀ (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F]
    (h : SameAlgebraMapRange K₁ K₂ F) (V : HPlace K₁ F), (placeEquivOfSameRange h V).deg = V.deg

def PicZeroEquivOfPlaceDegree : Prop :=
  ∀ (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F]
    (h : SameAlgebraMapRange K₁ K₂ F), (∀ V : HPlace K₁ F, (placeEquivOfSameRange h V).deg = V.deg) →
    Nonempty (PicardZero K₁ F ≃+ PicardZero K₂ F)

section
variable {K₁ K₂ F : Type} [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F]

def picZeroTorsionEquiv (E : PicardZero K₁ F ≃+ PicardZero K₂ F) (n : ℕ) :
    Pic0Tors K₁ F n ≃ Pic0Tors K₂ F n :=
  E.toEquiv.subtypeEquiv fun x => by
    change n • x = 0 ↔ n • E x = 0
    rw [← map_nsmul, AddEquivClass.map_eq_zero_iff]

theorem picHyp_of_pic0_addEquiv (E : PicardZero K₁ F ≃+ PicardZero K₂ F) (hP : PicHyp K₁ F) : PicHyp K₂ F := by
  refine ⟨fun N hN x => ?_, fun N hN => ?_⟩
  · obtain ⟨y, hy⟩ := hP.1 N hN (E.symm x)
    exact ⟨E y, by rw [← map_nsmul, hy, AddEquiv.apply_symm_apply]⟩
  · haveI := hP.2 N hN
    exact Finite.of_equiv _ (picZeroTorsionEquiv E N)

theorem sameAlgebraMapRange_of_ringEquiv (e : K₁ ≃+* K₂) (he : ∀ x, algebraMap K₂ F (e x) = algebraMap K₁ F x) :
    SameAlgebraMapRange K₁ K₂ F := by
  intro x
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨e c, he c⟩
  · rintro ⟨c, rfl⟩; exact ⟨e.symm c, by rw [← he, RingEquiv.apply_symm_apply]⟩

end

theorem nonempty_pic0_addEquiv_of_sameAlgebraMapRange (hD : PlaceDegreeConstantsChange) (hE : PicZeroEquivOfPlaceDegree) (K₁ K₂ F : Type) [Field K₁] [Field K₂]
    [Field F] [Algebra K₁ F] [Algebra K₂ F] (h : SameAlgebraMapRange K₁ K₂ F) :
    Nonempty (PicardZero K₁ F ≃+ PicardZero K₂ F) :=
  hE K₁ K₂ F h (hD K₁ K₂ F h)

theorem picHypConstantsChange_of (hD : PlaceDegreeConstantsChange) (hE : PicZeroEquivOfPlaceDegree) : PicHypConstantsChange := by
  intro K₁ K₂ F _ _ _ _ _ h hP
  obtain ⟨E⟩ := nonempty_pic0_addEquiv_of_sameAlgebraMapRange hD hE K₁ K₂ F h
  exact picHyp_of_pic0_addEquiv E hP

theorem card_pic0Tors_constantsChange (hD : PlaceDegreeConstantsChange) (hE : PicZeroEquivOfPlaceDegree) (K₁ K₂ F : Type) [Field K₁] [Field K₂]
    [Field F] [Algebra K₁ F] [Algebra K₂ F] (h : SameAlgebraMapRange K₁ K₂ F) (n : ℕ) :
    Nat.card (Pic0Tors K₁ F n) = Nat.card (Pic0Tors K₂ F n) := by
  obtain ⟨E⟩ := nonempty_pic0_addEquiv_of_sameAlgebraMapRange hD hE K₁ K₂ F h
  exact Nat.card_congr (picZeroTorsionEquiv E n)

theorem constantsEquivPicTorsion_of (hD : PlaceDegreeConstantsChange) (hE : PicZeroEquivOfPlaceDegree) : ConstantsEquivPicTorsion := by
  intro k₀ k₁ F _ _ _ _ _ e he n
  obtain ⟨E⟩ := nonempty_pic0_addEquiv_of_sameAlgebraMapRange hD hE k₀ k₁ F (sameAlgebraMapRange_of_ringEquiv e he)
  exact Nat.card_congr (picZeroTorsionEquiv E n)

end G
end PadicSections

end
