import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.PicZeroReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

section
variable {K₁ K₂ F : Type} [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F]

def constantOfSameRange (h : SameAlgebraMapRange K₁ K₂ F) (c : K₁) : K₂ :=
  Classical.choose ((h (algebraMap K₁ F c)).1 ⟨c, rfl⟩)

theorem constantOfSameRange_spec (h : SameAlgebraMapRange K₁ K₂ F) (c : K₁) :
    algebraMap K₂ F (constantOfSameRange h c) = algebraMap K₁ F c :=
  Classical.choose_spec ((h (algebraMap K₁ F c)).1 ⟨c, rfl⟩)

theorem constantOfSameRange_bij (h : SameAlgebraMapRange K₁ K₂ F) : Function.Bijective (constantOfSameRange h) := by
  constructor
  · intro a b hab
    apply (algebraMap K₁ F).injective
    rw [← constantOfSameRange_spec h a, ← constantOfSameRange_spec h b, hab]
  · intro c
    obtain ⟨a, ha⟩ := (h (algebraMap K₂ F c)).2 ⟨c, rfl⟩
    refine ⟨a, (algebraMap K₂ F).injective ?_⟩
    rw [constantOfSameRange_spec, ha]

def constantsRingEquiv₂ (h : SameAlgebraMapRange K₁ K₂ F) : K₁ ≃+* K₂ :=
  { Equiv.ofBijective _ (constantOfSameRange_bij h) with
    map_mul' := fun a b => (algebraMap K₂ F).injective (by
      change algebraMap K₂ F (constantOfSameRange h (a * b)) = algebraMap K₂ F (constantOfSameRange h a * constantOfSameRange h b)
      rw [map_mul, constantOfSameRange_spec, constantOfSameRange_spec, constantOfSameRange_spec, map_mul])
    map_add' := fun a b => (algebraMap K₂ F).injective (by
      change algebraMap K₂ F (constantOfSameRange h (a + b)) = algebraMap K₂ F (constantOfSameRange h a + constantOfSameRange h b)
      rw [map_add, constantOfSameRange_spec, constantOfSameRange_spec, constantOfSameRange_spec, map_add]) }

theorem constantsRingEquiv₂_spec (h : SameAlgebraMapRange K₁ K₂ F) (c : K₁) :
    algebraMap K₂ F (constantsRingEquiv₂ h c) = algebraMap K₁ F c :=
  constantOfSameRange_spec h c

theorem placeDegreeConstantsChange_rank (h : SameAlgebraMapRange K₁ K₂ F) (V : HPlace K₁ F) :
    Module.rank K₁ (V.ring ⧸ (V.max).comap V.ring.subtype) =
      Module.rank K₂ ((placeEquivOfSameRange h V).ring ⧸ ((placeEquivOfSameRange h V).max).comap (placeEquivOfSameRange h V).ring.subtype) := by
  let j : (V.ring ⧸ (V.max).comap V.ring.subtype) ≃+
      ((placeEquivOfSameRange h V).ring ⧸ ((placeEquivOfSameRange h V).max).comap (placeEquivOfSameRange h V).ring.subtype) :=
    AddEquiv.refl _
  refine rank_eq_of_equiv_equiv (constantOfSameRange h) j (constantOfSameRange_bij h) ?_
  intro r m
  induction m using Submodule.Quotient.induction_on with
  | H a =>
    change Submodule.Quotient.mk (p := (V.max).comap V.ring.subtype) (r • a) = Submodule.Quotient.mk
      (p := ((placeEquivOfSameRange h V).max).comap (placeEquivOfSameRange h V).ring.subtype)
      (constantOfSameRange h r • (⟨a.1, a.2⟩ : (placeEquivOfSameRange h V).ring))
    congr 1
    apply Subtype.ext
    change r • (a : F) = constantOfSameRange h r • (a : F)
    rw [Algebra.smul_def, Algebra.smul_def, constantOfSameRange_spec]

end

theorem placeDegreeConstantsChange_holds : PlaceDegreeConstantsChange := by
  intro K₁ K₂ F _ _ _ _ _ h V
  unfold HPlace.deg Module.finrank
  rw [placeDegreeConstantsChange_rank h V]

end G
end PadicSections

end
