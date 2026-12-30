import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.AbstractData
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.SpaceIntersection
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.Finite

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PadicSections.B

variable {k N : Type} [Field k] [Field N] [Algebra k N]

theorem grdInOff_neg_place_iff_mem_regularOffPlace (hu : ∀ V : HPlace k N, ∃ t : N, IsUnif V t) (x0 : HPlace k N) (f : N) :
    GrdInOff ({x0} : Set (HPlace k N)) (-(placeMultipleDivisor x0 1)) f ↔ f ∈ regularOffPlace x0 := by
  constructor
  · intro h P hP
    obtain ⟨t, ht⟩ := hu P
    have h1 := h P t (by simpa using hP) ht
    simp [placeMultipleDivisor, Ne.symm hP] at h1
    exact h1
  · intro h P t hP ht
    have hP' : P ≠ x0 := by simpa using hP
    simp [placeMultipleDivisor, Ne.symm hP']
    exact h P hP'

theorem grdInOn_neg_place_iff_valuation_lt_one (hu : ∀ V : HPlace k N, ∃ t : N, IsUnif V t) (x0 : HPlace k N) (f : N) :
    GrdInOn ({x0} : Set (HPlace k N)) (-(placeMultipleDivisor x0 1)) f ↔ x0.1.valuation f < 1 := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := hu x0
    have h1 := h x0 t rfl ht
    simp [placeMultipleDivisor] at h1
    exact lt_of_le_of_lt h1 ht.1
  · intro h P t hP ht
    rw [Set.mem_singleton_iff] at hP
    subst hP
    simp [placeMultipleDivisor]
    exact ht.2 f h

theorem cohomologyClassZeroIff_holds : CohomologyClassZeroIff := by
  intro k N _ _ _ hF x0 z
  have hu := exists_isUnif_of_isFunField₃ hF
  rw [Submodule.Quotient.mk_eq_zero]
  unfold riemannRochAddLocalSubmodule
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, (grdInOff_neg_place_iff_mem_regularOffPlace hu x0 a).mp (mem_span_boundedOff_iff.mp ha), (grdInOn_neg_place_iff_valuation_lt_one hu x0 b).mp (mem_span_boundedOn_iff.mp hb), rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, mem_span_boundedOff_iff.mpr ((grdInOff_neg_place_iff_mem_regularOffPlace hu x0 a).mpr ha), b, mem_span_boundedOn_iff.mpr ((grdInOn_neg_place_iff_valuation_lt_one hu x0 b).mpr hb), rfl⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
