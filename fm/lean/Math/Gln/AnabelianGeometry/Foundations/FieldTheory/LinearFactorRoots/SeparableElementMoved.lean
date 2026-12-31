import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace SeparableElementMoved

theorem move (K0 Ω : Type) [Field K0] [Field Ω] [Algebra K0 Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K0 Ω] (E : IntermediateField K0 Ω) (x : Ω)
    (hsep : (minpoly E x).Separable) (hx : x ∉ E) :
    ∃ σ : Ω ≃ₐ[K0] Ω, (∀ y ∈ E, σ y = y) ∧ σ x ≠ x := by
  letI : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.extendScalars (algebraMap K0 E).injective
  haveI : IsAlgClosure E Ω := ⟨inferInstance, inferInstance⟩
  have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  have h2 : 2 ≤ (minpoly E x).natDegree := by
    rw [minpoly.two_le_natDegree_iff hint]
    rintro ⟨y, hy⟩
    exact hx (hy ▸ y.2)
  have hcard := card_rootSet_eq_natDegree (K := Ω) hsep (IsAlgClosed.splits _)
  have hxr : x ∈ (minpoly E x).rootSet Ω :=
    (mem_rootSet.2 ⟨minpoly.ne_zero hint, minpoly.aeval E x⟩)
  have h1 : 1 < Fintype.card ((minpoly E x).rootSet Ω) := by omega
  obtain ⟨⟨x', hx'⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card (α := (minpoly E x).rootSet Ω)
    (by convert h1) ⟨x, hxr⟩
  have hne' : x' ≠ x := fun h => hne (Subtype.ext h)
  have hev : aeval x' (minpoly E x) = 0 := (mem_rootSet.1 hx').2
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := E) (L := Ω) hint.isAlgebraic hev
  refine ⟨σ.restrictScalars K0, fun y hy => ?_, ?_⟩
  · have := σ.commutes ⟨y, hy⟩
    simpa using this
  · simpa [hσ] using hne'

end SeparableElementMoved
end G
end PadicSections
