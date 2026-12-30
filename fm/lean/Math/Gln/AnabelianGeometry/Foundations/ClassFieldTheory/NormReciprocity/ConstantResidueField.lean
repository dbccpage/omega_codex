import Mathlib

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem residue_comp_surjective_of_valuation_sub_lt_one {ka F : Type} [Field ka] [Field F] (A : ValuationSubring F) (j : ka →+* A)
    (h : ∀ y ∈ A, ∃ c : ka, A.valuation (y - (j c : F)) < 1) :
    Function.Surjective ((IsLocalRing.residue A).comp j) := by
  intro r
  obtain ⟨⟨y, hy⟩, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨c, hc⟩ := h y hy
  refine ⟨c, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have : ((j c - ⟨y, hy⟩ : A) : F) = -(y - (j c : F)) := by push_cast; ring
  have h2 : A.valuation ((j c - ⟨y, hy⟩ : A) : F) < 1 := by rw [this, Valuation.map_neg]; exact hc
  first
    | exact (ValuationSubring.valuation_lt_one_iff A _).1 h2
    | exact (ValuationSubring.valuation_lt_one_iff A _).2 h2

theorem residue_comp_bijective_of_valuation_sub_lt_one {ka F : Type} [Field ka] [Field F] (A : ValuationSubring F) (j : ka →+* A)
    (h : ∀ y ∈ A, ∃ c : ka, A.valuation (y - (j c : F)) < 1) :
    Function.Bijective ((IsLocalRing.residue A).comp j) :=
  ⟨RingHom.injective _, residue_comp_surjective_of_valuation_sub_lt_one A j h⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
