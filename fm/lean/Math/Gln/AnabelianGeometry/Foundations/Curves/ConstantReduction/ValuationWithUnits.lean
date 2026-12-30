import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReductionOfConstants

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_valuationSubring_forall_valuation_eq_one {k κ : Type} [Field k] [Field κ] [Algebra k κ] (t : κ) (ht : Transcendental k t)
    (S : Finset κ) (hS : (0 : κ) ∉ S) : ∃ w : ValuationSubring κ, w ≠ ⊤ ∧
      (∀ c : k, algebraMap k κ c ∈ w) ∧ ∀ a ∈ S, w.valuation a = 1 := by
  set X : Finset κ := insert t (S ∪ S.image (fun a => a⁻¹)) with hX
  set A : Subalgebra k κ := Algebra.adjoin k (X : Set κ) with hA
  have htA : t ∈ A := Algebra.subset_adjoin (by simp [X])
  have hSA : ∀ a ∈ S, a ∈ A ∧ a⁻¹ ∈ A := fun a ha =>
    ⟨Algebra.subset_adjoin (by simp [X, ha]), Algebra.subset_adjoin (by simp [X, ha])⟩
  obtain ⟨r, hr0, hru⟩ : ∃ r : A, r ≠ 0 ∧ ¬ IsUnit r := by
    by_contra hno
    push Not at hno
    have hfield : IsField A := by
      refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 (hno a ha)
      exact ⟨b, hb⟩
    letI : Field A := hfield.toField
    haveI : Algebra.FiniteType k A := by
      rw [hA]
      exact Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet X)
    haveI : Module.Finite k A := finite_of_finite_type_of_isJacobsonRing k A
    have hint : IsIntegral k (⟨t, htA⟩ : A) := Algebra.IsIntegral.isIntegral _
    exact ht (hint.map A.val).isAlgebraic
  have hI : Ideal.span {r} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact hru
  obtain ⟨w, hAw, hnu⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring)
    (Ideal.span {r}) hI
  have hrw : w.valuation (r : κ) < 1 := by
    have := hnu ⟨r, Ideal.subset_span rfl, rfl⟩
    exact (ValuationSubring.mem_nonunits_iff w).1 this
  refine ⟨w, ?_, fun c => hAw (A.algebraMap_mem c), fun a ha => ?_⟩
  · intro htop
    have hr0' : (r : κ) ≠ 0 := fun h => hr0 (Subtype.ext h)
    have h1 : (r : κ)⁻¹ ∈ w := htop ▸ trivial
    have h2 := (w.valuation_le_one_iff _).2 h1
    rw [map_inv₀] at h2
    have h3 : w.valuation (r : κ) ≠ 0 := (Valuation.ne_zero_iff _).2 hr0'
    have h4 : 1 ≤ w.valuation (r : κ) := by
      by_contra h5
      push Not at h5
      exact absurd h2 (not_le.2 (one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h3, h5⟩))
    exact absurd hrw (not_lt.2 h4)
  · obtain ⟨h1, h2⟩ := hSA a ha
    have ha0 : a ≠ 0 := fun h => hS (h ▸ ha)
    exact valuation_eq_one_of_mem_of_inv_mem₂₀ w a ha0 (hAw h1) (hAw h2)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
