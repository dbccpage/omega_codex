import Mathlib

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace PlaceWithUnits

theorem exists_w {k κ : Type} [Field k] [IsAlgClosed k] [Field κ] [Algebra k κ]
    (htr : Algebra.trdeg k κ = 1) (S : Finset κ) (hS : 0 ∉ S) :
    ∃ w : ValuationSubring κ, w ≠ ⊤ ∧ (∀ a, algebraMap k κ a ∈ w) ∧ ∀ a ∈ S, w.valuation a = 1 := by
  have hT : Algebra.Transcendental k κ := by
    rw [← trdeg_ne_zero_iff, htr]; exact one_ne_zero
  obtain ⟨t, ht⟩ := Algebra.Transcendental.transcendental (R := k) (A := κ)
  let s : Finset κ := insert t (S ∪ S.image (fun a => a⁻¹))
  let A : Subalgebra k κ := Algebra.adjoin k (s : Set κ)
  have hfg : A.FG := Subalgebra.fg_adjoin_finset s
  have htA : t ∈ A := Algebra.subset_adjoin (by simp [s])
  have hnf : ¬ IsField A := by
    intro hF
    let _ : Field A := hF.toField
    have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
    have : Module.Finite k A := finite_of_finite_type_of_isJacobsonRing k A
    have hi : IsIntegral k (⟨t, htA⟩ : A) := Algebra.IsIntegral.isIntegral _
    apply ht
    have := (hi.map A.val).isAlgebraic
    simpa using this
  obtain ⟨x, hx0, hxu⟩ : ∃ x : A, x ≠ 0 ∧ ¬ IsUnit x := by
    by_contra hc
    push Not at hc
    apply hnf
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
    obtain ⟨u, hu⟩ := hc a ha
    exact ⟨(u⁻¹ : Aˣ), by rw [← hu]; simp⟩
  let I : Ideal A.toSubring := Ideal.span {x}
  have hI : I ≠ ⊤ := by
    intro h
    apply hxu
    rw [Ideal.span_singleton_eq_top] at h
    exact h
  obtain ⟨w, hAw, hIw⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hmem : ∀ y ∈ A, y ∈ w := fun y hy => hAw hy
  have hone : ∀ a : κ, a ≠ 0 → a ∈ w → a⁻¹ ∈ w → w.valuation a = 1 := fun a ha0 h1 h2 =>
    (w.valuation_eq_one_iff ⟨a, h1⟩).1 ⟨⟨⟨a, h1⟩, ⟨a⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ ha0), Subtype.ext (inv_mul_cancel₀ ha0)⟩, rfl⟩
  refine ⟨w, ?_, fun a => hmem _ (A.algebraMap_mem a), fun a ha => ?_⟩
  · intro hw
    have hxn : (x : κ) ∈ w.nonunits := hIw ⟨x, Ideal.subset_span rfl, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff] at hxn
    have : (x : κ) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have h1 : (x : κ) ∈ w := hmem _ x.2
    have h2 : (x : κ)⁻¹ ∈ w := by rw [hw]; exact ValuationSubring.mem_top _
    have := hone _ this h1 h2
    exact absurd hxn (by rw [this]; exact lt_irrefl 1)
  · have h1 : a ∈ w := hmem _ (Algebra.subset_adjoin (by simp [s, ha]))
    have h2 : a⁻¹ ∈ w := hmem _ (Algebra.subset_adjoin (by simp only [s, Finset.coe_insert, Finset.coe_union, Finset.coe_image, Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Set.mem_image]; exact Or.inr (Or.inr ⟨a, ha, rfl⟩)))
    have ha0 : a ≠ 0 := fun h => hS (h ▸ ha)
    exact hone a ha0 h1 h2

end PlaceWithUnits
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
