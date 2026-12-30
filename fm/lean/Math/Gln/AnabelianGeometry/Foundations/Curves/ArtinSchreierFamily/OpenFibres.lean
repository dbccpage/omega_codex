import Mathlib

noncomputable section

open scoped Pointwise

namespace PadicSections
namespace G

theorem exists_finset_fixing_imp_apply_eq {K0 k Y : Type} [Field K0] [Field k] [Algebra K0 k] [Field Y]
    [Algebra k Y] (z y : Y) (σ : (k ≃ₐ[K0] k) →* RingAut Y)
    (hσ : ∀ g c, σ g (algebraMap k Y c) = algebraMap k Y (g c))
    (hzy : ∀ g, σ g z = z ∧ σ g y = y) (f : Y)
    (hf : f ∈ IntermediateField.adjoin k ({z, y} : Set Y)) :
    ∃ S : Finset k, ∀ g : k ≃ₐ[K0] k, (∀ s ∈ S, g s = s) → σ g f = f := by
  classical
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx =>
    refine ⟨∅, fun g _ => ?_⟩
    rcases hx with rfl | rfl
    · exact (hzy g).1
    · exact (hzy g).2
  | algebraMap c =>
    refine ⟨{c}, fun g hg => ?_⟩
    rw [hσ, hg c (Finset.mem_singleton_self c)]
  | add a b _ _ ha hb =>
    obtain ⟨S1, h1⟩ := ha
    obtain ⟨S2, h2⟩ := hb
    refine ⟨S1 ∪ S2, fun g hg => ?_⟩
    rw [map_add, h1 g fun s hs => hg s (Finset.mem_union_left _ hs),
      h2 g fun s hs => hg s (Finset.mem_union_right _ hs)]
  | inv a _ ha =>
    obtain ⟨S1, h1⟩ := ha
    exact ⟨S1, fun g hg => by rw [map_inv₀, h1 g hg]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨S1, h1⟩ := ha
    obtain ⟨S2, h2⟩ := hb
    refine ⟨S1 ∪ S2, fun g hg => ?_⟩
    rw [map_mul, h1 g fun s hs => hg s (Finset.mem_union_left _ hs),
      h2 g fun s hs => hg s (Finset.mem_union_right _ hs)]

theorem isOpen_fiber_of_mul_right_invariant {K0 L : Type} [Field K0] [Field L] [Algebra K0 L]
    [Algebra.IsAlgebraic K0 L] {β : Type*} (f : (L ≃ₐ[K0] L) → β) (S : Finset L)
    (h : ∀ g u : L ≃ₐ[K0] L, (∀ s ∈ S, u s = s) → f (g * u) = f g) (b : β) :
    IsOpen {g | f g = b} := by
  set E := IntermediateField.adjoin K0 (S : Set L)
  have : FiniteDimensional K0 E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hE := E.fixingSubgroup_isOpen
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨g • (E.fixingSubgroup : Set (L ≃ₐ[K0] L)), ?_, hE.leftCoset g, ⟨1, E.fixingSubgroup.one_mem, mul_one g⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  show f (g * u) = b
  rw [h g u fun s hs => ?_]
  · exact hg
  · exact (IntermediateField.mem_fixingSubgroup_iff E u).1 hu s (IntermediateField.subset_adjoin _ _ hs)

end G
end PadicSections
