import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_linearIndependent_expansion {k A : Type} [Field k] [Field A] [Algebra k A] {n : ℕ} (b : Fin n → A) :
    ∃ (m : ℕ) (e : Fin m → A) (c : Fin n → Fin m → k), LinearIndependent k e ∧
      ∀ i, b i = ∑ j, c i j • e j := by
  set U := Submodule.span k (Set.range b)
  have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range b)
  set bU := Module.finBasis k U
  refine ⟨Module.finrank k U, fun j => (bU j : A),
    fun i j => bU.repr ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩ j,
    bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U), fun i => ?_⟩
  have := bU.sum_repr ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩
  have h2 := congrArg Subtype.val this
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  exact h2.symm

theorem sum_mul_eq_sum_of_expansion {k A T M : Type} [Field k] [Field A] [Field T] [Field M] [Algebra k A]
    (α : A →+* M) (io : T →+* M) (κ : k →+* T) (hκ : ∀ c, α (algebraMap k A c) = io (κ c))
    {n m : ℕ} (b : Fin n → A) (y : Fin n → T) (e : Fin m → A) (c : Fin n → Fin m → k)
    (hb : ∀ i, b i = ∑ j, c i j • e j) :
    ∑ i, α (b i) * io (y i) = ∑ j, α (e j) * io (∑ i, κ (c i j) * y i) := by
  calc ∑ i, α (b i) * io (y i) = ∑ i, ∑ j, α (e j) * io (κ (c i j) * y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb i, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, map_mul, hκ, map_mul]
        ring
    _ = ∑ j, α (e j) * io (∑ i, κ (c i j) * y i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, Finset.mul_sum]

end G
end PadicSections
