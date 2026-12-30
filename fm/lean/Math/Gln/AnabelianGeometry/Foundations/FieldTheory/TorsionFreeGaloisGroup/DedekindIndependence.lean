import Gln.AnabelianGeometry.Foundations.FieldTheory.TorsionFreeGaloisGroup.CyclicTraceNorm

namespace PadicSections
namespace G

open Finset

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem dedekind_independence_pow_algEquiv {σ : A ≃ₐ[E] A} {q : ℕ} (hσ : orderOf σ = q) (c : ℕ → A)
    (h : ∀ x : A, ∑ j ∈ range q, c j * (σ ^ j) x = 0) : ∀ j < q, c j = 0 := by
  let φ : Fin q → (A →* A) := fun j => ((σ ^ (j : ℕ) : A ≃ₐ[E] A) : A →* A)
  have hφ : Function.Injective φ := by
    intro i j hij
    have h1 : σ ^ (i : ℕ) = σ ^ (j : ℕ) := by
      ext x
      exact DFunLike.congr_fun hij x
    have hi : (i : ℕ) ∈ Set.Iio (orderOf σ) := by rw [Set.mem_Iio, hσ]; exact i.isLt
    have hj : (j : ℕ) ∈ Set.Iio (orderOf σ) := by rw [Set.mem_Iio, hσ]; exact j.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj h1)
  have hli := (linearIndependent_monoidHom A A).comp φ hφ
  rw [Fintype.linearIndependent_iff] at hli
  intro j hj
  have key := hli (fun i => c i) ?_ ⟨j, hj⟩
  · simpa using key
  · funext x
    rw [Finset.sum_apply, Pi.zero_apply]
    have e : ∀ i : Fin q, ((fun i => c (i : ℕ)) i • ((fun f : A →* A => (f : A → A)) ∘ φ) i) x
        = c (i : ℕ) * (σ ^ (i : ℕ)) x := fun i => rfl
    simp_rw [e]
    rw [Fin.sum_univ_eq_sum_range (fun j => c j * (σ ^ j) x) q]
    exact h x

end G
end PadicSections
