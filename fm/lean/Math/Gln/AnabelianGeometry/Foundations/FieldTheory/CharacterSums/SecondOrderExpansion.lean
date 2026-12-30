import Mathlib

namespace PadicSections
namespace G

theorem exists_one_add_pow_eq_add_sq_mul₄ {R : Type*} [CommRing R] (π : R) (k : ℕ) :
    ∃ c : R, (1 + π) ^ k = 1 + k * π + π ^ 2 * c := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨k + c + c * π, by rw [pow_succ, hc]; push_cast; ring⟩

theorem exists_sum_one_add_pow_mul_eq_add_sq_mul {R ι : Type*} [CommRing R] [Fintype ι] (π : R) (f : ι → ℕ) (w : ι → R) :
    ∃ C : R, ∑ i, (1 + π) ^ f i * w i = ∑ i, w i + π * ∑ i, (f i : R) * w i + π ^ 2 * C := by
  choose c hc using fun i => exists_one_add_pow_eq_add_sq_mul₄ π (f i)
  refine ⟨∑ i, c i * w i, ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by rw [hc]; ring)

end G
end PadicSections
