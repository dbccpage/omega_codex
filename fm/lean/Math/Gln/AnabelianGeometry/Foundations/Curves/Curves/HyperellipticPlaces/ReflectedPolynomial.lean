import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.SquarefreeNotSquare

noncomputable section

open Polynomial

namespace PadicSections
namespace K

theorem one_y_independent_of_squarefree {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] {x y : F}
    {f : K[X]} (hy : y ^ 2 = aeval x f) (htr : Transcendental K x) (hf : Squarefree f)
    (hd : f.degree ≠ 0) :
    ∀ p q : K[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0 := by
  intro p q h
  have ht := (transcendental_iff).1 htr
  by_cases hq : q = 0
  · subst hq
    exact ⟨ht p (by simpa using h), rfl⟩
  · exfalso
    have h2 : aeval x (q ^ 2 * f - p ^ 2) = 0 := by
      simp only [map_sub, map_mul, map_pow]
      linear_combination (-(aeval x q) ^ 2) * hy + (aeval x q * y - aeval x p) * h
    exact sq_mul_ne_sq_of_squarefree₂ hf hd hq (sub_eq_zero.1 (ht _ h2))

theorem aeval_inv_mul_pow_eq_aeval_reflect {K F : Type*} [Field K] [Field F] [Algebra K F] {x : F} (hx : x ≠ 0)
    {N : ℕ} {p : K[X]} (hp : p.natDegree ≤ N) :
    aeval x⁻¹ p * x ^ N = aeval x (reflect N p) := by
  let _ := invertibleOfNonzero hx
  have h1 := eval₂_reflect_mul_pow (algebraMap K F) x N (reflect N p)
    (natDegree_reflect_le.trans (max_le le_rfl hp))
  rw [reflect_reflect, invOf_eq_inv] at h1
  simpa [aeval_def] using h1

end K
end PadicSections

end
