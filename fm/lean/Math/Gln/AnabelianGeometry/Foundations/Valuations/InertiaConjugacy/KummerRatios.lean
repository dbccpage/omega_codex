import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.Statements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.MatrixLogarithm

namespace PadicSections
namespace G

section
variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem exists_apply_root_eq_primitiveRoot_pow_mul {n : ℕ} [NeZero n] (g : GaloisClosureAutGroup E A) {t : E} {x z : A}
    (hx : x ^ n = algebraMap E A t) (hx0 : x ≠ 0) (hz : IsPrimitiveRoot z n) :
    ∃ k < n, g x = z ^ k * x := by
  set ξ := g x * x⁻¹ with hξd
  have hξ : ξ ^ n = 1 := by
    rw [hξd, mul_pow, ← map_pow, hx, AlgEquiv.commutes, inv_pow, hx,
      mul_inv_cancel₀ (by rw [← hx]; exact pow_ne_zero _ hx0)]
  obtain ⟨k, hk, hk'⟩ := hz.eq_pow_of_pow_eq_one hξ
  refine ⟨k, hk, ?_⟩
  rw [hk', hξd, mul_assoc, inv_mul_cancel₀ hx0, mul_one]

theorem kummer_ratio_pow_eq {n r : ℕ} (g : GaloisClosureAutGroup E A) {t : E} {x y α β : A}
    (hx : x ^ n = algebraMap E A t) (hy : y ^ (n * r) = algebraMap E A t) (hx0 : x ≠ 0) (hnr : n * r ≠ 0)
    (hfix : ∀ z : A, z ^ n = 1 → g z = z) (hgx : g x = α * x) (hgy : g y = β * y) :
    β ^ r = α := by
  have ht0 : algebraMap E A t ≠ 0 := by rw [← hx]; exact pow_ne_zero _ hx0
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hnr] at hy; exact ht0 hy.symm
  set μ := y ^ r * x⁻¹ with hμd
  have hμ : μ ^ n = 1 := by
    rw [hμd, mul_pow, ← pow_mul, mul_comm r n, hy, inv_pow, hx, mul_inv_cancel₀ ht0]
  have hyr : y ^ r = μ * x := by rw [hμd, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  have e1 : g (y ^ r) = β ^ r * y ^ r := by rw [map_pow, hgy, mul_pow]
  have e2 : g (y ^ r) = α * y ^ r := by
    rw [hyr, map_mul, hfix μ hμ, hgx]; ring
  exact mul_right_cancel₀ (pow_ne_zero _ hy0) (e1.symm.trans e2)

end

end G
end PadicSections
