import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.DerivationExtensionMinpoly

variable {M E : Type} [Field M] [Field E] [Algebra M E]

theorem minpoly_eq (p : ℕ) (hp : p.Prime) [CharP E p] (x : E) (a : M) (ha : algebraMap M E a = x ^ p)
    (hx : ∀ b : M, algebraMap M E b ≠ x) : minpoly M x = X ^ p - C a := by
  have hirr : Irreducible (X ^ p - C a : M[X]) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun b hb => hx b ?_
    have h1 : (algebraMap M E b) ^ p = x ^ p := by rw [← map_pow, hb, ha]
    have : Fact p.Prime := ⟨hp⟩
    exact (frobenius_inj E p) h1
  have hmon : (X ^ p - C a : M[X]).Monic := monic_X_pow_sub_C a hp.ne_zero
  have hroot : aeval x (X ^ p - C a : M[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, ha, sub_self]
  exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm

theorem deriv_exists (p : ℕ) (hp : p.Prime) [CharP M p] [CharP E p] (x : E) (a : M)
    (ha : algebraMap M E a = x ^ p) (hx : ∀ b : M, algebraMap M E b ≠ x)
    (hgen : ∀ y : E, ∃ f : M[X], aeval x f = y) :
    ∃ D : E → E, ∀ f : M[X], D (aeval x f) = aeval x (derivative f) := by
  refine ⟨fun y => aeval x (derivative (Classical.choose (hgen y))), fun f => ?_⟩
  set g := Classical.choose (hgen (aeval x f)) with hg
  have hgf : aeval x g = aeval x f := Classical.choose_spec (hgen (aeval x f))
  have hm := minpoly_eq p hp x a ha hx
  have hdvd : minpoly M x ∣ g - f := minpoly.dvd M x (by rw [map_sub, hgf, sub_self])
  obtain ⟨h, hh⟩ := hdvd
  have hd0 : derivative (minpoly M x) = 0 := by
    rw [hm, derivative_sub, derivative_X_pow, derivative_C, sub_zero, CharP.cast_eq_zero, map_zero,
      zero_mul]
  have : aeval x (derivative (g - f)) = 0 := by
    rw [hh, derivative_mul, hd0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  show aeval x (derivative g) = aeval x (derivative f)
  rw [derivative_sub, map_sub, sub_eq_zero] at this
  exact this

end PadicSections.G.DerivationExtensionMinpoly
