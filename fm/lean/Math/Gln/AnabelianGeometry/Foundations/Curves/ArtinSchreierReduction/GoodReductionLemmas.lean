import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.PolynomialIndependence

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem bivariateEval_C_X_pow_two_mul_add {R L : Type} [CommRing R] [CommRing L] (ι : R →+* L) (a b : L)
    (M : ℕ) (t : R) :
    BivariateEval ι a b (C (X ^ (2 * M) + C t * X ^ M)) = a ^ (2 * M) + ι t * a ^ M := by
  simp [BivariateEval, eval₂_pow]

theorem algebraMap_finiteField_mem_valuationSubring {F : Type} [Field F] [Fintype F] {K : Type} [Field K] [Algebra F K]
    (w : ValuationSubring K) (c : F) : algebraMap F K c ∈ w := by
  rw [← w.valuation_le_one_iff]
  by_contra h
  push Not at h
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h1 := lt_self_pow₀ h hq
  rw [← map_pow, ← map_pow, FiniteField.pow_card] at h1
  exact lt_irrefl _ h1

theorem prime_not_dvd_sq_sub_one {p : ℕ} (hp : p.Prime) : ¬ p ∣ p ^ 2 - 1 := by
  intro h
  have h2 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have h3 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have h4 := Nat.dvd_sub h2 h
  have : p ∣ 1 := by rwa [show p ^ 2 - (p ^ 2 - 1) = 1 by omega] at h4
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

end G
end PadicSections
