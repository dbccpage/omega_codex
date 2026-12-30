import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityValuation

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def BivariateWeightedDegree {k : Type} [Field k] (p d : ℕ) (R : k[X][X]) : ℕ :=
  R.support.sup (fun j => p * (R.coeff j).natDegree + d * j)

theorem mul_add_mul_ne_of_not_dvd_of_lt_prime (p d : ℕ) (hp : p.Prime) (hpd : ¬ p ∣ d) (i j ni nj : ℕ) (hi : i < p)
    (hj : j < p) (hij : i ≠ j) : p * ni + d * i ≠ p * nj + d * j := by
  intro h
  have h1 : d * i ≡ d * j [MOD p] := by
    have : p * ni + d * i ≡ p * nj + d * j [MOD p] := by rw [h]
    have e1 : p * ni + d * i ≡ d * i [MOD p] := by
      simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right]
    have e2 : p * nj + d * j ≡ d * j [MOD p] := by
      simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right]
    exact e1.symm.trans (this.trans e2)
  have hc : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hpd
  have h2 : i ≡ j [MOD p] := Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.coprime_comm] using hc) h1
  unfold Nat.ModEq at h2
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact hij h2

theorem pow_mul_mul_pow_mul_eq_of_pow_eq_pow {M : Type} [CommMonoid M] (a b : M) (n p d j : ℕ) (h : b ^ p = a ^ d) :
    a ^ (n * p) * b ^ (j * p) = a ^ (p * n + d * j) := by
  rw [mul_comm j p, pow_mul b p j, h, ← pow_mul, ← pow_add]
  congr 1; ring

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem valuation_bivariateAeval_pow_eq_weightedDegree (p : ℕ) (hp : p.Prime) (f : k[X]) (hf : 0 < f.natDegree)
    (hpd : ¬ p ∣ f.natDegree) (z y : Y) (hrel : y ^ p - y = aeval z f) (V : B.HPlace k Y)
    (hzV : z ∉ V.1) (R : k[X][X]) (hR : R.natDegree < p) (hR0 : R ≠ 0) :
    V.1.valuation (BivariateAeval z y R) ^ p =
      V.1.valuation z ^ BivariateWeightedDegree p f.natDegree R := by
  obtain ⟨hz, hy, hyz⟩ := artinSchreier_valuation_at_infinity p hp.two_le f hf z y hrel V hzV
  set E : ℕ → ℕ := fun j => p * (R.coeff j).natDegree + f.natDegree * j with hE
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image R.support E (support_nonempty.mpr hR0)
  have hD : BivariateWeightedDegree p f.natDegree R = E j0 :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := E) hj0)
  have hlt : ∀ j ∈ R.support, j < p := fun j hj => lt_of_le_of_lt (le_natDegree_of_mem_supp j hj) hR
  set t : ℕ → _ := fun j => V.1.valuation (aeval z (R.coeff j) * y ^ j) with ht
  have htp : ∀ j ∈ R.support, t j ^ p = V.1.valuation z ^ E j := by
    intro j hj
    have hc : R.coeff j ≠ 0 := mem_support_iff.mp hj
    simp only [ht, hE, map_mul, map_pow, place_valuation_aeval_eq_pow_natDegree V z hz _ hc, mul_pow, ← pow_mul]
    exact pow_mul_mul_pow_mul_eq_of_pow_eq_pow _ _ _ _ _ _ hyz
  have hev : BivariateAeval z y R = ∑ j ∈ R.support, aeval z (R.coeff j) * y ^ j := by
    simp [BivariateAeval, eval₂_eq_sum, Polynomial.sum_def]
  rw [hev, Valuation.map_sum_eq_of_lt _ hj0, hD]
  · exact htp j0 hj0
  · intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
    have hne : E j ≠ E j0 :=
      mul_add_mul_ne_of_not_dvd_of_lt_prime p _ hp hpd j j0 _ _ (hlt j hj.1) (hlt j0 hj0) hj.2
    have hEl : E j < E j0 := lt_of_le_of_ne (hmax j hj.1) hne
    have hpow : t j ^ p < t j0 ^ p := by
      rw [htp j hj.1, htp j0 hj0]; exact pow_lt_pow_right₀ hz hEl
    exact lt_of_pow_lt_pow_left₀ p zero_le hpow

theorem eq_zero_of_bivariateAeval_eq_zero_of_natDegree_lt (p : ℕ) (hp : p.Prime) (f : k[X]) (hf : 0 < f.natDegree)
    (hpd : ¬ p ∣ f.natDegree) (z y : Y) (hz : Transcendental k z)
    (hrel : y ^ p - y = aeval z f) (V : B.HPlace k Y) (hzV : z ∉ V.1) (R : k[X][X])
    (hR : R.natDegree < p) (h0 : BivariateAeval z y R = 0) : R = 0 := by
  by_contra hR0
  have := valuation_bivariateAeval_pow_eq_weightedDegree p hp f hf hpd z y hrel V hzV R hR hR0
  rw [h0, map_zero, zero_pow hp.ne_zero] at this
  have hz0 : V.1.valuation z ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact fun h => hz (h ▸ isAlgebraic_zero)
  exact pow_ne_zero _ hz0 this.symm

end

end G
end PadicSections
