import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Polynomial
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.InversionSubstitution
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Irreducible
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.NoRationalRoot

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K]

theorem pow_sub_ne_of_not_dvd_intDegree (p : ℕ) (hp : 2 ≤ p) (a : RatFunc K) (ha0 : a ≠ 0) (m : ℤ) (hadeg : a.intDegree = m)
    (hm : 0 < m) (hmp : ¬ (p : ℤ) ∣ m) (c : RatFunc K) : c ^ p - c ≠ a := by
  intro h
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega), sub_zero] at h; exact ha0 h.symm
  have hcp0 : c ^ p ≠ 0 := pow_ne_zero _ hc0
  have hpow := ratFunc_intDegree_pow hc0 p
  have e1 : a + c = c ^ p := by rw [← h]; ring
  have e2 : c ^ p + -c = a := by rw [← h]; ring
  have h1 := RatFunc.intDegree_add_le hc0 (by rw [e1]; exact hcp0)
  rw [e1, hpow, hadeg] at h1
  have h2 := RatFunc.intDegree_add_le (neg_ne_zero.2 hc0) (by rw [e2]; exact ha0)
  rw [e2, hadeg, hpow, RatFunc.intDegree_neg] at h2
  set n := c.intDegree
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  rcases le_or_gt n 0 with hn | hn
  · have : (p : ℤ) * n ≤ n := by nlinarith
    rw [max_eq_right this] at h2
    omega
  · have hlt : n < (p : ℤ) * n := by nlinarith
    rw [max_eq_left hlt.le] at h2
    have h3 : (p : ℤ) * n ≤ m := by
      rcases le_max_iff.1 h1 with h | h
      · exact h
      · exact absurd h (not_le.2 hlt)
    exact hmp ⟨n, le_antisymm h2 h3⟩

theorem kloostermanRatFunc_eq_div (a : K) :
    kloostermanRatFunc a = algebraMap K[X] (RatFunc K) (X ^ 42 + C (a ^ 21)) / algebraMap K[X] (RatFunc K) (X ^ 21) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  unfold kloostermanRatFunc
  rw [artinSchreierLiftEnd_C, ← RatFunc.algebraMap_X]
  simp only [map_add, map_pow]
  rw [RatFunc.algebraMap_X]
  field_simp

theorem intDegree_kloostermanRatFunc (a : K) : (kloostermanRatFunc a).intDegree = 21 ∧ kloostermanRatFunc a ≠ 0 := by
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hn : (X ^ 42 + C (a ^ 21) : K[X]).natDegree = 42 := natDegree_X_pow_add_C
  have h1 : (X ^ 42 + C (a ^ 21) : K[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hn; omega
  have h2 : (X ^ 21 : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have h1' : algebraMap K[X] (RatFunc K) (X ^ 42 + C (a ^ 21)) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 h1
  have h2' : algebraMap K[X] (RatFunc K) (X ^ 21) ≠ 0 := (map_ne_zero_iff _ hinj).2 h2
  rw [kloostermanRatFunc_eq_div]
  refine ⟨?_, div_ne_zero h1' h2'⟩
  rw [RatFunc.intDegree_div h1' h2', RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, hn,
    natDegree_X_pow]
  norm_num

theorem irreducible_artinSchreierPoly_kloosterman [CharP K 2] (a : K) : Irreducible (artinSchreierPolyRatFunc K 2 (kloostermanRatFunc a)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP (RatFunc K) 2 := charP_of_injective_algebraMap (algebraMap K (RatFunc K)).injective 2
  obtain ⟨hd, h0⟩ := intDegree_kloostermanRatFunc a
  exact irreducible_X_pow_char_sub_X_sub_C 2 (kloostermanRatFunc a) fun c => pow_sub_ne_of_not_dvd_intDegree 2 le_rfl _ h0 21 hd (by norm_num) (by decide) c

end G
end PadicSections
