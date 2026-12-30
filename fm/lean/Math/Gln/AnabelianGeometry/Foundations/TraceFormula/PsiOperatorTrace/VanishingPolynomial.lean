import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace VanishingPolynomial

open Polynomial

theorem coeff_divX_iter {R : Type} [CommRing R] (W : R[X]) (r m : ℕ) :
    (divX^[r] W).coeff m = W.coeff (m + r) := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1
    omega

theorem decomp {R : Type} [CommRing R] (q : ℕ) (hq : 0 < q) (W : R[X]) :
    W = ∑ r ∈ Finset.range q, expand R q (contract q (divX^[r] W)) * X ^ r := by
  ext n
  rw [finsetSum_coeff, Finset.sum_eq_single (n % q)]
  · rw [coeff_mul_X_pow', if_pos (Nat.mod_le n q), coeff_expand hq,
      if_pos (Nat.dvd_sub_mod n), coeff_contract (Nat.pos_iff_ne_zero.mp hq), coeff_divX_iter]
    congr 1
    have h1 := Nat.mod_add_div n q
    have h2 : n - n % q = q * (n / q) := by omega
    rw [h2, Nat.mul_div_cancel_left _ hq]
    rw [Nat.mul_comm]
    omega
  · intro r hr hne
    rw [coeff_mul_X_pow']
    split_ifs with hrn
    · rw [coeff_expand hq]
      split_ifs with hd
      · exfalso
        obtain ⟨c, hc⟩ := hd
        have hn : n = r + q * c := by omega
        apply hne
        rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      · rfl
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.mod_lt n hq)) h

def VanishingPolynomialWithZero (R : Type) [CommRing R] (Y : Finset R) : R[X] := X * ∏ a ∈ Y, (X - C a)

theorem vanishingPolynomial_EP_monic (R : Type) [CommRing R] (Y : Finset R) : (VanishingPolynomialWithZero R Y).Monic :=
  monic_X.mul (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a)

def G0 (R : Type) [CommRing R] (Y : Finset R) (q : ℕ) : R[X] :=
  X ^ (q - 1) * ∏ a ∈ Y, ∑ i ∈ Finset.range q, X ^ i * C a ^ (q - 1 - i)

theorem expand_vanishingPolynomialWithZero (R : Type) [CommRing R] (Y : Finset R) (q : ℕ) (hq : 1 ≤ q)
    (hY : ∀ a ∈ Y, a ^ q = a) : expand R q (VanishingPolynomialWithZero R Y) = VanishingPolynomialWithZero R Y * G0 R Y q := by
  unfold VanishingPolynomialWithZero G0
  rw [map_mul, expand_X, map_prod]
  have hX : (X : R[X]) ^ q = X * X ^ (q - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hp : ∏ a ∈ Y, expand R q (X - C a) =
      (∏ a ∈ Y, (X - C a)) * ∏ a ∈ Y, ∑ i ∈ Finset.range q, X ^ i * C a ^ (q - 1 - i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [map_sub, expand_X, expand_C, mul_comm, geom_sum₂_mul, ← C_pow, hY a ha]
  rw [hp, hX]
  ring

theorem frob (R : Type) [CommRing R] (p f κ : ℕ) (hp : p.Prime) (hκ : (p : R) ^ κ = 0)
    (Y : Finset R) (hY : ∀ a ∈ Y, a ^ (p ^ f) = a) :
    (expand R (p ^ f) (VanishingPolynomialWithZero R Y)) ^ (p ^ κ) = (VanishingPolynomialWithZero R Y ^ (p ^ f)) ^ (p ^ κ) := by
  let I : Ideal R[X] := Ideal.span {((p : ℕ) : R[X])}
  have hq : Ideal.Quotient.mk I (VanishingPolynomialWithZero R Y ^ (p ^ f)) = Ideal.Quotient.mk I (expand R (p ^ f) (VanishingPolynomialWithZero R Y)) := by
    rcases subsingleton_or_nontrivial (R[X] ⧸ I) with hs | hs
    · exact Subsingleton.elim _ _
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (R[X] ⧸ I) p := by
      rw [CharP.charP_iff_prime_eq_zero hp]
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    unfold VanishingPolynomialWithZero
    simp only [map_pow, map_mul, map_prod, map_sub, expand_X, expand_C, mul_pow,
      ← Finset.prod_pow, sub_pow_char_pow]
    congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [← map_pow (Ideal.Quotient.mk I) (C a), ← C_pow, hY a ha]
  have hd : ((p : ℕ) : R[X]) ∣ VanishingPolynomialWithZero R Y ^ (p ^ f) - expand R (p ^ f) (VanishingPolynomialWithZero R Y) := by
    rw [← Ideal.mem_span_singleton]
    exact Ideal.Quotient.eq.mp hq
  have h2 := dvd_sub_pow_of_dvd_sub hd κ
  have h0 : ((p : R[X])) ^ (κ + 1) = 0 := by
    rw [pow_succ, ← C_eq_natCast, ← C_pow, hκ, C_0, zero_mul]
  rw [h0, zero_dvd_iff, sub_eq_zero] at h2
  exact h2.symm

theorem G0_pow (R : Type) [CommRing R] (p f κ : ℕ) (hp : p.Prime)
    (hκ : (p : R) ^ κ = 0) (Y : Finset R) (hY : ∀ a ∈ Y, a ^ (p ^ f) = a) :
    G0 R Y (p ^ f) ^ (p ^ κ) = VanishingPolynomialWithZero R Y ^ ((p ^ f - 1) * p ^ κ) := by
  have h1 := frob R p f κ hp hκ Y hY
  rw [expand_vanishingPolynomialWithZero R Y (p ^ f) (Nat.one_le_pow _ _ hp.pos) hY, mul_pow, ← pow_mul] at h1
  have hQ : p ^ f * p ^ κ = p ^ κ + (p ^ f - 1) * p ^ κ := by
    have : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp.pos
    rw [Nat.sub_mul, one_mul]
    have : p ^ κ ≤ p ^ f * p ^ κ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [hQ, pow_add] at h1
  exact ((vanishingPolynomial_EP_monic R Y).pow (p ^ κ)).isRegular.left h1

theorem sum_dvd {M : Type} [AddCommMonoid M] (q n : ℕ) (hq : 0 < q) (g : ℕ → M) :
    ∑ i ∈ Finset.range (q * n), (if q ∣ i then g i else 0) = ∑ j ∈ Finset.range n, g (q * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x hx h0
      rw [if_neg]
      intro hd
      have := (Nat.dvd_add_right (dvd_mul_right q n)).1 hd
      have hx' := Finset.mem_range.mp hx
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) this) (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr hq) h

end VanishingPolynomial
end G
end PadicSections
