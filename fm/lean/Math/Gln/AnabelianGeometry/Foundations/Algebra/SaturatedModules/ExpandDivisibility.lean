import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ExpandPowerDivisibility

open Polynomial

variable {W : Type} [CommRing W] [IsLocalRing W]

theorem exists_isUnit_coeff_iff_map_residue_ne_zero (D : W[X]) :
    (∃ j, IsUnit (D.coeff j)) ↔ D.map (IsLocalRing.residue W) ≠ 0 := by
  constructor
  · rintro ⟨j, hj⟩ h
    have h2 := congrArg (fun f => f.coeff j) h
    simp only [coeff_map, coeff_zero] at h2
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hj h2
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, (D.map (IsLocalRing.residue W)).coeff j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (Polynomial.ext (by simpa using hc))
    exact ⟨j, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by simpa using hj)⟩

theorem exists_isUnit_coeff_mul (D E : W[X]) (hD : ∃ j, IsUnit (D.coeff j))
    (hE : ∃ j, IsUnit (E.coeff j)) : ∃ j, IsUnit ((D * E).coeff j) := by
  rw [exists_isUnit_coeff_iff_map_residue_ne_zero] at *
  rw [Polynomial.map_mul]
  exact mul_ne_zero hD hE

theorem exists_isUnit_coeff_pow (D : W[X]) (hD : ∃ j, IsUnit (D.coeff j)) (N : ℕ) :
    ∃ j, IsUnit ((D ^ N).coeff j) := by
  rw [exists_isUnit_coeff_iff_map_residue_ne_zero] at *
  rw [Polynomial.map_pow]
  exact pow_ne_zero _ hD

theorem frobenius_map_residue_pow_card_sub_expand_eq_zero [Finite (IsLocalRing.ResidueField W)] (q : ℕ)
    (hq : Nat.card (IsLocalRing.ResidueField W) = q) (n : ℕ) (D : W[X]) :
    (D ^ (q ^ n) - expand W (q ^ n) D).map (IsLocalRing.residue W) = 0 := by
  have := Fintype.ofFinite (IsLocalRing.ResidueField W)
  have hq' : Fintype.card (IsLocalRing.ResidueField W) = q := by
    rw [← Nat.card_eq_fintype_card, hq]
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_expand, sub_eq_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Polynomial.expand_mul, ← ih, ← hq', FiniteField.expand_card, ← pow_mul,
      mul_comm]

theorem exists_eq_C_mul_of_map_residue_eq_zero (π : W) (hmax : IsLocalRing.maximalIdeal W = Ideal.span {π})
    (f : W[X]) (hf : f.map (IsLocalRing.residue W) = 0) : ∃ e, f = C π * e := by
  have hmem : f ∈ Ideal.map (C : W →+* W[X]) (Ideal.span {π}) := by
    rw [Ideal.mem_map_C_iff]
    intro n
    rw [← hmax, ← IsLocalRing.residue_eq_zero_iff]
    have := congrArg (fun g => g.coeff n) hf
    simpa using this
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem
  obtain ⟨e, he⟩ := hmem
  exact ⟨e, he⟩

theorem exists_add_pow_eq_first_order_add_mul_sq {S : Type} [CommRing S] (R : ℕ) (x z : S) :
    ∃ w, (x + z) ^ R = x ^ R + (R : S) * x ^ (R - 1) * z + w * z ^ 2 := by
  obtain ⟨w, hw⟩ := Polynomial.binomExpansion ((X : S[X]) ^ R) x z
  refine ⟨w, ?_⟩
  simp only [eval_pow, eval_X, derivative_X_pow, eval_mul, eval_C] at hw
  rw [hw]

theorem exists_add_pow_mul_pow_eq_add_pow_succ_mul {S : Type} [CommRing S] (R : ℕ) (t r : S) (hR : (R : S) = t * r)
    (k : ℕ) (b e : S) : ∃ e', (b + t ^ (k + 1) * e) ^ R = b ^ R + t ^ (k + 2) * e' := by
  obtain ⟨w, hw⟩ := exists_add_pow_eq_first_order_add_mul_sq R b (t ^ (k + 1) * e)
  refine ⟨r * b ^ (R - 1) * e + t ^ k * w * e ^ 2, ?_⟩
  rw [hw, hR]
  ring

end ExpandPowerDivisibility
end Hzk
end G
end PadicSections

namespace PadicSections
namespace G
namespace Hzk
namespace ExpandPowerDivisibility

open Polynomial

variable {W : Type} [CommRing W] [IsLocalRing W]

theorem dvd_pow_of_sub_eq_nilpotent_mul {S : Type} [CommRing S] (a b t e : S) (κ : ℕ) (ht : t ^ κ = 0)
    (h : a - b = t * e) : a ∣ b ^ κ := by
  have h1 := sub_dvd_pow_sub_pow b (b - a) κ
  have h2 : b - (b - a) = a := by ring
  have h3 : b - a = -1 * (t * e) := by rw [← h]; ring
  rw [h2, h3, mul_pow, mul_pow, ht, zero_mul, mul_zero, sub_zero] at h1
  exact h1

theorem exists_mul_eq_expand_pow_of_isUnit_coeff [Finite (IsLocalRing.ResidueField W)] (π : W) (κ q n : ℕ)
    (hq : Nat.card (IsLocalRing.ResidueField W) = q)
    (hmax : IsLocalRing.maximalIdeal W = Ideal.span {π}) (hκ : π ^ κ = 0)
    (D : W[X]) (hD : ∃ j, IsUnit (D.coeff j)) :
    ∃ D' : W[X], D * D' = expand W (q ^ n) (D ^ κ) ∧ ∃ j, IsUnit ((D ^ κ).coeff j) := by
  obtain ⟨e, he⟩ := exists_eq_C_mul_of_map_residue_eq_zero π hmax _ (frobenius_map_residue_pow_card_sub_expand_eq_zero q hq n D)
  have hdv := dvd_pow_of_sub_eq_nilpotent_mul (D ^ (q ^ n)) (expand W (q ^ n) D) (C π) e κ
    (by rw [← C_pow, hκ, C_0]) he
  obtain ⟨D', hD'⟩ := hdv
  refine ⟨D ^ (q ^ n - 1) * D', ?_, exists_isUnit_coeff_pow D hD κ⟩
  have hpos : 0 < q ^ n := by
    rcases Nat.eq_zero_or_pos (q ^ n) with h | h
    · exfalso
      have : q = 0 := by
        by_contra hq0
        exact absurd h (pow_ne_zero _ hq0)
      rw [this] at hq
      exact absurd hq (Nat.card_pos.ne')
    · exact h
  rw [map_pow, hD', ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]

end ExpandPowerDivisibility
end Hzk
end G
end PadicSections
