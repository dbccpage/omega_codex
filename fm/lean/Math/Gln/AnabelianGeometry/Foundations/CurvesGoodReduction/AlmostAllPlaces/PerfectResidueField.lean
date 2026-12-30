import Mathlib

noncomputable section

namespace PadicSections
namespace V

theorem intCast_pow_char_eq_self {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℤ) :
    (n : k) ^ p = n := by
  rw [← map_intCast (ZMod.castHom (dvd_refl p) k) n, ← map_pow, ZMod.pow_card]

theorem residue_den_ne_zero (R0 : ValuationSubring ℚ) (r : R0) :
    IsLocalRing.residue R0 (((r : ℚ).den : ℕ) : R0) ≠ 0 := by
  set q : ℚ := (r : ℚ) with hq
  intro h0
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h0
  have hd : R0.valuation (q.den : ℚ) < 1 := by simpa using h0
  have hr : R0.valuation q ≤ 1 := R0.valuation_le_one r
  have hn : R0.valuation (q.num : ℚ) < 1 := by
    rw [← Rat.mul_den_eq_num q, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr) hd
  have hint : ∀ n : ℤ, R0.valuation (n : ℚ) ≤ 1 := fun n =>
    (R0.valuation_le_one_iff _).2 (intCast_mem R0 n)
  have hg : (1 : ℚ) = (q.num : ℚ) * (Int.gcdA q.num q.den : ℚ) +
      ((q.den : ℤ) : ℚ) * (Int.gcdB q.num q.den : ℚ) := by
    have h1 : Int.gcd q.num (q.den : ℤ) = 1 := by
      simpa [Int.gcd] using q.reduced
    have h2 := Int.gcd_eq_gcd_ab q.num (q.den : ℤ)
    rw [h1] at h2
    exact_mod_cast h2
  have hlt : R0.valuation (1 : ℚ) < 1 := by
    rw [hg]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hn
    · rw [map_mul, Int.cast_natCast]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hd
  rw [map_one] at hlt
  exact lt_irrefl _ hlt

theorem residueField_rat_pow_char_eq_self (R0 : ValuationSubring ℚ) (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField R0) p] (x : IsLocalRing.ResidueField R0) : x ^ p = x := by
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  have hD := residue_den_ne_zero R0 r
  have hq : r * (((r : ℚ).den : ℕ) : R0) = (((r : ℚ).num : ℤ) : R0) :=
    Subtype.ext (by push_cast; exact Rat.mul_den_eq_num _)
  have hD' : ((((r : ℚ).den : ℕ)) : IsLocalRing.ResidueField R0) ≠ 0 := by
    rwa [map_natCast] at hD
  have hx : IsLocalRing.residue R0 r =
      (((r : ℚ).num : ℤ) : IsLocalRing.ResidueField R0) /
        ((((r : ℚ).den : ℕ) : ℤ) : IsLocalRing.ResidueField R0) := by
    rw [Int.cast_natCast, eq_div_iff hD', ← map_natCast (IsLocalRing.residue R0), ← map_mul, hq,
      map_intCast]
  rw [hx, div_pow, intCast_pow_char_eq_self, intCast_pow_char_eq_self]

theorem perfectField_residueField_rat (R0 : ValuationSubring ℚ) : PerfectField (IsLocalRing.ResidueField R0) := by
  obtain ⟨p, hp⟩ := CharP.exists (IsLocalRing.ResidueField R0)
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField R0) p with h | h
  · have := Fact.mk h
    have : ExpChar (IsLocalRing.ResidueField R0) p := ExpChar.prime h
    have : PerfectRing (IsLocalRing.ResidueField R0) p :=
      PerfectRing.ofSurjective _ p (fun x => ⟨x, by rw [frobenius_def, residueField_rat_pow_char_eq_self R0 p x]⟩)
    exact PerfectRing.toPerfectField _ p
  · subst h
    have : CharZero (IsLocalRing.ResidueField R0) := CharP.charP_to_charZero _
    infer_instance

end V
end PadicSections
