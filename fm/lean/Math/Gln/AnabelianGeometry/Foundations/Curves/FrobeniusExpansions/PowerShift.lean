import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusExpansions.SeriesCriterion

noncomputable section

namespace PadicSections
namespace G
namespace SeriesFrobeniusShift
open PadicSections.B PadicSections.O PadicSections.G.TwistSeriesSums

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mul_add_add_mod_ne (p N n x : ℕ) (hn : n < p) (hx0 : x ≠ 0) (hxp : x < p) :
    (p * N + n + x) % p ≠ n := by
  intro h
  have h1 := Nat.div_add_mod (p * N + n + x) p
  rw [h] at h1
  set q := (p * N + n + x) / p
  rcases Nat.lt_or_ge N q with hq | hq
  · have h2 : p * (N + 1) ≤ p * q := Nat.mul_le_mul_left p hq
    rw [Nat.mul_succ] at h2
    linarith
  · have h2 : p * q ≤ p * N := Nat.mul_le_mul_left p hq
    have := Nat.pos_of_ne_zero hx0
    linarith

theorem psum (p : ℕ) [hp : Fact p.Prime] [CharP F p] (n : ℕ) (hn : n < p) (β : ℕ → k) (T : F) :
    ∀ N : ℕ, ∑ i ∈ Finset.range (p * N + n),
      algebraMap k F (if i % p = n then β (i / p) ^ p else 0) * T ^ i =
      (∑ m ∈ Finset.range N, algebraMap k F (β m) * T ^ m) ^ p * T ^ n := by
  have hp0 : 0 < p := hp.out.pos
  intro N
  induction N with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Finset.range_zero, Finset.sum_empty]
    rw [zero_pow hp.out.ne_zero, zero_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [Nat.mod_eq_of_lt (hi'.trans hn), if_neg hi'.ne, map_zero, zero_mul]
  | succ N ih =>
    rw [show p * (N + 1) + n = (p * N + n) + p by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ, add_pow_char]
    have hblock : ∑ x ∈ Finset.range p, algebraMap k F (if (p * N + n + x) % p = n then
        β ((p * N + n + x) / p) ^ p else 0) * T ^ (p * N + n + x) =
        ((algebraMap k F) (β N) * T ^ N) ^ p * T ^ n := by
      rw [Finset.sum_eq_single 0]
      · have hm : (p * N + n + 0) % p = n := by
          rw [Nat.add_zero, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
        have hd : (p * N + n + 0) / p = N := by
          rw [Nat.add_zero, Nat.add_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hn,
            Nat.zero_add]
        rw [if_pos hm, hd, map_pow, Nat.add_zero, mul_pow, ← pow_mul, pow_add, mul_comm N p]; ring
      · intro x hx hx0
        rw [if_neg (mul_add_add_mod_ne p N n x hn hx0 (Finset.mem_range.1 hx)), map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_range.2 hp0) h
    rw [hblock, add_mul]

theorem isSer_pow_char_mul_pow (p : ℕ) [hp : Fact p.Prime] [CharP F p] {V : HPlace k F} {T w : F} {β : ℕ → k}
    (hT : V.1.valuation T ≤ 1) (n : ℕ) (hn : n < p) (hw : IsSer V T w β) :
    IsSer V T (w ^ p * T ^ n) (fun i => if i % p = n then β (i / p) ^ p else 0) := by
  have hp1 : 1 ≤ p := hp.out.one_le
  refine of_cof hT fun N => ⟨p * N + n, ?_, ?_⟩
  · nlinarith
  · rw [psum p n hn β T N, ← sub_mul, ← sub_pow_char, map_mul, map_pow, map_pow, mul_comm p N, pow_add, pow_mul]
    exact mul_le_mul' (pow_le_pow_left' (hw N) p) le_rfl

end SeriesFrobeniusShift
end G
end PadicSections
