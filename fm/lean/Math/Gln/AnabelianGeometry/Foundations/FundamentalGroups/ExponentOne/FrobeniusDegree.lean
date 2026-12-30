import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.RamifiedCharacters

noncomputable section

namespace PadicSections
namespace G

theorem pow_pow_mul_eq_self₅ {Y : Type} [Field Y] (p n : ℕ) (c : Y) (hc : c ^ (p ^ n) = c) :
    ∀ q : ℕ, c ^ (p ^ (n * q)) = c := by
  intro q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hc]

theorem pow_pow_eq_pow_pow_mod₆ {Y : Type} [Field Y] (p n d : ℕ) (c : Y) (hc : c ^ (p ^ n) = c) :
    c ^ (p ^ d) = c ^ (p ^ (d % n)) := by
  conv_lhs => rw [← Nat.div_add_mod d n, pow_add, pow_mul, pow_pow_mul_eq_self₅ p n c hc]

theorem pow_pow_sub_one_eq_one {Y : Type} [Field Y] (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) (x : Y)
    (hx0 : x ≠ 0) (hx : x ^ (p ^ n) = x) : x ^ (p ^ n - 1) = 1 := by
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
  have : x ^ (p ^ n - 1) * x = 1 * x := by
    rw [← pow_succ, Nat.sub_add_cancel h1, hx, one_mul]
  exact mul_right_cancel₀ hx0 this

theorem frobeniusHasDegree_holds : FrobeniusHasDegree := by
  intro p _ E _ _ ph s d hFr n c hck hc
  obtain ⟨hd, hps, hv⟩ := hFr
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : CharP (HE.Cl E) p := charP_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective p
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  have hK : p ^ (n : ℕ) - 1 ≠ 0 := by
    have : 2 ≤ p ^ (n : ℕ) := le_trans hp2 (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (n : ℕ) := Nat.pow_le_pow_right (by omega) hn1)
    omega
  have hmem : c ∈ s := by
    by_cases h0 : c = 0
    · rw [h0]; exact s.zero_mem
    rw [← ValuationSubring.valuation_le_one_iff]
    by_contra hlt
    push Not at hlt
    have h1 := congrArg s.valuation (pow_pow_sub_one_eq_one p n hp2 hn1 c h0 hc)
    rw [map_pow, map_one] at h1
    have := one_lt_pow₀ hlt hK
    rw [h1] at this
    exact lt_irrefl _ this
  have hphc : ph c ^ (p ^ (n : ℕ)) = ph c := by rw [← map_pow, hc]
  have hcd : (c ^ (p ^ d)) ^ (p ^ (n : ℕ)) = c ^ (p ^ d) := by
    rw [← pow_mul, mul_comm, pow_mul, hc]
  have hδ : (ph c - c ^ (p ^ d)) ^ (p ^ (n : ℕ)) = ph c - c ^ (p ^ d) := by
    rw [sub_pow_char_pow, hphc, hcd]
  have hzero : ph c - c ^ (p ^ d) = 0 := by
    by_contra h0
    have h1 := congrArg s.valuation (pow_pow_sub_one_eq_one p n hp2 hn1 _ h0 hδ)
    rw [map_pow, map_one] at h1
    have := pow_lt_one₀ zero_le (hv c hmem) hK
    rw [h1] at this
    exact lt_irrefl _ this
  rw [sub_eq_zero.mp hzero]
  show c ^ (p ^ d) = c ^ (p ^ ((d : ZMod n).val))
  rw [ZMod.val_natCast]
  exact pow_pow_eq_pow_pow_mod₆ p n d c hc

end G
end PadicSections
