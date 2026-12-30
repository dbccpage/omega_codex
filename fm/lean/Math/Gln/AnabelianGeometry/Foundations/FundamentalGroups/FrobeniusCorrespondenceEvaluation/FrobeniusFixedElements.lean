import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.ValuationCongruence

noncomputable section

namespace PadicSections
namespace G

section
variable {F : Type} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

def frobeniusPeriodicSet : Set F := {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}

theorem frobeniusPeriodic_iter {x : F} {a : ℕ} (h : x ^ (p ^ a) = x) : ∀ b : ℕ, x ^ (p ^ (a * b)) = x
  | 0 => by simp
  | b + 1 => by
    rw [Nat.mul_succ, pow_add, pow_mul, frobeniusPeriodic_iter h b, h]

theorem add_mem_frobeniusPeriodicSet {x y : F} (hx : x ∈ frobeniusPeriodicSet p) (hy : y ∈ frobeniusPeriodicSet p) :
    x + y ∈ frobeniusPeriodicSet p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [add_pow_char_pow, frobeniusPeriodic_iter p hxa b, Nat.mul_comm a b, frobeniusPeriodic_iter p hyb a]

theorem sub_mem_frobeniusPeriodicSet {x y : F} (hx : x ∈ frobeniusPeriodicSet p) (hy : y ∈ frobeniusPeriodicSet p) :
    x - y ∈ frobeniusPeriodicSet p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [sub_pow_char_pow, frobeniusPeriodic_iter p hxa b, Nat.mul_comm a b, frobeniusPeriodic_iter p hyb a]

theorem mul_mem_frobeniusPeriodicSet {x y : F} (hx : x ∈ frobeniusPeriodicSet p) (hy : y ∈ frobeniusPeriodicSet p) :
    x * y ∈ frobeniusPeriodicSet p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, frobeniusPeriodic_iter p hxa b, Nat.mul_comm a b, frobeniusPeriodic_iter p hyb a]

theorem one_mem_frobeniusPeriodicSet : (1 : F) ∈ frobeniusPeriodicSet p := ⟨1, le_rfl, one_pow _⟩

theorem zero_mem_frobeniusPeriodicSet : (0 : F) ∈ frobeniusPeriodicSet p :=
  ⟨1, le_rfl, zero_pow (pow_ne_zero _ hp.out.ne_zero)⟩

theorem pow_mem_frobeniusPeriodicSet {x : F} (hx : x ∈ frobeniusPeriodicSet p) : ∀ i : ℕ, x ^ i ∈ frobeniusPeriodicSet p
  | 0 => by simpa using one_mem_frobeniusPeriodicSet (F := F) p
  | i + 1 => by rw [pow_succ]; exact mul_mem_frobeniusPeriodicSet p (pow_mem_frobeniusPeriodicSet hx i) hx

theorem div_mem_frobeniusPeriodicSet {x y : F} (hx : x ∈ frobeniusPeriodicSet p) (hy : y ∈ frobeniusPeriodicSet p) :
    x / y ∈ frobeniusPeriodicSet p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [div_pow, frobeniusPeriodic_iter p hxa b, Nat.mul_comm a b, frobeniusPeriodic_iter p hyb a]

theorem eval_mem_frobeniusPeriodicSet (P : Polynomial F) (hP : ∀ k, P.coeff k ∈ frobeniusPeriodicSet p) {c : F}
    (hc : c ∈ frobeniusPeriodicSet p) : P.eval c ∈ frobeniusPeriodicSet p := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_induction _ (· ∈ frobeniusPeriodicSet p) (fun _ _ => add_mem_frobeniusPeriodicSet p)
    (zero_mem_frobeniusPeriodicSet p) ?_
  intro i _
  exact mul_mem_frobeniusPeriodicSet p (hP i) (pow_mem_frobeniusPeriodicSet p hc i)

theorem valuation_eq_one_of_mem_frobeniusPeriodicSet (W : ValuationSubring F) {x : F} (hx : x ∈ frobeniusPeriodicSet p) (h0 : x ≠ 0) :
    W.valuation x = 1 := by
  obtain ⟨n, hn, hxn⟩ := hx
  have hpn : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn
  have hv0 : W.valuation x ≠ 0 := by simpa using h0
  have e : W.valuation x ^ (p ^ n - 1) * W.valuation x = 1 * W.valuation x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, ← Valuation.map_pow, hxn]
  exact valueGroup_eq_one_of_pow_eq_one W (by omega) (mul_right_cancel₀ hv0 e)

end

end G
end PadicSections
