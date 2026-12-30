import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.TeichmullerLift

namespace PadicSections
namespace G

variable {A : Type} [Field A]

def FrobeniusPeriodicElements (p : ℕ) : Set A := {c | ∃ n : ℕ, 1 ≤ n ∧ c ^ (p ^ n) = c}

theorem pow_pow_mul_eq_self_of_pow_pow_eq {p n : ℕ} {c : A} (h : c ^ (p ^ n) = c) : ∀ k : ℕ, c ^ (p ^ (n * k)) = c := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem valuation_eq_one_of_mem_frobeniusPeriodic (W : ValuationSubring A) {p : ℕ} (hp : p.Prime) {c : A} (hc : c ∈ FrobeniusPeriodicElements p)
    (h0 : c ≠ 0) : W.valuation c = 1 := by
  obtain ⟨n, hn, hcn⟩ := hc
  refine valuation_eq_one_of_pow_eq_self W (q := p ^ n) ?_ hcn h0
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn

theorem mem_valuationSubring_of_mem_frobeniusPeriodic (W : ValuationSubring A) {p : ℕ} (hp : p.Prime) {c : A}
    (hc : c ∈ FrobeniusPeriodicElements p) : c ∈ W := by
  by_cases h0 : c = 0
  · rw [h0]; exact W.zero_mem
  rw [← ValuationSubring.valuation_le_one_iff, valuation_eq_one_of_mem_frobeniusPeriodic W hp hc h0]

theorem one_mem_frobeniusPeriodicElements {p : ℕ} : (1 : A) ∈ FrobeniusPeriodicElements p := ⟨1, le_rfl, one_pow _⟩

variable {p : ℕ} [Fact p.Prime] [CharP A p]

theorem add_mem_and_mul_mem_frobeniusPeriodicElements {a b : A} (ha : a ∈ FrobeniusPeriodicElements p) (hb : b ∈ FrobeniusPeriodicElements p) :
    a + b ∈ FrobeniusPeriodicElements p ∧ a * b ∈ FrobeniusPeriodicElements p := by
  obtain ⟨n, hn, han⟩ := ha
  obtain ⟨m, hm, hbm⟩ := hb
  have h1 := pow_pow_mul_eq_self_of_pow_pow_eq han m
  have h2 := pow_pow_mul_eq_self_of_pow_pow_eq hbm n
  rw [Nat.mul_comm] at h2
  refine ⟨⟨n * m, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩,
    ⟨n * m, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩⟩
  · rw [add_pow_char_pow, h1, h2]
  · rw [mul_pow, h1, h2]

theorem neg_mem_frobeniusPeriodicElements {a : A} (ha : a ∈ FrobeniusPeriodicElements p) : -a ∈ FrobeniusPeriodicElements p := by
  obtain ⟨n, hn, han⟩ := ha
  refine ⟨n, hn, ?_⟩
  have := sub_pow_char_pow (p := p) (n := n) (0 : A) a
  rw [zero_sub, zero_pow (pow_pos (Fact.out : p.Prime).pos _).ne', zero_sub, han] at this
  exact this

omit [CharP A p] in
theorem zero_mem_frobeniusPeriodicElements : (0 : A) ∈ FrobeniusPeriodicElements p :=
  ⟨1, le_rfl, by rw [zero_pow (pow_pos (Fact.out : p.Prime).pos _).ne']⟩


end G
end PadicSections
