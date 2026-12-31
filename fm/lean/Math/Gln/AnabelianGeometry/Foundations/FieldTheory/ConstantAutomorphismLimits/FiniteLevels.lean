import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.Statements

noncomputable section

namespace PadicSections
namespace G

section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP (HE.Cl K) p]

theorem closure_pow_pow_mul_eq_self₂ {x : HE.Cl K} {n : ℕ} (h : x ^ (p ^ n) = x) (k : ℕ) :
    x ^ (p ^ (n * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem add_mem_kSet {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) :
    x + y ∈ HE.kSet (K := K) p ∧ x * y ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  have h1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ex := closure_pow_pow_mul_eq_self₂ hxa b
  have ey : y ^ (p ^ (a * b)) = y := by rw [mul_comm]; exact closure_pow_pow_mul_eq_self₂ hyb a
  refine ⟨⟨a * b, h1, ?_⟩, ⟨a * b, h1, ?_⟩⟩
  · rw [add_pow_char_pow, ex, ey]
  · rw [mul_pow, ex, ey]

def FrobeniusFactorialFixedSet (p : ℕ) (K : Type) [Field K] (N : ℕ) : Set (HE.Cl K) :=
  {x | x ^ (p ^ N.factorial) = x}

theorem frobeniusFactorialFixedSet_finite (N : ℕ) : (FrobeniusFactorialFixedSet p K N).Finite := by
  have hq : 1 < p ^ N.factorial :=
    Nat.one_lt_pow (Nat.factorial_pos N).ne' hp.out.one_lt
  let f : Polynomial (HE.Cl K) := Polynomial.X ^ (p ^ N.factorial) - Polynomial.X
  have hf : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (HE.Cl K) hq
  refine (Polynomial.finite_setOfPred_isRoot hf).subset ?_
  intro x hx
  simp [f, Polynomial.IsRoot, sub_eq_zero]
  exact hx

theorem frobeniusFactorialFixedSet_sub (N : ℕ) : FrobeniusFactorialFixedSet p K N ⊆ HE.kSet (K := K) p :=
  fun x hx => ⟨N.factorial, Nat.factorial_pos N, hx⟩

theorem mem_frobeniusFactorialFixedSet_of_mem_kSet {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) :
    ∃ N, x ∈ FrobeniusFactorialFixedSet p K N := by
  obtain ⟨n, hn, h⟩ := hx
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hn le_rfl
  exact ⟨n, by show x ^ (p ^ n.factorial) = x; rw [hk]; exact closure_pow_pow_mul_eq_self₂ h k⟩

theorem pow_mem_frobeniusFactorialFixedSet {N : ℕ} {x : HE.Cl K} (hx : x ∈ FrobeniusFactorialFixedSet p K N) (k : ℕ) :
    x ^ k ∈ FrobeniusFactorialFixedSet p K N := by
  show (x ^ k) ^ (p ^ N.factorial) = x ^ k
  rw [← pow_mul, mul_comm, pow_mul]
  rw [show x ^ (p ^ N.factorial) = x from hx]

theorem map_pow_of_map_mul_on_kSet {s : HE.Cl K → HE.Cl K}
    (hmul : ∀ x ∈ HE.kSet (K := K) p, ∀ y ∈ HE.kSet (K := K) p, s (x * y) = s x * s y)
    (h1 : s 1 = 1) {N : ℕ} {x : HE.Cl K} (hx : x ∈ FrobeniusFactorialFixedSet p K N) (k : ℕ) :
    s (x ^ k) = s x ^ k := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, hmul _ (frobeniusFactorialFixedSet_sub N (pow_mem_frobeniusFactorialFixedSet hx k)) _ (frobeniusFactorialFixedSet_sub N hx), ih, pow_succ]

theorem maps_T {s s' : HE.Cl K → HE.Cl K} (hs : HE.IsInverseConstantAutPair (K := K) p s s') {N : ℕ}
    {x : HE.Cl K} (hx : x ∈ FrobeniusFactorialFixedSet p K N) : s x ∈ FrobeniusFactorialFixedSet p K N := by
  show s x ^ (p ^ N.factorial) = s x
  rw [← map_pow_of_map_mul_on_kSet (fun a ha b hb => (hs.2.2.2.2 a ha b hb).2) hs.2.2.2.1 hx]
  rw [show x ^ (p ^ N.factorial) = x from hx]

end

end G
end PadicSections
