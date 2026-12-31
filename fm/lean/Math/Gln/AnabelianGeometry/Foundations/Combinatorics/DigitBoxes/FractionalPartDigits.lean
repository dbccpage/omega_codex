import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.DigitExtraction

namespace PadicSections
namespace G
namespace DigitBoxExpansion

open Finset

theorem low_expand (q : ℕ) (hq : 1 ≤ q) : ∀ (M r : ℕ), r < q ^ M →
    r = ∑ x ∈ range M, (r / q ^ x % q) * q ^ x := by
  intro M
  induction M with
  | zero => intro r hr; simp at hr; simp [hr]
  | succ M ih =>
    intro r hr
    have h1 : r / q < q ^ M := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hr; exact hr
    rw [sum_range_succ']
    have h2 := ih (r / q) h1
    have h3 : ∑ x ∈ range M, r / q ^ (x + 1) % q * q ^ (x + 1) = q * ∑ x ∈ range M, (r / q) / q ^ x % q * q ^ x := by
      rw [mul_sum]; apply sum_congr rfl; intro x _
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [h3, ← h2]; simp
    have := Nat.mod_add_div r q
    linarith

theorem div_pow_mod (q u M x : ℕ) (hq : 1 ≤ q) (hx : x < M) :
    (u % q ^ M) / q ^ x % q = u / q ^ x % q := by
  conv_rhs => rw [← Nat.mod_add_div u (q ^ M)]
  have hM : q ^ M = q ^ x * (q * q ^ (M - x - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hM, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  rw [← hM, mul_assoc, Nat.add_mul_mod_self_left]

theorem digits_iff (q : ℕ) (hq : 1 ≤ q) (v p0 M : ℕ) (e : ℕ → ℕ) (he : ∀ x, e x < q) :
    (∀ x, x < M → v / q ^ (p0 + x) % q = e x) ↔ v / q ^ p0 % q ^ M = ∑ x ∈ range M, e x * q ^ x := by
  constructor
  · intro h
    rw [low_expand q hq M (v / q ^ p0 % q ^ M) (Nat.mod_lt _ (by positivity))]
    apply sum_congr rfl; intro x hx
    rw [mem_range] at hx
    rw [div_pow_mod q _ M x hq hx, Nat.div_div_eq_div_mul, ← pow_add, h x hx]
  · intro h x hx
    have := DigitExtraction.digit q hq e he x M hx
    rw [← h, div_pow_mod q _ M x hq hx, Nat.div_div_eq_div_mul, ← pow_add] at this
    exact this

end DigitBoxExpansion
end G
end PadicSections

namespace PadicSections
namespace G
namespace DigitBoxExpansion

theorem box_core (A E c P1 P2 P3 : ℕ) (hA : A < P3) (hE : E < P1) (hc : c < P2)
    (hv : A * P1 * P2 + E * P2 + c < P1 * P2 * P3 - 1) :
    E * (P1 * P2 * P3 - 1) ≤ (A + E * P3 * P2 + c * P3) * P1 ∧
    (A + E * P3 * P2 + c * P3) * P1 < (E + 1) * (P1 * P2 * P3 - 1) := by
  obtain ⟨a', rfl⟩ : ∃ a', P3 = A + 1 + a' := ⟨P3 - A - 1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', P1 = E + 1 + e' := ⟨P1 - E - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', P2 = c + 1 + c' := ⟨P2 - c - 1, by omega⟩
  set Q := (E + 1 + e') * (c + 1 + c') * (A + 1 + a') with hQ
  have hQ1 : 0 < Q := by rw [hQ]; positivity
  constructor
  · have : E * Q ≤ (A + E * (A + 1 + a') * (c + 1 + c') + c * (A + 1 + a')) * (E + 1 + e') := by
      rw [hQ]; nlinarith [Nat.zero_le (A * (E + 1 + e')), Nat.zero_le (c * (A + 1 + a') * (E + 1 + e'))]
    calc E * (Q - 1) ≤ E * Q := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := this
  · have hpos : 1 ≤ a' * (E + 1 + e') + c' * (E + 1 + e') * (A + 1 + a') + e' := by
      by_contra hcon
      have z1 : a' * (E + 1 + e') = 0 := by omega
      have z2 : c' * (E + 1 + e') * (A + 1 + a') = 0 := by omega
      have h2 : e' = 0 := by omega
      have h1 : a' = 0 := by
        rcases Nat.mul_eq_zero.mp z1 with h | h
        · exact h
        · omega
      have h3 : c' = 0 := by
        rcases Nat.mul_eq_zero.mp z2 with h | h
        · rcases Nat.mul_eq_zero.mp h with h' | h'
          · exact h'
          · omega
        · omega
      subst h1 h2 h3
      have : Q = A * (E + 1 + 0) * (c + 1 + 0) + E * (c + 1 + 0) + c + 1 := by rw [hQ]; ring
      omega
    have key : (A + E * (A + 1 + a') * (c + 1 + c') + c * (A + 1 + a')) * (E + 1 + e') +
        (a' * (E + 1 + e') + c' * (E + 1 + e') * (A + 1 + a') + e') + (E + 1) = (E + 1) * Q := by
      rw [hQ]; ring
    have : (E + 1) * (Q - 1) = (E + 1) * Q - (E + 1) := by rw [Nat.mul_sub, mul_one]
    omega

end DigitBoxExpansion
end G
end PadicSections

namespace PadicSections
namespace G
namespace DigitBoxExpansion

theorem box_nat (E e T P1 Q : ℕ) (h1 : E * Q ≤ T * P1) (h2 : T * P1 < (E + 1) * Q) :
    E = e ↔ (e * Q ≤ T * P1 ∧ T * P1 < (e + 1) * Q) := by
  constructor
  · rintro rfl; exact ⟨h1, h2⟩
  · rintro ⟨h3, h4⟩
    have a1 : e < E + 1 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h3 h2)
    have a2 : E < e + 1 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h4)
    omega

theorem box_iff (q n p0 M v e : ℕ) (hq : 2 ≤ q) (hv : v < q ^ n - 1) (hn : p0 + M ≤ n) :
    v / q ^ p0 % q ^ M = e ↔
      ((e : ℝ) / (q : ℝ) ^ M ≤ Int.fract ((q : ℝ) ^ (n - p0 - M) * (v : ℝ) / ((q : ℝ) ^ n - 1)) ∧
       Int.fract ((q : ℝ) ^ (n - p0 - M) * (v : ℝ) / ((q : ℝ) ^ n - 1)) < ((e : ℝ) + 1) / (q : ℝ) ^ M) := by
  set m := n - p0 - M with hm
  have hqn : q ^ n = q ^ M * q ^ p0 * q ^ m := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  set P1 := q ^ M with hP1
  set P2 := q ^ p0 with hP2
  set P3 := q ^ m with hP3
  have hP1p : 0 < P1 := by positivity
  have hP2p : 0 < P2 := by positivity
  set A := v / q ^ (p0 + M) with hAdef
  set E := v / P2 % P1 with hEdef
  set c := v % P2 with hcdef
  have hdec : v = A * P1 * P2 + E * P2 + c := by
    have e1 := Nat.mod_add_div v P2
    have e2 := Nat.mod_add_div (v / P2) P1
    have e3 : v / P2 / P1 = A := by rw [hAdef, Nat.div_div_eq_div_mul, hP1, hP2, ← pow_add]
    rw [e3] at e2
    calc v = c + P2 * (E + P1 * A) := by rw [e2]; exact e1.symm
      _ = _ := by ring
  have hvQ : v < P1 * P2 * P3 := by rw [← hqn]; omega
  have hA : A < P3 := by
    rw [hAdef, Nat.div_lt_iff_lt_mul (by positivity), pow_add, ← hP1, ← hP2]
    calc v < P1 * P2 * P3 := hvQ
      _ = P3 * (P2 * P1) := by ring
  have hE : E < P1 := Nat.mod_lt _ hP1p
  have hc : c < P2 := Nat.mod_lt _ hP2p
  have hv' : A * P1 * P2 + E * P2 + c < P1 * P2 * P3 - 1 := by rw [← hdec, ← hqn]; exact hv
  obtain ⟨k1, k2⟩ := box_core A E c P1 P2 P3 hA hE hc hv'
  set T := A + E * P3 * P2 + c * P3 with hT
  have hQ2 : 2 ≤ P1 * P2 * P3 := by omega
  have hTlt : T < P1 * P2 * P3 - 1 := by
    have : T * P1 < P1 * (P1 * P2 * P3 - 1) :=
      lt_of_lt_of_le k2 (Nat.mul_le_mul_right _ (by omega))
    rw [mul_comm P1 (P1 * P2 * P3 - 1)] at this
    exact Nat.lt_of_mul_lt_mul_right this
  have hD : ((q : ℝ) ^ n - 1) = ((P1 * P2 * P3 - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), ← hqn]; push_cast; ring
  have hDpos : (0 : ℝ) < ((P1 * P2 * P3 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P1 * P2 * P3 - 1)
  have hmul : (P3 : ℝ) * v = (A : ℝ) * ((P1 * P2 * P3 - 1 : ℕ) : ℝ) + T := by
    rw [Nat.cast_sub (by omega), hdec, hT]; push_cast; ring
  have hfr : Int.fract ((q : ℝ) ^ m * (v : ℝ) / ((q : ℝ) ^ n - 1)) = (T : ℝ) / ((P1 * P2 * P3 - 1 : ℕ) : ℝ) := by
    rw [Int.fract_eq_iff]
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_lt_one hDpos]; exact_mod_cast hTlt
    · refine ⟨A, ?_⟩
      rw [hD, show (q : ℝ) ^ m = (P3 : ℝ) by rw [hP3]; push_cast; rfl, hmul]
      field_simp
      push_cast; ring
  rw [hfr, div_le_div_iff₀ (by positivity) hDpos, div_lt_div_iff₀ hDpos (by positivity)]
  have hP1c : ((q : ℝ) ^ M) = (P1 : ℝ) := by rw [hP1]; push_cast; rfl
  rw [hP1c]
  have := box_nat E e T P1 (P1 * P2 * P3 - 1) k1 (by rw [mul_comm] at k2; linarith [k2])
  rw [this]
  constructor
  · rintro ⟨a, b⟩; constructor
    · exact_mod_cast (by linarith [a] : e * (P1 * P2 * P3 - 1) ≤ T * P1)
    · exact_mod_cast b
  · rintro ⟨a, b⟩; constructor
    · exact_mod_cast a
    · exact_mod_cast b

end DigitBoxExpansion
end G
end PadicSections
