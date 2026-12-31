import Mathlib
import Gln.ForMathlib.Compatibility.Statements
open Finset
noncomputable section
namespace CyclicBaseChange.L.AnalyticConductorInequalities
theorem one_le_prod_real₂ {α : Type} {s : Finset α} {f : α → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (1 ≤ ·) (fun _ _ a b => one_le_mul_of_one_le_of_one_le a b) le_rfl h
theorem mul_sq_pow_mul_sq_le_pow (D Q I : ℝ) (hD : 1 ≤ D) (hQ : 1 ≤ Q) (hI : 1 ≤ I) (E : ℕ) :
    (Q * D ^ 2) ^ E * I ^ 2 ≤ (D * Q * I) ^ (2 * E + 2) := by
  have a1 : Q * D ^ 2 ≤ (D * Q * I) ^ 2 := by
    have : 1 ≤ Q * I ^ 2 := one_le_mul_of_one_le_of_one_le hQ (one_le_pow₀ hI)
    have e : (D * Q * I) ^ 2 = (Q * D ^ 2) * (Q * I ^ 2) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by positivity) this
  have a2 : I ^ 2 ≤ (D * Q * I) ^ 2 := by
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    have : 1 ≤ D * Q := one_le_mul_of_one_le_of_one_le hD hQ
    exact le_mul_of_one_le_left (by linarith) this
  rw [pow_add, pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) a1 E) a2 (by positivity) (by positivity)
theorem prod_pow_union_le {α : Type} [DecidableEq α] (S T : Finset α) (q : α → ℝ) (hq : ∀ v, 1 ≤ q v) (l c m : α → ℕ) (E : ℕ) (Δ : ℝ)
    (hT : ∀ v ∈ T, 0 < c v) (hout : ∀ v ∉ T, c v = 0) (hΔ : ∏ v ∈ T, (q v : ℝ) ^ c v ≤ Δ)
    (hm : ∀ v ∈ S ∪ T, m v ≤ E * ((if v ∈ S then l v else 0) + c v + 1)) :
    ∏ v ∈ S ∪ T, (q v : ℝ) ^ m v ≤ ((∏ v ∈ S, (q v : ℝ) ^ (l v + 1)) * Δ ^ 2) ^ E := by
  have q1 : ∀ v, (1 : ℝ) ≤ q v := hq
  have q0 : ∀ v, (0 : ℝ) ≤ q v := fun v => zero_le_one.trans (q1 v)
  set l' : α → ℕ := fun v => if v ∈ S then l v else 0 with hl'
  set P := ∏ v ∈ T, (q v : ℝ) ^ c v with hP
  have P1 : 1 ≤ P := by
    have : ∀ v ∈ T, (1 : ℝ) ≤ (q v : ℝ) ^ c v := fun v _ => one_le_pow₀ (q1 v)
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) this
  have D0 : 0 ≤ Δ := by linarith
  have s1 : ∏ v ∈ S ∪ T, (q v : ℝ) ^ m v ≤ ∏ v ∈ S ∪ T, (q v : ℝ) ^ (E * (l' v + c v + 1)) :=
    Finset.prod_le_prod₀ (fun _ _ => by have := q0 ‹_›; positivity) fun v hv => pow_le_pow_right₀ (q1 v) (hm v hv)
  have s2 : ∏ v ∈ S ∪ T, (q v : ℝ) ^ c v = P := by
    refine (Finset.prod_subset subset_union_right fun v _ h => ?_).symm
    simp [hout v h]
  have s3 : ∏ v ∈ S ∪ T, (q v : ℝ) ^ (l' v + 1) ≤ (∏ v ∈ S, (q v : ℝ) ^ (l v + 1)) * P := by
    have e : S ∪ T = S ∪ (T \ S) := by simp
    rw [e, Finset.prod_union disjoint_sdiff]
    have a1 : ∏ v ∈ S, (q v : ℝ) ^ (l' v + 1) = ∏ v ∈ S, (q v : ℝ) ^ (l v + 1) :=
      Finset.prod_congr rfl fun v hv => by simp [hl', hv]
    have a2 : ∏ v ∈ T \ S, (q v : ℝ) ^ (l' v + 1) ≤ P := by
      have b1 : ∏ v ∈ T \ S, (q v : ℝ) ^ (l' v + 1) ≤ ∏ v ∈ T \ S, (q v : ℝ) ^ c v := by
        refine Finset.prod_le_prod₀ (fun v _ => by have := q0 v; positivity) fun v hv => ?_
        have m1 := Finset.mem_sdiff.1 hv
        have : l' v = 0 := by simp [hl', m1.2]
        rw [this]
        exact pow_le_pow_right₀ (q1 v) (by have := hT v m1.1; omega)
      refine b1.trans ?_
      have e3 := Finset.prod_sdiff (f := fun v => (q v : ℝ) ^ c v) (Finset.sdiff_subset (s := T) (t := S))
      have o1 : 1 ≤ ∏ v ∈ T \ (T \ S), (q v : ℝ) ^ c v := one_le_prod_real₂ fun v _ => one_le_pow₀ (q1 v)
      rw [hP, ← e3]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun v _ => by have := q0 v; positivity) o1
    rw [a1]
    exact mul_le_mul_of_nonneg_left a2 (Finset.prod_nonneg fun v _ => by have := q0 v; positivity)
  refine s1.trans ?_
  have s4 : ∏ v ∈ S ∪ T, (q v : ℝ) ^ (E * (l' v + c v + 1)) =
      ((∏ v ∈ S ∪ T, (q v : ℝ) ^ (l' v + 1)) * ∏ v ∈ S ∪ T, (q v : ℝ) ^ c v) ^ E := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_add, ← pow_mul, mul_comm]
    congr 2
    ring
  rw [s4, s2]
  have Q0 : 0 ≤ ∏ v ∈ S, (q v : ℝ) ^ (l v + 1) := Finset.prod_nonneg fun v _ => by have := q0 v; positivity
  refine pow_le_pow_left₀ (mul_nonneg (Finset.prod_nonneg fun v _ => by have := q0 v; positivity) (by linarith)) ?_ E
  calc _ ≤ ((∏ v ∈ S, (q v : ℝ) ^ (l v + 1)) * P) * P := mul_le_mul_of_nonneg_right s3 (by linarith)
    _ = (∏ v ∈ S, (q v : ℝ) ^ (l v + 1)) * (P * P) := by ring
    _ ≤ (∏ v ∈ S, (q v : ℝ) ^ (l v + 1)) * Δ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ Q0
      rw [sq]
      exact mul_le_mul hΔ hΔ (by linarith) D0
theorem one_add_sum_le (m : Multiset ℝ) (h : ∀ x ∈ m, 0 ≤ x) : 1 + m.sum ≤ (m.map fun x => 3 + x).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have i := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ha := h a (Multiset.mem_cons_self a m)
    have s0 : 0 ≤ m.sum := Multiset.sum_nonneg fun x hx => h x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons]
    nlinarith
theorem three_add_sum_le (m : Multiset ℝ) (h : ∀ x ∈ m, 0 ≤ x) (h0 : m ≠ 0) : 3 + m.sum ≤ (m.map fun x => 3 + x).prod := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h0
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have i := one_add_sum_le t fun x hx => h x (Multiset.mem_cons_of_mem hx)
  have ha := h x (Multiset.mem_cons_self x t)
  have s0 : 0 ≤ t.sum := Multiset.sum_nonneg fun x hx => h x (Multiset.mem_cons_of_mem hx)
  simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons]
  nlinarith
theorem mu_le (m : Multiset ℝ) (h : ∀ x ∈ m, 0 ≤ x) (h0 : m ≠ 0) : 3 + 2 * m.sum ≤ ((m.map fun x => 3 + x).prod) ^ 2 := by
  have i := three_add_sum_le m h h0
  have s0 : 0 ≤ m.sum := Multiset.sum_nonneg h
  nlinarith
theorem Kb (z : ℝ) (d A R N : ℕ) (h : (3 : ℝ) ^ d ≤ z) (h3 : 3 ≤ z) (hd : 1 ≤ d) (hR : 0 < R) :
    3 ≤ z ^ (9 * A + 3 * R + 2 * N ^ 2 + 3) ∧ (3 : ℝ) ^ (9 * (A * d) + 3) ≤ z ^ (9 * A + 3 * R + 2 * N ^ 2 + 3) ∧
    (z ^ A) ^ 9 * ((R : ℝ) + 1) ^ 3 * Real.exp (2 * N ^ 2 * d) ≤ z ^ (9 * A + 3 * R + 2 * N ^ 2 + 3) := by
  have z1 : 1 ≤ z := by linarith
  have z0 : 0 ≤ z := by linarith
  refine ⟨?_, ?_, ?_⟩
  · calc 3 ≤ z := h3
      _ = z ^ 1 := (pow_one z).symm
      _ ≤ _ := pow_le_pow_right₀ z1 (by omega)
  · calc (3 : ℝ) ^ (9 * (A * d) + 3) ≤ (3 : ℝ) ^ (d * (9 * A + 3)) :=
        pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = ((3 : ℝ) ^ d) ^ (9 * A + 3) := pow_mul _ _ _
      _ ≤ z ^ (9 * A + 3) := pow_le_pow_left₀ (by positivity) h _
      _ ≤ _ := pow_le_pow_right₀ z1 (by omega)
  · have a1 : ((R : ℝ) + 1) ^ 3 ≤ z ^ (3 * R) := by
      have : (R : ℝ) + 1 ≤ 3 ^ R := by
        have := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) R
        have r0 : (0 : ℝ) ≤ R := by positivity
        norm_num at this
        nlinarith
      calc ((R : ℝ) + 1) ^ 3 ≤ ((3 : ℝ) ^ R) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        _ = (3 : ℝ) ^ (3 * R) := by rw [← pow_mul, mul_comm]
        _ ≤ z ^ (3 * R) := pow_le_pow_left₀ (by norm_num) h3 _
    have a2 : Real.exp (2 * N ^ 2 * d) ≤ z ^ (2 * N ^ 2) := by
      have e : (2 * (N : ℝ) ^ 2 * d) = ((2 * N ^ 2 * d : ℕ) : ℝ) := by push_cast; ring
      rw [e, ← Real.exp_one_pow]
      calc Real.exp 1 ^ (2 * N ^ 2 * d) ≤ (3 : ℝ) ^ (2 * N ^ 2 * d) :=
            pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
        _ = ((3 : ℝ) ^ d) ^ (2 * N ^ 2) := by rw [← pow_mul, mul_comm d]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h _
    calc _ ≤ (z ^ A) ^ 9 * z ^ (3 * R) * z ^ (2 * N ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left a1 (by positivity)) a2 (Real.exp_pos _).le (by positivity)
      _ = z ^ (9 * A + 3 * R + 2 * N ^ 2) := by
          rw [← pow_mul, ← pow_add, ← pow_add, mul_comm A 9]
      _ ≤ _ := pow_le_pow_right₀ z1 (by omega)
theorem le_one_sub_div_log_of_pow_bound {c β K size z : ℝ} {B A' : ℕ} (c0 : 0 < c) (hB : 0 < B) (hA : 0 < A') (s3 : 3 ≤ size) (z3 : 3 ≤ z)
    (hz : z ≤ size ^ A') (hK : K = z ^ B) (hb : β ≤ 1 - c / Real.log K) :
    β ≤ 1 - (c / (B * A')) / Real.log size := by
  have ls : 0 < Real.log size := Real.log_pos (by linarith)
  have lz : 0 < Real.log z := Real.log_pos (by linarith)
  have e1 : Real.log K = B * Real.log z := by rw [hK, Real.log_pow]
  have e2 : Real.log z ≤ A' * Real.log size := by
    have := Real.log_le_log (by linarith) hz
    rwa [Real.log_pow] at this
  have B0 : (0 : ℝ) < B := by exact_mod_cast hB
  have A0 : (0 : ℝ) < A' := by exact_mod_cast hA
  have : (c / (B * A')) / Real.log size ≤ c / Real.log K := by
    rw [e1, div_div]
    refine div_le_div_of_nonneg_left c0.le (by positivity) ?_
    have := mul_le_mul_of_nonneg_left e2 B0.le
    nlinarith
  linarith
end CyclicBaseChange.L.AnalyticConductorInequalities
