import Gln.ForMathlib.Analysis.SumBounds
import Gln.ForMathlib.Modular.Hecke.Isogeny
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Real Modular Finset

namespace SerreUniformityTheory

variable {p : ℕ}

def detPairing (X Y : MatMod p) : ZMod p := (X * Y.adjugate).trace

theorem detPairing_fin_two (X Y : MatMod p) :
    detPairing X Y = X 0 0 * Y 1 1 + X 1 1 * Y 0 0 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1 := by
  simp [detPairing, trace_fin_two, Matrix.mul_apply, adjugate_fin_two]
  ring

theorem detPairing_comm (X Y : MatMod p) : detPairing X Y = detPairing Y X := by
  simp only [detPairing_fin_two]
  ring

theorem detPairing_smul_left (t : ZMod p) (X Y : MatMod p) :
    detPairing (t • X) Y = t * detPairing X Y := by
  simp [detPairing]

theorem detPairing_add_left (X X' Y : MatMod p) :
    detPairing (X + X') Y = detPairing X Y + detPairing X' Y := by
  simp [detPairing, add_mul]

section Invariance

variable (g : SpecialLinearGroup (Fin 2) (ZMod p)) (ψ X : MatMod p)

theorem detPairing_inv_mul : detPairing (g⁻¹.1 * X) ψ = detPairing X (g.1 * ψ) := by
  rw [detPairing, detPairing, adjugate_mul_distrib, ← mul_assoc, trace_mul_cycle X, g.coe_inv]

theorem inv_mul_eq_smul_iff (t : ZMod p) : g⁻¹.1 * X = t • ψ ↔ X = t • (g.1 * ψ) := by
  rw [← mul_smul_comm]
  exact Units.inv_mul_eq_iff_eq_mul g.toGL

end Invariance

variable [Fact p.Prime] {n : ℕ}

def hyperplaneLineIndicator (ψ X : MatMod p) : Fin 2 → ℕ :=
  ![if detPairing X ψ = 0 then 1 else 0, ∑ t : ZMod p, if X = t • ψ then 1 else 0]

theorem sum_ite_eq_smul {ψ : MatMod p} (hψ : ψ ≠ 0) (X : MatMod p) :
    (∑ t : ZMod p, if X = t • ψ then 1 else 0) = if ∃ t : ZMod p, X = t • ψ then 1 else 0 := by
  obtain ⟨t, rfl⟩ | none := em (∃ t : ZMod p, X = t • ψ)
  · simp [(smul_left_injective (ZMod p) hψ).eq_iff]
  · simp [not_exists.1 none]

variable (p n) in
noncomputable def decayWeights (m : ℝ) : Fin 2 → ℝ :=
  ![exp (-2 * π * m / n ^ 2), n ^ 4 / p * exp (-2 * π * m * n ^ 2 / p ^ 2)]

theorem decayWeights_pos (hn : 1 ≤ n) (m : ℝ) (i : Fin 2) : 0 < decayWeights p n m i := by
  have p_pos := NeZero.pos p
  fin_cases i <;> dsimp [decayWeights] <;> positivity

noncomputable def isogenyWeight (ψ : MatMod p) (n : ℕ) (X : MatMod p) (m : ℝ) : ℝ :=
  ∑ i, decayWeights p n m i * hyperplaneLineIndicator ψ X i

theorem sum_gaussian_le {c b : ℝ} (hb : 1 ≤ b) (le : 1 / b ^ 2 ≤ c) (M : ℕ) :
    ∑ k ∈ Icc 1 M, exp (-2 * π * (k ^ 2 * c)) ≤ 9 * b := by
  have exponent_le (k : ℕ) : -2 * π * (k ^ 2 * c) ≤ 1 + -(b⁻¹ * k) := by
    grw [neg_mul, neg_mul, ← le, ← two_le_pi, one_div, ← inv_pow]
    nlinarith [sq_nonneg (b⁻¹ * k - 1)]
  calc _ ≤ exp 1 * ∑ k ∈ Iic M, exp (-(b⁻¹ * k)) := by
        grw [exponent_le, Icc_subset_Iic_self]
        simp only [exp_add, mul_sum, le_rfl]
    _ ≤ exp 1 * (exp b⁻¹ * b) := by
        simpa [exp_pos] using sum_Iic_pow_mul_exp_neg_le (k := 0) (c := b⁻¹) (by positivity)
    _ ≤ 3 * (3 * b) := by grw [inv_le_one_of_one_le₀ hb, exp_one_lt_three, exp_one_lt_three]
    _ = _ := by ring

variable {ψ : MatMod p} {X : MatInt}

theorem sum_ite_gaussian_le {c b : ℝ} (hc : 1 ≤ p ^ 2 * c) (hb : 1 ≤ b) (P : MatMod p → Prop)
    [DecidablePred P] (hP : ∀ A, ∀ t ≠ (0 : ZMod p), P (t • A) → P A) {A : MatMod p}
    (le : P A → 1 / b ^ 2 ≤ c) (M : ℕ) :
    ∑ k ∈ Icc 1 M, (if P ((k : ZMod p) • A) then exp (-2 * π * (k ^ 2 * c)) else 0) ≤ 9 * b := by
  rw [← sum_filter]
  by_cases holds : P A
  · grw [filter_subset, sum_gaussian_le hb (le holds)]
  calc _ ≤ ∑ k ∈ Icc 1 M with p ∣ k, exp (-2 * π * (k ^ 2 * c)) := by
        gcongr with k
        rw [← ZMod.natCast_eq_zero_iff]
        exact fun h ↦ by_contra fun ne_zero ↦ holds (hP A _ ne_zero h)
    _ ≤ ∑ l ∈ Icc 1 M, exp (-2 * π * (l ^ 2 * (p ^ 2 * c))) := by
        grw [sum_Icc_filter_dvd_le (fun _ ↦ exp_nonneg _) (NeZero.pos p)]
        exact (sum_congr rfl fun l _ ↦ by push_cast; ring_nf).le
    _ ≤ 9 * b := by grw [sum_gaussian_le le_rfl (by simpa), hb]

theorem sum_isogenyWeight_multiples_le (hn : 1 ≤ n) (hnp : n ^ 4 ≤ p) (hψ : ψ ≠ 0) {c d : ℕ}
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (det_eq : d = X.det) (orthogonal : detPairing (reduce p X) ψ = 0 → n ^ 2 ≤ c ^ 2 * d)
    (parallel : (∃ t : ZMod p, reduce p X = t • ψ) → n ^ 6 ≤ c ^ 2 * d) (M : ℕ) :
    ∑ k ∈ Icc 1 M, isogenyWeight ψ n (reduce p ((k : ℤ) • X)) ((k : ℤ) • X).det ≤ 18 * c := by
  have p_pos := NeZero.pos p
  let θ₁ (k : ℕ) : ℝ := if detPairing ((k : ZMod p) • reduce p X) ψ = 0 then
    exp (-2 * π * (k ^ 2 * (d / n ^ 2))) else 0
  let θ₂ (k : ℕ) : ℝ := if ∃ t : ZMod p, (k : ZMod p) • reduce p X = t • ψ then
    exp (-2 * π * (k ^ 2 * (d * n ^ 2 / p ^ 2))) else 0
  have weight_eq (k : ℕ) :
      isogenyWeight ψ n (reduce p ((k : ℤ) • X)) ((k : ℤ) • X).det = θ₁ k + n ^ 4 / p * θ₂ k := by
    simp [θ₁, θ₂, isogenyWeight, decayWeights, hyperplaneLineIndicator, ↓sum_ite_eq_smul hψ,
      reduce_smul, ← det_eq,
      -zsmul_eq_mul, -natCast_zsmul]
    ring_nf
  have first : ∑ k ∈ Icc 1 M, θ₁ k ≤ 9 * c := by
    have large : (1 : ℝ) ≤ p ^ 2 * (d / n ^ 2) := by
      have n_le : n ≤ p := (Nat.le_self_pow four_ne_zero n).trans hnp
      rw [← mul_div_assoc, one_le_div (by positivity)]
      grw [← hd, Nat.cast_one, mul_one, n_le]
    have bound (h : detPairing (reduce p X) ψ = 0) : (1 / c ^ 2 : ℝ) ≤ d / n ^ 2 := by
      field_simp
      exact mod_cast orthogonal h
    exact sum_ite_gaussian_le large (mod_cast hc) (detPairing · ψ = 0)
      (by simp +contextual [detPairing_smul_left]) bound M
  have second : ∑ k ∈ Icc 1 M, θ₂ k ≤ 9 * (c * p / n ^ 4) := by
    have large : (1 : ℝ) ≤ p ^ 2 * (d * n ^ 2 / p ^ 2) := by
      field_simp
      exact mod_cast (by nlinarith : 1 ≤ d * n ^ 2)
    have one_le : (1 : ℝ) ≤ c * p / n ^ 4 :=
      (one_le_div (by positivity)).2 (mod_cast (by nlinarith : n ^ 4 ≤ c * p))
    have bound (h : ∃ t : ZMod p, reduce p X = t • ψ) :
        (1 / (c * p / n ^ 4) ^ 2 : ℝ) ≤ d * n ^ 2 / p ^ 2 := by
      field_simp
      exact mod_cast parallel h
    refine sum_ite_gaussian_le large one_le (∃ t : ZMod p, · = t • ψ) ?_ bound M
    rintro A t ht ⟨t', (h : t • A = t' • ψ)⟩
    exact ⟨t⁻¹ * t', by rw [mul_smul, ← h, inv_smul_smul₀ ht]⟩
  calc _ = ∑ k ∈ Icc 1 M, θ₁ k + n ^ 4 / p * ∑ k ∈ Icc 1 M, θ₂ k := by
        simp only [weight_eq, sum_add_distrib, mul_sum]
    _ ≤ 9 * c + n ^ 4 / p * (9 * (c * p / n ^ 4) : ℝ) := by grw [first, second]
    _ = 18 * c := by field

end SerreUniformityTheory
