import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.FramesAndCounts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices.Sc
open AbcFoundations HCone MumfordTateTateForms

structure Num (l e ρ c₀ δ I : ℕ) (C c gap : ℝ) (i w a b P T m ϱ : ℕ) : Prop where
  i_le : i + 1 ≤ w
  w8 : 8 ≤ w
  Pq : P = (l ^ b) ^ I
  NP : l ^ a = P ^ (δ + 2)
  PT : P = T * w ^ 3
  wT : w ≤ T
  Pm : P = (m * w) ^ 2
  wm : w ≤ m
  ϱ_eq : ϱ = m * w ^ 2 * (l ^ b) ^ ρ * w
  ϱ_dvd : ϱ ∣ P
  c_dvd : l ^ c₀ ∣ P
  gap : Real.log (ϱ / m) ≤ gap * Real.log P
  C_le : C ≤ w
  c_ge : 1 ≤ c * w
  L9 : 9 * Real.log (l ^ a : ℕ) ≤ w
  Le : 2 * Real.log (l ^ a : ℕ) ^ e ≤ w

theorem nums {l : ℕ} (hl : 2 ≤ l) (e ρ c₀ δ : ℕ) (C : ℝ) {c gap : ℝ} (hc : 0 < c) (hg : 0 < gap) :
    ∃ (I : ℕ) (w a b P T m ϱ : ℕ → ℕ), Tendsto (fun i => Real.log (T i) / Real.log (P i)) atTop (𝓝 1) ∧
      ∀ i, Num l e ρ c₀ δ I C c gap i (w i) (a i) (b i) (P i) (T i) (m i) (ϱ i) := by
  obtain ⟨I₁, hI⟩ := exists_nat_ge ((3 + ρ) / gap)
  obtain ⟨I, eI⟩ : ∃ I, I = I₁ + ρ + 3 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * I * (δ + 2) * Real.log l := ⟨_, rfl⟩
  obtain ⟨i₀, h₀⟩ := eventually_atTop.1 ((ev_poly hl C 0).and ((ev_poly hl c⁻¹ 0).and ((ev_poly hl (9 * A) 2).and
    ((ev_poly hl (2 * A ^ e) (2 * e)).and (eventually_ge_atTop (c₀ + 3))))))
  have l1 : (1 : ℝ) < l := by exact_mod_cast hl
  have ll := Real.log_pos l1
  have hb : ∀ i, ∃ b, (i + i₀) * I = b + 2 ∧ (i + i₀) * ρ ≤ b ∧ i + i₀ ≤ b := fun i => by
    have := (h₀ (i + i₀) (by omega)).2.2.2.2
    refine ⟨(i + i₀) * I - 2, ?_⟩
    rw [eI, mul_add, mul_add]
    omega
  choose b b1 b2 b3 using hb
  refine ⟨2 * I, fun i => l ^ (i + i₀), fun i => (i + i₀) * (2 * b i + 4) * (δ + 2), fun i => (i + i₀) * (i + i₀),
    fun i => (l ^ (i + i₀)) ^ (2 * b i + 4), fun i => (l ^ (i + i₀)) ^ (2 * b i + 1), fun i => (l ^ (i + i₀)) ^ (b i + 1),
    fun i => (l ^ (i + i₀)) ^ (b i + 4 + (i + i₀) * ρ), ?_, fun i => ?_⟩
  · have t : Tendsto (fun i => (2 * b i + 4 : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun i => by
        have : (i : ℝ) ≤ b i := by exact_mod_cast (by have := b3 i; omega : i ≤ b i)
        have : (0 : ℝ) ≤ b i := by positivity
        linarith) tendsto_natCast_atTop_atTop
    have := (t.const_div_atTop 3).const_sub 1
    rw [sub_zero] at this
    refine this.congr fun i => ?_
    have := (h₀ (i + i₀) (by omega)).2.2.2.2
    have : (0 : ℝ) < (i + i₀ : ℕ) := by exact_mod_cast (by omega : 0 < i + i₀)
    simp only [Nat.cast_pow, Real.log_pow]
    push_cast at *
    field_simp
    ring
  obtain ⟨k1, k2, k3, k4, k5⟩ := h₀ (i + i₀) (by omega)
  have a1 := b1 i; have a2 := b2 i; have a3 := b3 i
  have li : i ≤ i + i₀ := by omega
  beta_reduce
  generalize i + i₀ = n at *
  generalize b i = b at *
  have w1 : n < l ^ n := Nat.lt_pow_self hl
  have w0 : 0 < l ^ n := by omega
  have eb : 2 * b + 4 = 2 * (n * I) := by omega
  have eL : Real.log (l ^ (n * (2 * b + 4) * (δ + 2)) : ℕ) = A * n ^ 2 := by
    rw [Nat.cast_pow, Real.log_pow, eb, hA]; push_cast; ring
  refine ⟨by omega, ?_, ?_, by rw [pow_mul, pow_mul], by ring, Nat.le_self_pow (by omega) _, by ring,
    Nat.le_self_pow (by omega) _, by ring, pow_dvd_pow _ (by omega),
    (pow_dvd_pow _ (by omega)).trans (dvd_pow_self _ (by omega)), ?_, by simpa using k1, ?_, ?_, ?_⟩
  · exact (Nat.pow_le_pow_left hl 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [eb]; ring
  · have e : (((l ^ n) ^ (b + 4 + n * ρ) : ℕ) : ℝ) / ((l ^ n) ^ (b + 1) : ℕ) = ((l : ℝ) ^ n) ^ (3 + n * ρ) := by
      push_cast; field_simp; ring
    rw [e, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow _ (2 * b + 4), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (one_le_pow₀ l1.le))
    rw [eb, eI]
    rw [div_le_iff₀ hg] at hI
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have := mul_le_mul_of_nonneg_left hI (zero_le_one.trans n1)
    have : 0 ≤ gap * n * (I₁ + 2 * ρ + 6) := by positivity
    push_cast
    nlinarith
  · rw [pow_zero, mul_one, inv_le_iff_one_le_mul₀' hc] at k2
    exact_mod_cast k2
  · rw [eL]; push_cast; linarith
  · rw [eL, mul_pow, ← pow_mul]; push_cast; linarith

namespace Num
variable {l e ρ c₀ δ I : ℕ} {C c gap : ℝ} {i w a b P T m ϱ : ℕ} (h : Num l e ρ c₀ δ I C c gap i w a b P T m ϱ)
include h
theorem two_mul_T_le_P : 2 * T ≤ P := by
  rw [h.PT, mul_comm 2]
  exact Nat.mul_le_mul_left _ (le_trans (by have := h.w8; omega) (Nat.le_self_pow three_ne_zero w))
theorem wP : w ≤ P := by have := h.two_mul_T_le_P; have := h.wT; omega
theorem sq : P ^ 2 ≤ l ^ a := by
  rw [h.NP]; exact Nat.pow_le_pow_right (by have := h.wP; have := h.w8; omega) (by omega)
theorem two_mul_P_le_pow : 2 * P ≤ l ^ a := le_trans (by have := h.wP; have := h.w8; nlinarith) h.sq
theorem L1 : 1 ≤ Real.log (l ^ a : ℕ) := by
  have : (8 : ℝ) ≤ (l ^ a : ℕ) := by exact_mod_cast (by have := h.wP; have := h.w8; have := h.two_mul_P_le_pow; omega : 8 ≤ l ^ a)
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]
theorem logP : Real.log (2 * P) ≤ Real.log (l ^ a : ℕ) :=
  Real.log_le_log (by have : 0 < P := by have := h.wP; have := h.w8; omega
                      positivity) (by exact_mod_cast h.two_mul_P_le_pow)
theorem eight_le_w : (8 : ℝ) ≤ w := by exact_mod_cast h.w8
theorem wT' : (w : ℝ) ≤ T := by exact_mod_cast h.wT
theorem PT' : (P : ℝ) = T * w ^ 3 := by exact_mod_cast h.PT
theorem cast_T_mul_w_le_P : (T : ℝ) * w ≤ P := by
  have := h.eight_le_w; have := h.wT'
  rw [h.PT']; exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) three_ne_zero) (by linarith)
theorem T_le : ((T : ℝ) + 1) * Real.log P ≤ T * w := by
  have := h.eight_le_w; have := h.wT'; have := h.L9; have := h.cast_T_mul_w_le_P
  have a1 : Real.log P ≤ Real.log (2 * P) := Real.log_le_log (by nlinarith) (by nlinarith)
  have a2 : Real.log P ≤ w / 2 := by linarith [h.logP]
  have := mul_le_mul_of_nonneg_left a2 (show 0 ≤ (T : ℝ) + 1 by positivity)
  nlinarith
theorem T_le' : ((T : ℝ) + 1) * Real.log (l ^ a : ℕ) ^ e ≤ P := by
  have := h.eight_le_w; have := h.wT'; have := h.cast_T_mul_w_le_P
  have := mul_le_mul_of_nonneg_left h.Le (show 0 ≤ (T : ℝ) + 1 by positivity)
  nlinarith
theorem m_le : (m : ℝ) ^ 2 ≤ c * P := by
  have := h.eight_le_w; have := h.c_ge
  have e : (P : ℝ) = (m * w) ^ 2 := by exact_mod_cast h.Pm
  have : 1 ≤ c * w * w := by nlinarith
  have := mul_le_mul_of_nonneg_left this (sq_nonneg (m : ℝ))
  rw [e]; linarith
theorem div {d : ℕ} (hd : d ≤ δ) : l ^ a / ϱ ^ d * ϱ ^ d = l ^ a ∧ P ^ 2 ∣ l ^ a / ϱ ^ d := by
  have k : ϱ ^ d * P ^ 2 ∣ l ^ a := by
    rw [h.NP, pow_add]
    exact Nat.mul_dvd_mul_right ((pow_dvd_pow_of_dvd h.ϱ_dvd d).trans (pow_dvd_pow _ hd)) _
  exact ⟨Nat.div_mul_cancel ((dvd_mul_right _ _).trans k), Nat.dvd_div_of_mul_dvd k⟩
theorem count {x : ℕ} (k : (P : ℝ) / 3 ≤ (Nat.sqrt (2 * P) + x + 1 : ℝ) * Real.log (2 * P)) : (T : ℝ) * w ^ 2 ≤ x := by
  have := h.eight_le_w; have := h.wT'
  have s1 : Nat.sqrt (2 * P) ≤ 2 * (m * w) := by
    rw [← Nat.sqrt_eq' (2 * (m * w))]
    exact Nat.sqrt_le_sqrt (by rw [h.Pm]; nlinarith)
  have e : T * w = m ^ 2 := Nat.eq_of_mul_eq_mul_right (show 0 < w ^ 2 by have := h.w8; positivity) (by
    have a := h.PT; rw [h.Pm] at a; nlinarith)
  have s2 : Nat.sqrt (2 * P) ≤ T * w ^ 2 := by
    have := h.wm; have := h.w8
    calc _ ≤ 2 * (m * w) := s1
      _ ≤ m * (m * w) := by gcongr; omega
      _ = _ := by rw [pow_two, ← mul_assoc T, e]; ring
  have s3 : (Nat.sqrt (2 * P) : ℝ) ≤ T * w ^ 2 := by exact_mod_cast s2
  have s4 : Real.log (2 * P) ≤ w / 9 := by linarith [h.logP, h.L9]
  have s5 := k.trans (mul_le_mul_of_nonneg_left s4 (by positivity))
  have s6 : (1 : ℝ) ≤ T * w ^ 2 := by nlinarith
  have s7 : 3 * ((T : ℝ) * w ^ 2) * w ≤ (Nat.sqrt (2 * P) + x + 1 : ℝ) * w := by
    have := h.PT'; nlinarith
  have := le_of_mul_le_mul_right s7 (by linarith)
  linarith
theorem deep {x : ℕ} (hl : 0 < l) (k : x ≤ l ^ ((b + c₀) * ρ)) :
    x * (P * Real.log (l ^ a : ℕ) ^ e) / ((m * w ^ 2 * (l ^ b) ^ ρ : ℕ) : ℝ) ^ 2 ≤ (l ^ (c₀ * ρ) : ℕ) / (w : ℝ) := by
  have := h.eight_le_w
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by have := h.wm; have := h.w8; omega : 0 < m)
  have e1 : (P : ℝ) = (m * w) ^ 2 := by exact_mod_cast h.Pm
  have k' : (x : ℝ) ≤ (l ^ b) ^ ρ * l ^ (c₀ * ρ) := by
    rw [add_mul, pow_add, pow_mul] at k; exact_mod_cast k
  have q1 : (1 : ℝ) ≤ (l ^ b) ^ ρ := one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hl))
  have Le : Real.log (l ^ a : ℕ) ^ e ≤ w := by linarith [h.Le]
  have L0 := pow_nonneg (zero_le_one.trans h.L1) e
  generalize Real.log (l ^ a : ℕ) ^ e = Λ at *
  push_cast
  generalize ((l : ℝ) ^ b) ^ ρ = q at *
  rw [div_le_div_iff₀ (by positivity) (by positivity), e1]
  calc _ ≤ q * l ^ (c₀ * ρ) * ((m * w) ^ 2 * w) * w := by gcongr
    _ = l ^ (c₀ * ρ) * ((m * w ^ 2) ^ 2 * (q * 1)) := by ring
    _ ≤ l ^ (c₀ * ρ) * ((m * w ^ 2) ^ 2 * (q * q)) := by gcongr
    _ = _ := by ring
end Num

end HeightLimitLattices.Sc
