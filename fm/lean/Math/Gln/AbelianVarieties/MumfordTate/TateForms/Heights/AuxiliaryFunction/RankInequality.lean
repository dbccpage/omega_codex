import Mathlib

namespace MumfordTateTateForms

theorem CRank_num {c K L : ℝ} {n ν : ℕ} (hc : 0 < c) (hc1 : c ≤ 1) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hn : 1 ≤ n) (hν2 : 2 ≤ ν) (hν : 4 / c * (20 * K * n + 2 * n ^ 2 * L + 1) ≤ ν) :
    2 * K ≤ (ν : ℝ) ^ 3 ∧ 2 ≤ ((ν : ℝ) ^ 3 - K) * √c ∧
    (ν : ℝ) ^ 3 * √(1 - c) + K ≤ (1 - c / 4) * ((ν : ℝ) ^ 3 - K) ∧
    (ν : ℝ) ^ 3 + 1 ≤ (ν : ℝ) ^ 4 ∧ (n : ℝ) ^ 2 * ν * L ≤ (ν : ℝ) ^ 4 ∧
    Real.exp (2 * n ^ 2 * ν * L) * (((ν : ℝ) ^ 3 * √(1 - c) + K) *
      ((ν : ℝ) ^ 3 + K) ^ (ν * (n * 5) - 1)) ^ (ν ^ 2) ≤
      1 / 2 * (((ν : ℝ) ^ 3 - K) ^ (ν * (n * 5))) ^ (ν ^ 2) := by
  have hS : 1 ≤ ν * (n * 5) := Nat.mul_pos (by omega) (by omega)
  have hScast : ((ν * (n * 5) : ℕ) : ℝ) = (ν : ℝ) * (n * 5) := by push_cast; ring
  have hDcast : ((ν ^ 2 : ℕ) : ℝ) = (ν : ℝ) ^ 2 := by push_cast; ring
  set S := ν * (n * 5) with hSdef
  set D := ν ^ 2 with hDdef
  set x : ℝ := (ν : ℝ) with hx
  have hx2 : (2 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hν2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hKn : K * 1 ≤ K * n := mul_le_mul_of_nonneg_left hn1 hK
  have hL0 : 0 ≤ 2 * (n : ℝ) ^ 2 * L := by positivity
  have h1 : 4 * (20 * K * n + 2 * n ^ 2 * L + 1) ≤ c * x := by
    have e1 : c * (4 / c * (20 * K * n + 2 * n ^ 2 * L + 1)) = 4 * (20 * K * n + 2 * n ^ 2 * L + 1) := by
      field_simp
    have := mul_le_mul_of_nonneg_left hν hc.le
    linarith
  have hcx : c * x ≤ 1 * x := mul_le_mul_of_nonneg_right hc1 (by linarith)
  set M : ℝ := x ^ 3 with hM
  have hxM : x ≤ M := by
    have h4 : 1 * x ≤ x ^ 2 * x := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    rw [hM]; linarith [show x ^ 3 = x ^ 2 * x by ring]
  have hMpos : 0 < M := by linarith
  have hK80 : 80 * K ≤ c * x := by linarith
  have hMc : 8 * K ≤ M * c := by
    have := mul_le_mul_of_nonneg_right hxM hc.le
    linarith
  have i1 : 2 * K ≤ M := by linarith
  have hu : M / 2 ≤ M - K := by linarith
  have hupos : 0 < M - K := by linarith
  have hsc : c ≤ √c := by
    have h := Real.sqrt_le_sqrt hc1
    rw [Real.sqrt_one] at h
    nlinarith [Real.sq_sqrt hc.le, Real.sqrt_nonneg c]
  have i2 : 2 ≤ (M - K) * √c := by
    have h2 : 2 ≤ (M - K) * c := by
      have := mul_le_mul_of_nonneg_right (hu.trans' (show x / 2 ≤ M / 2 by linarith)) hc.le
      linarith
    have := mul_le_mul_of_nonneg_left hsc hupos.le
    linarith
  have hs1 : √(1 - c) ≤ 1 - c / 2 := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  have i3 : M * √(1 - c) + K ≤ (1 - c / 4) * (M - K) := by
    have : M * √(1 - c) ≤ M * (1 - c / 2) := mul_le_mul_of_nonneg_left hs1 hMpos.le
    have hcK : 0 ≤ c * K := by positivity
    linarith
  have i4 : M + 1 ≤ x ^ 4 := by
    have e : x ^ 4 = x * M := by rw [hM]; ring
    have := mul_le_mul_of_nonneg_right hx2 hMpos.le
    rw [e]; linarith
  have i5 : (n : ℝ) ^ 2 * x * L ≤ x ^ 4 := by
    have h8 : (n : ℝ) ^ 2 * L ≤ x := by linarith
    have e : x ^ 4 = x * M := by rw [hM]; ring
    have e2 : (n : ℝ) ^ 2 * x * L = x * ((n : ℝ) ^ 2 * L) := by ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left (h8.trans hxM) (by linarith)
  refine ⟨i1, i2, i3, i4, i5, ?_⟩
  set u := M - K with hudef
  have a1 : M * √(1 - c) + K ≤ Real.exp (-(c / 4)) * u := by
    have := Real.add_one_le_exp (-(c / 4))
    exact i3.trans (mul_le_mul_of_nonneg_right (by linarith) hupos.le)
  have a2 : M + K ≤ u * Real.exp (4 * K / M) := by
    have hle : 2 * K / u ≤ 4 * K / M := by
      rw [div_le_div_iff₀ hupos hMpos]
      have := mul_le_mul_of_nonneg_left hu (show 0 ≤ 4 * K by linarith)
      linarith
    have he := (Real.add_one_le_exp (2 * K / u)).trans (Real.exp_le_exp.mpr hle)
    have : M + K = u * (2 * K / u + 1) := by field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left he hupos.le
  have hMK : 0 ≤ M + K := by linarith
  have hb0 : 0 ≤ M * √(1 - c) + K := by positivity
  have a3 : (M * √(1 - c) + K) * (M + K) ^ (S - 1) ≤
      Real.exp (-(c / 4) + S * (4 * K / M)) * u ^ S := by
    have hp : (M + K) ^ (S - 1) ≤ (u * Real.exp (4 * K / M)) ^ (S - 1) :=
      pow_le_pow_left₀ hMK a2 _
    have hE : Real.exp (4 * K / M) ^ (S - 1) ≤ Real.exp (4 * K / M) ^ S :=
      pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (Nat.sub_le _ _)
    calc (M * √(1 - c) + K) * (M + K) ^ (S - 1)
        ≤ (Real.exp (-(c / 4)) * u) * (u * Real.exp (4 * K / M)) ^ (S - 1) :=
          mul_le_mul a1 hp (pow_nonneg hMK _) (by positivity)
      _ = Real.exp (-(c / 4)) * Real.exp (4 * K / M) ^ (S - 1) * (u * u ^ (S - 1)) := by ring
      _ = Real.exp (-(c / 4)) * Real.exp (4 * K / M) ^ (S - 1) * u ^ S := by
          rw [← pow_succ', Nat.sub_add_cancel hS]
      _ ≤ Real.exp (-(c / 4)) * Real.exp (4 * K / M) ^ S * u ^ S := by gcongr
      _ = Real.exp (-(c / 4) + S * (4 * K / M)) * u ^ S := by
          rw [Real.exp_add, Real.exp_nat_mul]
  have a4 : ((M * √(1 - c) + K) * (M + K) ^ (S - 1)) ^ D ≤
      Real.exp (D * (-(c / 4) + S * (4 * K / M))) * (u ^ S) ^ D := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) a3 _
  have hexp : (D : ℝ) * (-(c / 4) + S * (4 * K / M)) = -(c * x ^ 2 / 4) + 20 * K * n := by
    rw [hDcast, hScast, hM]
    field_simp
    ring
  rw [hexp] at a4
  have hexp2 : 2 * (n : ℝ) ^ 2 * x * L + (-(c * x ^ 2 / 4) + 20 * K * n) ≤ -1 := by
    have k1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ x by linarith)
    have k2 : 20 * K * n * 1 ≤ 20 * K * n * x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hhalf : Real.exp (-1) ≤ 1 / 2 := by
    have h2 := Real.add_one_le_exp 1
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  calc Real.exp (2 * n ^ 2 * x * L) * ((M * √(1 - c) + K) * (M + K) ^ (S - 1)) ^ D
      ≤ Real.exp (2 * n ^ 2 * x * L) *
          (Real.exp (-(c * x ^ 2 / 4) + 20 * K * n) * (u ^ S) ^ D) :=
        mul_le_mul_of_nonneg_left a4 (Real.exp_pos _).le
    _ = Real.exp (2 * n ^ 2 * x * L + (-(c * x ^ 2 / 4) + 20 * K * n)) * (u ^ S) ^ D := by
        rw [Real.exp_add (2 * n ^ 2 * x * L)]; ring
    _ ≤ Real.exp (-1) * (u ^ S) ^ D :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp2) (by positivity)
    _ ≤ 1 / 2 * (u ^ S) ^ D := mul_le_mul_of_nonneg_right hhalf (by positivity)

end MumfordTateTateForms
