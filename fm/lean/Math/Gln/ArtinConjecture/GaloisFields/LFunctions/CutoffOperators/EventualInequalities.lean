import Mathlib
set_option autoImplicit false
open Filter Real
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate

lemma ev_pow_neg (C a : ℝ) (ha : a < 0) : ∀ᶠ T : ℝ in atTop, C * T ^ a ≤ 1 := by
  have h := (tendsto_rpow_neg_atTop (y := -a) (by linarith)).const_mul C
  simp only [neg_neg, mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with T hT
  exact hT

lemma ev_log_pow (C : ℝ) (k : ℕ) (b : ℝ) (hb : 0 < b) : ∀ᶠ T : ℝ in atTop, C * Real.log T ^ k ≤ T ^ b := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hb)
  have h2 := h.bound (c := 1 / (|C| + 1)) (by positivity)
  filter_upwards [h2, eventually_ge_atTop (1 : ℝ)] with T hT hT1
  have hl : 0 ≤ Real.log T := Real.log_nonneg hT1
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl k),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) b)] at hT
  have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hp : 0 ≤ Real.log T ^ k := by positivity
  calc C * Real.log T ^ k ≤ (|C| + 1) * Real.log T ^ k := mul_le_mul_of_nonneg_right hC hp
    _ ≤ (|C| + 1) * (1 / (|C| + 1) * T ^ b) := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = T ^ b := by field_simp

lemma ev_log_ge (y : ℝ) : ∀ᶠ T : ℝ in atTop, y ≤ Real.log T :=
  (Real.tendsto_log_atTop.eventually (eventually_ge_atTop y))

lemma eventually_one_le_floor_log_sq : ∀ᶠ T : ℝ in atTop, 1 ≤ ⌊Real.log T ^ 2⌋₊ := by
  filter_upwards [ev_log_ge 1] with T hT
  apply Nat.le_floor
  push_cast
  nlinarith

lemma eventually_one_le_log_pow (N : ℕ) (hN : 1 ≤ N) : ∀ᶠ T : ℝ in atTop, 1 ≤ Real.log (T ^ N) := by
  filter_upwards [ev_log_ge 1] with T hT
  rw [Real.log_pow]
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

lemma eventually_log_pow_lt_pi_mul_floor_log_sq (N a A1 : ℕ) : ∀ᶠ T : ℝ in atTop,
    3 * ((A1 : ℝ) * Real.log (T ^ N)) + 10 * (a : ℝ) * Real.log (T ^ N) + 10 < π * ⌊Real.log T ^ 2⌋₊ := by
  filter_upwards [ev_log_ge ((3 * A1 + 10 * a) * N + 5)] with T hT
  rw [Real.log_pow]
  set y := Real.log T
  have hy : (5 : ℝ) ≤ y := by
    have : (0 : ℝ) ≤ (3 * A1 + 10 * a) * N := by positivity
    linarith
  have hfl : y ^ 2 - 1 < (⌊y ^ 2⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (y ^ 2); linarith
  have hpi : 3 * ((⌊y ^ 2⌋₊ : ℝ)) ≤ π * ⌊y ^ 2⌋₊ :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
  have key : ((3 * A1 + 10 * a) * N : ℝ) * y ≤ (y - 5) * y := by
    apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

lemma ev_w2 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop, 2 ≤ T ^ (ε / 10) :=
  (tendsto_rpow_atTop (by positivity)).eventually (eventually_ge_atTop 2)

lemma ev_S (N a : ℕ) (Cκ ε : ℝ) (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop,
    max 1 (Cκ * (2 + (3 * a + 4) * Real.log (T ^ N)) * ⌊Real.log T ^ 2⌋₊) ≤ T ^ (ε / 10) := by
  filter_upwards [ev_w2 ε hε, ev_log_ge 1, ev_log_pow (|Cκ| * (2 + (3 * a + 4) * N)) 3 (ε / 10) (by positivity)]
    with T h2 hT h3
  apply max_le (by linarith)
  rw [Real.log_pow]
  set y := Real.log T
  have hfl : (⌊y ^ 2⌋₊ : ℝ) ≤ y ^ 2 := Nat.floor_le (by positivity)
  have hA : 0 ≤ 2 + (3 * a + 4) * (N * y) := by positivity
  calc Cκ * (2 + (3 * a + 4) * (N * y)) * ⌊y ^ 2⌋₊ ≤ |Cκ| * (2 + (3 * a + 4) * (N * y)) * y ^ 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hA) hfl (by positivity) (by positivity)
    _ ≤ |Cκ| * (2 + (3 * a + 4) * N) * y ^ 3 := by
        have e1 : (2 + (3 * a + 4) * (N * y)) * y ^ 2 ≤ (2 + (3 * a + 4) * N) * y ^ 3 := by
          have : (0:ℝ) ≤ (3 * a + 4) * N := by positivity
          have hy3 : y ^ 2 ≤ y ^ 3 := pow_le_pow_right₀ hT (by norm_num)
          nlinarith
        calc |Cκ| * (2 + (3 * a + 4) * (N * y)) * y ^ 2 = |Cκ| * ((2 + (3 * a + 4) * (N * y)) * y ^ 2) := by ring
          _ ≤ |Cκ| * ((2 + (3 * a + 4) * N) * y ^ 3) := mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
          _ = _ := by ring
    _ ≤ T ^ (ε / 10) := h3

lemma rpow_div_ten_pow_two_hundred (T ε : ℝ) (hT : 0 < T) : (T ^ (ε / 10)) ^ 200 = T ^ (20 * ε) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; congr 1; push_cast; ring

lemma ev_h1 (Ksh Csh ε : ℝ) (hε : ε ≤ 1 / 60) : ∀ᶠ T : ℝ in atTop,
    T ^ (1 - (Csh + 3)) * (Ksh * T ^ Csh) * (T ^ (ε / 10)) ^ 200 ≤ 1 ∧
    T * (T ^ (1 - (Csh + 3)) * (Ksh * T ^ Csh)) * (T ^ (ε / 10)) ^ 200 ≤ 1 := by
  filter_upwards [ev_pow_neg Ksh (-2 + 20 * ε) (by linarith), ev_pow_neg Ksh (-1 + 20 * ε) (by linarith),
    eventually_gt_atTop (0 : ℝ)] with T h1 h2 hT
  rw [rpow_div_ten_pow_two_hundred T ε hT]
  constructor
  · calc T ^ (1 - (Csh + 3)) * (Ksh * T ^ Csh) * T ^ (20 * ε) = Ksh * (T ^ (1 - (Csh + 3)) * T ^ Csh * T ^ (20 * ε)) := by ring
      _ = Ksh * T ^ (-2 + 20 * ε) := by rw [← Real.rpow_add hT, ← Real.rpow_add hT]; ring_nf
      _ ≤ 1 := h1
  · calc T * (T ^ (1 - (Csh + 3)) * (Ksh * T ^ Csh)) * T ^ (20 * ε) =
          Ksh * (T ^ (1 : ℝ) * T ^ (1 - (Csh + 3)) * T ^ Csh * T ^ (20 * ε)) := by rw [Real.rpow_one]; ring
      _ = Ksh * T ^ (-1 + 20 * ε) := by rw [← Real.rpow_add hT, ← Real.rpow_add hT, ← Real.rpow_add hT]; ring_nf
      _ ≤ 1 := h2

lemma ev_h3 (N : ℕ) (hN : 10 ≤ N) (ε : ℝ) (hε : ε ≤ 1 / 60) : ∀ᶠ T : ℝ in atTop,
    T ^ 2 / T ^ N * (T ^ (ε / 10)) ^ 200 ≤ 1 ∧ T * (T ^ 2 / T ^ N) * (T ^ (ε / 10)) ^ 200 ≤ 1 := by
  have hN' : (10 : ℝ) ≤ N := by exact_mod_cast hN
  filter_upwards [ev_pow_neg 1 (2 - N + 20 * ε) (by linarith), ev_pow_neg 1 (3 - N + 20 * ε) (by linarith),
    eventually_gt_atTop (0 : ℝ)] with T h1 h2 hT
  rw [rpow_div_ten_pow_two_hundred T ε hT]
  have e2 : T ^ 2 / T ^ N = T ^ ((2 : ℝ) - N) := by
    rw [Real.rpow_sub hT, Real.rpow_natCast, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e2]
  constructor
  · calc T ^ ((2 : ℝ) - N) * T ^ (20 * ε) = 1 * T ^ (2 - N + 20 * ε) := by rw [← Real.rpow_add hT]; ring_nf
      _ ≤ 1 := h1
  · calc T * T ^ ((2 : ℝ) - N) * T ^ (20 * ε) = 1 * (T ^ (1 : ℝ) * T ^ ((2 : ℝ) - N) * T ^ (20 * ε)) := by
          rw [Real.rpow_one]; ring
      _ = 1 * T ^ (3 - N + 20 * ε) := by rw [← Real.rpow_add hT, ← Real.rpow_add hT]; ring_nf
      _ ≤ 1 := h2

lemma card_Icc_ceil_floor_le_add_one (T : ℝ) (hT : 0 ≤ T) : ((Finset.Icc ⌈T⌉ ⌊2 * T⌋).card : ℝ) ≤ T + 1 := by
  rw [Int.card_Icc]
  have h1 : ((⌊2 * T⌋ + 1 - ⌈T⌉).toNat : ℝ) = ((max (⌊2 * T⌋ + 1 - ⌈T⌉) 0 : ℤ) : ℝ) := by
    rw [← Int.toNat_eq_max]; rfl
  rw [h1]
  have a1 : (⌊2 * T⌋ : ℝ) ≤ 2 * T := Int.floor_le _
  have a2 : T ≤ (⌈T⌉ : ℝ) := Int.le_ceil _
  push_cast
  apply max_le <;> linarith

lemma sqrt_card (T : ℝ) (hT : 1 ≤ T) : Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card ≤ 2 * T := by
  have := card_Icc_ceil_floor_le_add_one T (by linarith)
  calc Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card ≤ Real.sqrt ((2 * T) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 2 * T := Real.sqrt_sq (by linarith)

lemma ev_h7 (N : ℕ) (hN : 10 ≤ N) (ε K9 : ℝ) (hε : ε ≤ 1 / 60) : ∀ᶠ T : ℝ in atTop,
    Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * (K9 * (T ^ N) ^ (-((10 : ℕ) : ℝ))) * (T ^ (ε / 10)) ^ 200 ≤ 1 := by
  have hN' : (10 : ℝ) ≤ N := by exact_mod_cast hN
  filter_upwards [ev_pow_neg (2 * |K9|) (1 - 10 * N + 20 * ε) (by linarith), eventually_ge_atTop (1 : ℝ)] with T h1 hT
  have hT0 : 0 < T := by linarith
  rw [rpow_div_ten_pow_two_hundred T ε hT0]
  have e1 : (T ^ N) ^ (-((10 : ℕ) : ℝ)) = T ^ (-(10 * N : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
  rw [e1]
  have hs := sqrt_card T hT
  have hp : 0 ≤ T ^ (-(10 * N : ℝ)) * T ^ (20 * ε) := by positivity
  calc Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * (K9 * T ^ (-(10 * N : ℝ))) * T ^ (20 * ε)
      = Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * K9 * (T ^ (-(10 * N : ℝ)) * T ^ (20 * ε)) := by ring
    _ ≤ (2 * T) * |K9| * (T ^ (-(10 * N : ℝ)) * T ^ (20 * ε)) := by
        apply mul_le_mul_of_nonneg_right _ hp
        calc Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * K9 ≤ Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * |K9| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)
          _ ≤ 2 * T * |K9| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _ = 2 * |K9| * (T ^ (1 : ℝ) * T ^ (-(10 * N : ℝ)) * T ^ (20 * ε)) := by rw [Real.rpow_one]; ring
    _ = 2 * |K9| * T ^ (1 - 10 * N + 20 * ε) := by rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]; ring_nf
    _ ≤ 1 := h1

lemma ev_tau (N : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 60) (A1 : ℕ) (σ Kc Cc : ℝ) (hKc : 0 ≤ Kc) (L : ℕ)
    (hL : 3 * (A1 * N * |σ| + N * |Cc|) + 5 ≤ ε * L) : ∀ᶠ T : ℝ in atTop,
    Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * (2 * (1 + Real.exp (A1 * Real.log (T ^ N) * |σ|) * (Kc * (T ^ N) ^ Cc)) ^ 3) *
      (T ^ (3 * ε) + 1) / (1 + (⌊Real.log T ^ 2⌋₊ * T ^ ε) / ⌊Real.log T ^ 2⌋₊) ^ L * (T ^ (ε / 10)) ^ 200 ≤ 1 ∧
    T * (Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * (2 * (1 + Real.exp (A1 * Real.log (T ^ N) * |σ|) * (Kc * (T ^ N) ^ Cc)) ^ 3) *
      (T ^ (3 * ε) + 1) / (1 + (⌊Real.log T ^ 2⌋₊ * T ^ ε) / ⌊Real.log T ^ 2⌋₊) ^ L) * (T ^ (ε / 10)) ^ 200 ≤ 1 := by
  set q := A1 * N * |σ| + N * |Cc| with hq
  have hq0 : 0 ≤ q := by positivity
  filter_upwards [ev_pow_neg (8 * (1 + Kc) ^ 3) (-1) (by norm_num), eventually_ge_atTop (1 : ℝ), eventually_one_le_floor_log_sq] with T h1 hT hng
  have hT0 : 0 < T := by linarith
  set TAU := Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * (2 * (1 + Real.exp (A1 * Real.log (T ^ N) * |σ|) *
    (Kc * (T ^ N) ^ Cc)) ^ 3) * (T ^ (3 * ε) + 1) / (1 + (⌊Real.log T ^ 2⌋₊ * T ^ ε) / ⌊Real.log T ^ 2⌋₊) ^ L with hTAU
  have hng : (⌊Real.log T ^ 2⌋₊ : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ ⌊Real.log T ^ 2⌋₊ := by exact_mod_cast hng
                                               linarith
  have eden : (1 + (⌊Real.log T ^ 2⌋₊ * T ^ ε) / ⌊Real.log T ^ 2⌋₊) = 1 + T ^ ε := by field_simp
  have hexp : Real.exp (A1 * Real.log (T ^ N) * |σ|) = T ^ (A1 * N * |σ|) := by
    rw [Real.rpow_def_of_pos hT0, Real.log_pow]; congr 1; ring
  have hX : (T ^ N) ^ Cc ≤ T ^ (N * |Cc|) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hbase : 1 + Real.exp (A1 * Real.log (T ^ N) * |σ|) * (Kc * (T ^ N) ^ Cc) ≤ (1 + Kc) * T ^ q := by
    rw [hexp]
    have a1 : 1 ≤ T ^ q := Real.one_le_rpow hT hq0
    have a2 : T ^ (A1 * N * |σ|) * (Kc * (T ^ N) ^ Cc) ≤ Kc * T ^ q := by
      calc T ^ (A1 * N * |σ|) * (Kc * (T ^ N) ^ Cc) ≤ T ^ (A1 * N * |σ|) * (Kc * T ^ (N * |Cc|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hKc) (by positivity)
        _ = Kc * T ^ q := by rw [hq, Real.rpow_add hT0]; ring
    nlinarith
  have hb0 : 0 ≤ 1 + Real.exp (A1 * Real.log (T ^ N) * |σ|) * (Kc * (T ^ N) ^ Cc) := by positivity
  have hcube : (1 + Real.exp (A1 * Real.log (T ^ N) * |σ|) * (Kc * (T ^ N) ^ Cc)) ^ 3 ≤ (1 + Kc) ^ 3 * T ^ (3 * q) := by
    calc _ ≤ ((1 + Kc) * T ^ q) ^ 3 := pow_le_pow_left₀ hb0 hbase 3
      _ = (1 + Kc) ^ 3 * T ^ (3 * q) := by
          rw [mul_pow, ← Real.rpow_natCast (T ^ q), ← Real.rpow_mul hT0.le]; push_cast; ring_nf
  have h3e : T ^ (3 * ε) + 1 ≤ 2 * T := by
    have : T ^ (3 * ε) ≤ T := by
      calc T ^ (3 * ε) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
        _ = T := Real.rpow_one T
    linarith
  have hden : T ^ (ε * L) ≤ (1 + T ^ ε) ^ L := by
    rw [Real.rpow_mul hT0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by linarith) L
  have hs := sqrt_card T hT
  have hTAU' : TAU ≤ 8 * (1 + Kc) ^ 3 * T ^ (3 * q + 2) / T ^ (ε * L) := by
    rw [hTAU, eden]
    have hnum : Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * (2 * (1 + Real.exp (A1 * Real.log (T ^ N) * |σ|) *
        (Kc * (T ^ N) ^ Cc)) ^ 3) * (T ^ (3 * ε) + 1) ≤ (2 * T) * (2 * ((1 + Kc) ^ 3 * T ^ (3 * q))) * (2 * T) := by
      apply mul_le_mul (mul_le_mul hs (mul_le_mul_of_nonneg_left hcube (by norm_num)) (by positivity) (by positivity))
        h3e (by positivity) (by positivity)
    have e : (2 * T) * (2 * ((1 + Kc) ^ 3 * T ^ (3 * q))) * (2 * T) = 8 * (1 + Kc) ^ 3 * T ^ (3 * q + 2) := by
      rw [Real.rpow_add hT0, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [e] at hnum
    calc _ ≤ 8 * (1 + Kc) ^ 3 * T ^ (3 * q + 2) / (1 + T ^ ε) ^ L := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hfin : T * TAU * (T ^ (ε / 10)) ^ 200 ≤ 1 := by
    rw [rpow_div_ten_pow_two_hundred T ε hT0]
    have htauNonneg : 0 ≤ TAU := by rw [hTAU]; positivity
    calc T * TAU * T ^ (20 * ε) ≤ T * (8 * (1 + Kc) ^ 3 * T ^ (3 * q + 2) / T ^ (ε * L)) * T ^ (20 * ε) := by
          gcongr
      _ = 8 * (1 + Kc) ^ 3 * T ^ ((1 : ℝ) + (3 * q + 2) - ε * L + 20 * ε) := by
          have e : T ^ ((1 : ℝ) + (3 * q + 2) - ε * L + 20 * ε) = T * T ^ (3 * q + 2) / T ^ (ε * L) * T ^ (20 * ε) := by
            rw [Real.rpow_add hT0, Real.rpow_sub hT0, Real.rpow_add hT0, Real.rpow_one]
          rw [e]; ring
      _ ≤ 8 * (1 + Kc) ^ 3 * T ^ (-1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (by linarith)) (by positivity)
      _ ≤ 1 := h1
  refine ⟨le_trans ?_ hfin, hfin⟩
  have : 0 ≤ TAU * (T ^ (ε / 10)) ^ 200 := by rw [hTAU]; positivity
  nlinarith

end ArtinGaloisProofs.CutoffOperatorEstimate
