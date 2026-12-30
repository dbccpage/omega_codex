import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
set_option autoImplicit false
open Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l4n

theorem rpow_neg_anti {x y a : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ha : 0 ≤ a) : y ^ (-a) ≤ x ^ (-a) := by
  rw [Real.rpow_neg (by linarith), Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx a) (Real.rpow_le_rpow hx.le hxy ha)

theorem dyadic_real (u q0 A a p M1 x : ℝ) (hu : 1 ≤ u) (hq0 : 0 < q0) (hA : 0 ≤ A) (hp : 0 ≤ p) (ha : p + 1 ≤ a)
    (hM1 : 0 < M1) (hx : 0 ≤ x) (hxu : x ≤ 2 * u * M1) :
    (u * q0) ^ (-a) * (A * x ^ p) ≤ A * 2 ^ p * M1 ^ p * q0 ^ (-a) * u⁻¹ := by
  have hu0 : 0 < u := by linarith
  have h1 : x ^ p ≤ (2 * u * M1) ^ p := Real.rpow_le_rpow hx hxu hp
  rw [Real.mul_rpow (by positivity) hM1.le, Real.mul_rpow (by norm_num) hu0.le] at h1
  rw [Real.mul_rpow hu0.le hq0.le]
  have h2 : u ^ (-a) * u ^ p ≤ u⁻¹ := by
    rw [← Real.rpow_add hu0, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have p1 : 0 ≤ u ^ (-a) := Real.rpow_nonneg hu0.le _
  have p2 : 0 ≤ q0 ^ (-a) := Real.rpow_nonneg hq0.le _
  have p3 : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) _
  have p4 : 0 ≤ M1 ^ p := Real.rpow_nonneg hM1.le _
  have p5 : 0 ≤ u ^ p := Real.rpow_nonneg hu0.le _
  calc u ^ (-a) * q0 ^ (-a) * (A * x ^ p) ≤ u ^ (-a) * q0 ^ (-a) * (A * (2 ^ p * u ^ p * M1 ^ p)) := by
        gcongr
    _ = A * 2 ^ p * M1 ^ p * q0 ^ (-a) * (u ^ (-a) * u ^ p) := by ring
    _ ≤ A * 2 ^ p * M1 ^ p * q0 ^ (-a) * u⁻¹ := by gcongr

theorem dyadic {ι : Type} (Q : ι → ℝ) (Z : Set ι) (b : ι → ℝ≥0∞) (q0 a p A : ℝ) (hq0 : 0 < q0) (hA : 0 ≤ A)
    (hp : 0 ≤ p) (ha : p + 1 ≤ a) (hQ : ∀ t ∈ Z, q0 ≤ Q t) (hb0 : ∀ t ∉ Z, b t = 0)
    (hb : ∀ t ∈ Z, b t ≤ ENNReal.ofReal (Q t ^ (-a)))
    (hcnt : ∀ x ≥ (1 : ℝ), {t | t ∈ Z ∧ Q t ≤ x}.Finite ∧ ({t | t ∈ Z ∧ Q t ≤ x}.ncard : ℝ) ≤ A * x ^ p) :
    ∑' t, b t ≤ ENNReal.ofReal (2 * (A * 2 ^ p * max 1 q0 ^ p * q0 ^ (-a))) := by
  have ha0 : 0 ≤ a := by linarith
  let c : ℕ → ℝ := fun m => ((2 : ℝ) ^ m * q0) ^ (-a)
  let I : ι → ℕ → ℝ≥0∞ := fun t m =>
    if t ∈ Z ∧ (2 : ℝ) ^ m * q0 ≤ Q t ∧ Q t < (2 : ℝ) ^ (m + 1) * q0 then ENNReal.ofReal (c m) else 0
  have step1 : ∀ t, b t ≤ ∑' m, I t m := by
    intro t
    by_cases ht : t ∈ Z
    · have hx : 1 ≤ Q t / q0 := (one_le_div hq0).mpr (hQ t ht)
      obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hx one_lt_two
      have e1 : (2 : ℝ) ^ m * q0 ≤ Q t := (le_div_iff₀ hq0).mp hm1
      have e2 : Q t < (2 : ℝ) ^ (m + 1) * q0 := (div_lt_iff₀ hq0).mp hm2
      refine (hb t ht).trans (le_trans ?_ (ENNReal.le_tsum m))
      simp only [I, ht, e1, e2, and_self, if_true]
      exact ENNReal.ofReal_le_ofReal (rpow_neg_anti (by positivity) e1 ha0)
    · rw [hb0 t ht]; exact bot_le
  have hmaxOnePos : 0 < max 1 q0 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have step3 : ∀ m : ℕ, ∑' t, I t m ≤ ENNReal.ofReal (A * 2 ^ p * max 1 q0 ^ p * q0 ^ (-a) * ((1 : ℝ) / 2) ^ m) := by
    intro m
    set x := max 1 ((2 : ℝ) ^ (m + 1) * q0) with hxdef
    obtain ⟨hfin, hcard⟩ := hcnt x (le_max_left _ _)
    have hsupp : ∀ t ∉ hfin.toFinset, I t m = 0 := by
      intro t ht
      simp only [I]
      split_ifs with h
      · exfalso; exact ht (hfin.mem_toFinset.mpr ⟨h.1, (le_of_lt h.2.2).trans (le_max_right _ _)⟩)
      · rfl
    rw [tsum_eq_sum hsupp]
    have hle : ∑ t ∈ hfin.toFinset, I t m ≤ ∑ _t ∈ hfin.toFinset, ENNReal.ofReal (c m) :=
      Finset.sum_le_sum fun t _ => by simp only [I]; split_ifs <;> simp
    refine hle.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    have hc0 : 0 ≤ c m := Real.rpow_nonneg (by positivity) _
    have hu : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hxu : x ≤ 2 * 2 ^ m * max 1 q0 := by
      rw [hxdef]
      refine max_le ?_ ?_
      · nlinarith [le_max_left 1 q0]
      · rw [pow_succ]; nlinarith [le_max_right 1 q0]
    have key := dyadic_real (2 ^ m) q0 A a p (max 1 q0) x hu hq0 hA hp ha hmaxOnePos
      (le_trans zero_le_one (le_max_left _ _)) hxu
    calc (Set.ncard {t | t ∈ Z ∧ Q t ≤ x} : ℝ) * c m ≤ A * x ^ p * c m := mul_le_mul_of_nonneg_right hcard hc0
      _ = c m * (A * x ^ p) := by ring
      _ ≤ _ := key
      _ = _ := by rw [one_div, inv_pow]
  calc ∑' t, b t ≤ ∑' t, ∑' m, I t m := ENNReal.tsum_le_tsum step1
    _ = ∑' m, ∑' t, I t m := ENNReal.tsum_comm
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (A * 2 ^ p * max 1 q0 ^ p * q0 ^ (-a) * ((1 : ℝ) / 2) ^ m) := ENNReal.tsum_le_tsum step3
    _ = ENNReal.ofReal (2 * (A * 2 ^ p * max 1 q0 ^ p * q0 ^ (-a))) := by
      have hK : 0 ≤ A * 2 ^ p * max 1 q0 ^ p * q0 ^ (-a) := by
        have := Real.rpow_nonneg (le_of_lt hmaxOnePos) p
        have := Real.rpow_nonneg hq0.le (-a)
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) p
        positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
        ((summable_geometric_two).mul_left _), tsum_mul_left, tsum_geometric_two, mul_comm]

end ArtinGaloisProofs.a12_l4n
