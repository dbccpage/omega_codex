import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.GeometricData

namespace PadicSections

open PadicSections.B

theorem matrixLogNeZero_holds : PadicSections.Y.MatrixLogNeZero := by
  intro q _ h A N hA hexp hN
  apply hA
  subst hN
  have hE : PadicComplexMatrixExp ((0 : Matrix (Fin h) (Fin h) ℚ_[q]).map (algebraMap ℚ_[q] ℂ_[q])) = 1 := by
    unfold PadicComplexMatrixExp
    rw [Matrix.map_zero _ (map_zero _)]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [zero_pow hk]
  rw [hE] at hexp
  have hinj : Function.Injective (PadicIntToPadicComplex₇ (q := q)) := by
    intro x y hxy
    unfold PadicIntToPadicComplex₇ at hxy
    simp only [RingHom.coe_comp, Function.comp_apply] at hxy
    exact Subtype.ext ((algebraMap ℚ_[q] ℂ_[q]).injective hxy)
  ext i j
  have hij := congrFun (congrFun hexp i) j
  rw [Matrix.map_apply] at hij
  apply hinj
  rw [hij]
  by_cases hij' : i = j
  · subst hij'
    simp
  · simp [Matrix.one_apply_ne hij']

theorem dependentOfMemSpanPair_holds : PadicSections.Y.DependentOfMemSpanPair := by
  intro q _ h x a b hx hli
  have h2 := (linearIndependent_finCons.mp hli).2
  have hr : Set.range ![a, b] = {a, b} := by
    ext y
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hy | hy) <;> simp [← hy]
    · rintro (hy | hy) <;> simp [hy]
  rw [hr] at h2
  exact h2 hx

theorem existsInvPowLeDiv_holds : PadicSections.Y.ExistsInvPowLeDiv := by
  intro q hq ε hε
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hq1)
  refine ⟨n + 1, by omega, ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hn.le (inv_nonneg.mpr (by positivity))

theorem invLtExpRadius_holds : PadicSections.Y.InvLtExpRadius := by
  intro q hq x hx
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlt : (-1 : ℝ) < -(1 : ℝ) / ((q : ℝ) - 1) := by
    rw [neg_div, neg_lt_neg_iff, div_lt_one (by linarith)]
    linarith
  calc x ≤ 1 / q := hx
    _ = (q : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt hq1 hlt

theorem thirtyFiveLeGenusProduct_holds : PadicSections.Y.ThirtyFiveLeGenusProduct := by
  intro q l g hq hl hg
  have h27 : 27 ≤ q ^ 3 := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
  have hl' : 27 ≤ l - 1 := by omega
  have hg' : 3 ≤ g - 1 := by omega
  calc 35 ≤ 27 * 3 := by norm_num
    _ ≤ (l - 1) * (g - 1) := Nat.mul_le_mul hl' hg'

theorem thirtyFive_le_pred_mul_pred : ∀ l g : ℕ, 37 ≤ l → 2 ≤ g → 35 ≤ (l - 1) * (g - 1) := by
  intro l g hl hg
  have hl' : 36 ≤ l - 1 := by omega
  have hg' : 1 ≤ g - 1 := by omega
  calc 35 ≤ 36 * 1 := by norm_num
    _ ≤ (l - 1) * (g - 1) := Nat.mul_le_mul hl' hg'

end PadicSections
