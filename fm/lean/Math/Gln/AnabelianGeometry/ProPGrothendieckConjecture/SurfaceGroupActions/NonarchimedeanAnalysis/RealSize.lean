import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {g : Γ}
def valueGroupRealLog (g a : Γ) : ℝ := sSup {q | ∃ (m : ℤ) (n : ℕ), 0 < n ∧ a ^ n ≤ g ^ m ∧ q = m / n}
def boundedByPowers (g a : Γ) : Prop := (∃ n : ℕ, g ^ n ≤ a) ∧ ∃ n : ℕ, g ^ n * a ≤ 1

theorem div_le_div_of_pow_le_zpow_of_zpow_le_pow (g0 : g ≠ 0) (g1 : g < 1) {a : Γ} {m m' : ℤ} {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') (h : a ^ n ≤ g ^ m) (h' : g ^ m' ≤ a ^ n') :
    (m : ℝ) / n ≤ m' / n' := by
  have h1 : g ^ (m' * n) ≤ g ^ (m * n') := by
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    calc (g ^ m') ^ n ≤ (a ^ n') ^ n := pow_le_pow_left₀ zero_le h' n
      _ = (a ^ n) ^ n' := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := pow_le_pow_left₀ zero_le h n'
  rw [zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 g0) g1] at h1
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hn')]
  exact_mod_cast h1

theorem exists_le_zpow_of_boundedByPowers (g0 : g ≠ 0) {a : Γ} (ha : boundedByPowers g a) : ∃ m : ℤ, a ≤ g ^ m := by
  obtain ⟨n, hn⟩ := ha.2
  refine ⟨-n, ?_⟩
  rw [zpow_neg, zpow_natCast, ← mul_one (g ^ n)⁻¹, le_inv_mul_iff₀ (zero_lt_iff.2 (pow_ne_zero _ g0))]
  exact hn

theorem div_le_valueGroupRealLog (g0 : g ≠ 0) (g1 : g < 1) {a : Γ} (ha : boundedByPowers g a) {m : ℤ} {n : ℕ} (hn : 0 < n) (h : a ^ n ≤ g ^ m) : (m : ℝ) / n ≤ valueGroupRealLog g a := by
  obtain ⟨k, hk⟩ := ha.1
  refine le_csSup ⟨((k : ℤ) : ℝ) / (1 : ℕ), ?_⟩ ⟨m, n, hn, h, rfl⟩
  rintro _ ⟨m, n, hn, h, rfl⟩
  exact div_le_div_of_pow_le_zpow_of_zpow_le_pow g0 g1 hn one_pos h (by simpa using hk)

theorem valueGroupRealLog_le_div (g0 : g ≠ 0) (g1 : g < 1) {a : Γ} (ha : boundedByPowers g a) {m : ℤ} {n : ℕ} (hn : 0 < n) (h : g ^ m ≤ a ^ n) : valueGroupRealLog g a ≤ (m : ℝ) / n := by
  obtain ⟨k, hk⟩ := exists_le_zpow_of_boundedByPowers g0 ha
  refine csSup_le ⟨_, k, 1, one_pos, by simpa using hk, rfl⟩ ?_
  rintro _ ⟨m', n', hn', h', rfl⟩
  exact div_le_div_of_pow_le_zpow_of_zpow_le_pow g0 g1 hn' hn h' h

theorem exists_pow_le_zpow_and_zpow_succ_le (g0 : g ≠ 0) (g1 : g < 1) {a : Γ} (ha : boundedByPowers g a) (n : ℕ) : ∃ m : ℤ, a ^ n ≤ g ^ m ∧ g ^ (m + 1) ≤ a ^ n := by
  obtain ⟨k, hk⟩ := exists_le_zpow_of_boundedByPowers g0 ha
  obtain ⟨j, hj⟩ := ha.1
  obtain ⟨m, hm, hm'⟩ := Int.exists_greatest_of_bdd (P := fun m => a ^ n ≤ g ^ m) ⟨j * n, fun z hz => by
    rw [← zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 g0) g1, zpow_mul, zpow_natCast, zpow_natCast]
    exact (pow_le_pow_left₀ zero_le hj n).trans hz⟩ ⟨k * n, by
    rw [zpow_mul, zpow_natCast]; exact pow_le_pow_left₀ zero_le hk n⟩
  refine ⟨m, hm, le_of_not_ge fun h => ?_⟩
  have := hm' _ h
  omega

theorem boundedByPowers_mul {a b : Γ} (ha : boundedByPowers g a) (hb : boundedByPowers g b) : boundedByPowers g (a * b) := by
  obtain ⟨⟨n, hn⟩, m, hm⟩ := ha
  obtain ⟨⟨n', hn'⟩, m', hm'⟩ := hb
  refine ⟨⟨n + n', by rw [pow_add]; exact mul_le_mul' hn hn'⟩, m + m', ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_one' hm hm'

theorem valueGroupRealLog_mul (g0 : g ≠ 0) (g1 : g < 1) {a b : Γ} (ha : boundedByPowers g a) (hb : boundedByPowers g b) : valueGroupRealLog g (a * b) = valueGroupRealLog g a + valueGroupRealLog g b := by
  have key : ∀ n : ℕ, |valueGroupRealLog g (a * b) - (valueGroupRealLog g a + valueGroupRealLog g b)| ≤ 2 * (1 / ((n : ℝ) + 1)) := fun n => by
    obtain ⟨m, h1, h2⟩ := exists_pow_le_zpow_and_zpow_succ_le g0 g1 ha (n + 1)
    obtain ⟨k, h3, h4⟩ := exists_pow_le_zpow_and_zpow_succ_le g0 g1 hb (n + 1)
    have e1 := div_le_valueGroupRealLog g0 g1 ha n.succ_pos h1
    have e2 := valueGroupRealLog_le_div g0 g1 ha n.succ_pos h2
    have e3 := div_le_valueGroupRealLog g0 g1 hb n.succ_pos h3
    have e4 := valueGroupRealLog_le_div g0 g1 hb n.succ_pos h4
    have e5 := div_le_valueGroupRealLog g0 g1 (boundedByPowers_mul ha hb) n.succ_pos (m := m + k) (by rw [mul_pow, zpow_add₀ g0]; exact mul_le_mul' h1 h3)
    have e6 := valueGroupRealLog_le_div g0 g1 (boundedByPowers_mul ha hb) n.succ_pos (m := (m + 1) + (k + 1)) (by rw [mul_pow, zpow_add₀ g0]; exact mul_le_mul' h2 h4)
    push_cast at e1 e2 e3 e4 e5 e6
    simp only [add_div] at e1 e2 e3 e4 e5 e6
    rw [abs_le]
    constructor <;> linarith
  have := ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2) key
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at this
  exact this

theorem valueGroupRealLog_anti (g0 : g ≠ 0) (g1 : g < 1) {a b : Γ} (ha : boundedByPowers g a) (hb : boundedByPowers g b) (h : a ≤ b) : valueGroupRealLog g b ≤ valueGroupRealLog g a := by
  obtain ⟨k, hk⟩ := exists_le_zpow_of_boundedByPowers g0 hb
  refine csSup_le ⟨_, k, 1, one_pos, by simpa using hk, rfl⟩ ?_
  rintro _ ⟨m', n', hn', h', rfl⟩
  exact div_le_valueGroupRealLog g0 g1 ha hn' ((pow_le_pow_left₀ zero_le h _).trans h')

theorem valueGroupRealLog_pow (g0 : g ≠ 0) (g1 : g < 1) (k : ℕ) : valueGroupRealLog g (g ^ k) = k := by
  have h : boundedByPowers g (g ^ k) := ⟨⟨k, le_rfl⟩, 0, by simpa using pow_le_one' g1.le k⟩
  have e1 := div_le_valueGroupRealLog g0 g1 h one_pos (m := k) (by simp)
  have e2 := valueGroupRealLog_le_div g0 g1 h one_pos (m := k) (by simp)
  simp at e1 e2
  linarith

theorem exists_real_multiplicative_monotone_size (g0 : g ≠ 0) (g1 : g < 1) {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) : ∃ N : Γ → ℝ, (∀ a, 0 ≤ N a) ∧ N 1 = 1 ∧ N g = ρ ∧ (∀ a, N a ≠ 0 → ∃ n : ℕ, g ^ n ≤ a) ∧
    ∀ a b, (∃ n : ℕ, g ^ n * a ≤ 1) → (∃ n : ℕ, g ^ n * b ≤ 1) → N (a * b) = N a * N b ∧ (a ≤ b → N a ≤ N b) := by
  have key : ∀ a b : Γ, (∃ n : ℕ, g ^ n * b ≤ 1) → (∃ n : ℕ, g ^ n ≤ a * b) → ∃ n : ℕ, g ^ n ≤ a := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    calc g ^ (m + n) = g ^ m * g ^ n := pow_add _ _ _
      _ ≤ g ^ m * (a * b) := mul_le_mul' le_rfl hn
      _ = a * (g ^ m * b) := by ac_rfl
      _ ≤ a * 1 := mul_le_mul' le_rfl hm
      _ = a := mul_one a
  refine ⟨fun a => if ∃ n : ℕ, g ^ n ≤ a then ρ ^ valueGroupRealLog g a else 0, fun a => ?_, ?_, ?_, fun a h => ?_, fun a b ha hb => ⟨?_, fun h => ?_⟩⟩
  · dsimp only; split_ifs
    · positivity
    · rfl
  · have := valueGroupRealLog_pow g0 g1 0
    rw [pow_zero] at this
    dsimp only; rw [if_pos ⟨0, by simp⟩, this]; simp
  · have := valueGroupRealLog_pow g0 g1 1
    rw [pow_one] at this
    dsimp only; rw [if_pos ⟨1, by simp⟩, this]; simp
  · by_contra hn
    exact h (if_neg hn)
  · dsimp only
    by_cases h1 : ∃ n : ℕ, g ^ n ≤ a
    · by_cases h2 : ∃ n : ℕ, g ^ n ≤ b
      · rw [if_pos h1, if_pos h2, if_pos (boundedByPowers_mul ⟨h1, ha⟩ ⟨h2, hb⟩).1, valueGroupRealLog_mul g0 g1 ⟨h1, ha⟩ ⟨h2, hb⟩, Real.rpow_add r0]
      · rw [if_neg h2, if_neg fun h => h2 (key b a ha (by rwa [mul_comm])), mul_zero]
    · rw [if_neg h1, if_neg fun h => h1 (key a b hb h), zero_mul]
  · dsimp only
    by_cases h1 : ∃ n : ℕ, g ^ n ≤ a
    · have h2 : ∃ n : ℕ, g ^ n ≤ b := h1.imp fun n hn => hn.trans h
      rw [if_pos h1, if_pos h2]
      exact Real.rpow_le_rpow_of_exponent_ge r0 r1.le (valueGroupRealLog_anti g0 g1 ⟨h1, ha⟩ ⟨h2, hb⟩ h)
    · rw [if_neg h1]; split_ifs
      · positivity
      · rfl
end
end ProPGrothendieck.SurfaceActionLimitTower.A
