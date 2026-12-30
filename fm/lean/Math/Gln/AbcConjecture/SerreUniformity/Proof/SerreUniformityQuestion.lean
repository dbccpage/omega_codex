import Gln.GaussianModel.AbcAndZeta.Vojta.Abc.SlopeTwo
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Uniformity
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open SerreUniformityQuestion GaloisImages SerreUniformityTheory NumberField Module Real

namespace Published.SerreUniformityQuestion

theorem abcBound {a : ℕ} (ha : 133 ≤ a) : AbcBound (2 ^ 2 ^ a) := by
  intro F _ _ x hx₀ hx₁
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, a = e + 1 := ⟨a - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 60 := ⟨_, rfl⟩
  have abc := hs ▸ Abc.absLogHeight₁_le_slope_two 0 le_rfl hx₀ hx₁
  set d := finrank ℚ F
  set E : ℝ := 2 ^ 2 ^ e
  have le_E {k : ℕ} (hk : k ≤ 2 ^ 132) : (2 : ℝ) ^ k ≤ E :=
    pow_le_pow_right₀ one_le_two (hk.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have log_le : (1 + log d) ^ 2 ^ s ≤ E * √d :=
    calc _ ≤ (1 + 2 * 2 ^ s : ℝ) ^ 2 ^ s * √d := by
          have exponent_eq : (2 * 2 ^ s : ℝ)⁻¹ * (2 ^ s : ℕ) = 1 / 2 := by push_cast; field
          simpa only [inv_inv, exponent_eq, sqrt_eq_rpow] using one_add_log_pow_le_rpow (x := d)
            (ε := (2 * 2 ^ s)⁻¹) (Nat.one_le_cast.2 finrank_pos) (by positivity) (2 ^ s)
      _ ≤ (2 ^ (2 + s) : ℝ) ^ 2 ^ s * √d := by
          grw [show (1 + 2 * 2 ^ s : ℝ) ≤ 2 ^ (2 + s) by norm_num [hs]]
      _ ≤ E * √d := by grw [← pow_mul, le_E (by norm_num [hs])]
  calc absLogHeight₁ x ≤ 3 * (logRadical x + logRootDiscr F) + E * (1 + log d) ^ 2 ^ s := by
        grw [abc, le_E (k := (4096 * (0 + 1)) ^ 11) (by norm_num)]
        norm_num
    _ ≤ 3 * (logRadical x + logRootDiscr F) + E * (E * √d) := by grw [log_le]
    _ = 3 * (logRadical x + logRootDiscr F) + 2 ^ 2 ^ (e + 1) * √d := by ring

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ}

theorem hasLargeImage [W.IsElliptic] (hW : WithoutComplexMultiplication W) {b : ℕ} (hb : 141 ≤ b)
    (hp : p.Prime) (hlt : 2 ^ 2 ^ b * finrank ℚ F ^ 4 < p) : HasLargeImage W p := by
  have := Fact.mk hp
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, b = a + 8 := ⟨b - 8, by omega⟩
  have large : exp (2 ^ 104) ≤ 2 ^ 2 ^ a := by
    rw [← le_log_iff_exp_le (by positivity), log_pow, Nat.cast_pow, Nat.cast_ofNat]
    grw [← pow_le_pow_right₀ one_le_two (show 105 ≤ a by omega), ← log_two_gt_d9]
    norm_num
  have le_p : ((2 : ℝ) ^ 2 ^ a) ^ 256 * finrank ℚ F ^ 4 ≤ p := by
    rw [← pow_mul, show 256 = 2 ^ 8 by rfl, ← pow_add]
    exact_mod_cast hlt.le
  exact hasLargeImage_of_abcBound hW (abcBound (by omega)) large le_p

theorem largeImageAbove {b : ℕ} (hb : 141 ≤ b) : LargeImageAbove (2 ^ 2 ^ b) := by
  intro F _ _ W _ hW p hp hlt
  obtain ⟨e, ⟨injective, range⟩, action⟩ := hasLargeImage hW hb hp hlt
  exact ⟨⟨e, injective, range, fun s ↦ action s.toGL (.inl s.2)⟩,
    fun unramified ↦ ⟨e, injective, range, fun g ↦ action g (.inr unramified)⟩⟩

theorem hasLargeImage_of_four_mul_finrank_lt (hΔ : W.Δ ≠ 0) (hW : WithoutComplexMultiplication W)
    {c : ℕ} (hc : 141 < c) (degree_lt : 4 * finrank ℚ F < c) (hp : p.Prime) (hlt : 2 ^ 2 ^ c < p) :
    HasLargeImage W p := by
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, c = b + 1 := ⟨c - 1, by omega⟩
  refine hasLargeImage hW (b := b) (by omega) hp ?_
  calc 2 ^ 2 ^ b * finrank ℚ F ^ 4 ≤ 2 ^ 2 ^ b * (2 ^ finrank ℚ F) ^ 4 := by
        grw [← Nat.lt_two_pow_self (n := finrank ℚ F)]
    _ = 2 ^ (2 ^ b + 4 * finrank ℚ F) := by ring
    _ ≤ 2 ^ 2 ^ (b + 1) := Nat.pow_le_pow_right two_pos (by grind [b.lt_two_pow_self])
    _ < p := hlt

theorem strongUniformity : StrongUniformity := by
  intro F _ _ W p hΔ hW hp hlt
  have degree_pos : 0 < finrank ℚ F := finrank_pos
  have lt := (360 * finrank ℚ F ^ 2 + 13).lt_two_pow_self
  exact hasLargeImage_of_four_mul_finrank_lt hΔ hW (by nlinarith) (by nlinarith) hp hlt

theorem serreUniformity : SerreUniformity := by
  intro F _ _ W p hΔ hW hp hlt unramified
  have degree_pos : 0 < finrank ℚ F := finrank_pos
  have degree_lt : finrank ℚ F < 2 ^ finrank ℚ F := Nat.lt_two_pow_self
  have threshold_lt : 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) < p :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt
  obtain ⟨e, basis, action⟩ :=
    hasLargeImage_of_four_mul_finrank_lt hΔ hW (by omega) (by omega) hp threshold_lt
  exact ⟨e, basis, fun g ↦ action g (.inr unramified)⟩

theorem serreUniformityRatAbove {b : ℕ} (hb : 141 < b) : SerreUniformityRatAbove (2 ^ 2 ^ b) := by
  intro W p hΔ hW hp hlt
  obtain ⟨e, basis, action⟩ :=
    hasLargeImage_of_four_mul_finrank_lt hΔ hW hb (by rw [finrank_self]; omega) hp hlt
  exact ⟨e, basis, fun g ↦ action g (.inr (by rw [discr_rat]; exact_mod_cast hp.not_dvd_one))⟩

theorem _root_.SerreUniformityQuestion.statement : SerreUniformityQuestion.Statement :=
  ⟨largeImageAbove (by norm_num), strongUniformity, serreUniformity,
    serreUniformityRatAbove (by norm_num)⟩

end Published.SerreUniformityQuestion
