import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplittingStatement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

noncomputable section

variable {K : Type*} [NormedField K]

theorem descent_ratio_pos_and_lt_one {p m : ℕ} {ε' : K} (hp : 1 ≤ p) (hm : 0 < m)
    (hε1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖ε'‖) (hε2 : ‖ε'‖ < 1) :
    0 < ‖ε'‖ ^ ((1 : ℝ) / (2 * m)) ∧ ‖ε'‖ ^ ((1 : ℝ) / (2 * m)) < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hε0 : 0 < ‖ε'‖ := lt_of_lt_of_le (Real.rpow_pos_of_pos hp0 _) hε1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  exact ⟨Real.rpow_pos_of_pos hε0 _, Real.rpow_lt_one hε0.le hε2 (by positivity)⟩

theorem normRootRadius_eq_rpow_mul_rpow {m : ℕ} (hm : 0 < m) (ε' : K) :
    AbsoluteGrothendieck.normRootRadius ε' m = ‖ε'‖ ^ ((1 : ℝ) / (2 * m)) * ‖ε'‖ ^ ((1 : ℝ) / (2 * m)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rcases (norm_nonneg ε').eq_or_lt with h0 | h0
  · rw [AbsoluteGrothendieck.normRootRadius, ← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
  · rw [AbsoluteGrothendieck.normRootRadius, ← Real.rpow_add h0]
    congr 1
    field_simp
    ring

theorem one_div_le_norm_mul_normRootRadius {p m : ℕ} {ε' la' : K} (hp : 1 ≤ p) (hm : 0 < m)
    (hε1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖ε'‖) (hε2 : ‖ε'‖ < 1) (hla : (p : ℝ) ≤ ‖la'‖)
    {r : ℝ} (hr : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ r) : 1 / r ≤ ‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' m := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set u : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hp0 _
  have hε0 : 0 < ‖ε'‖ := lt_of_lt_of_le hu0 hε1
  have huu : u * u = (p : ℝ)⁻¹ := by
    rw [hu, ← Real.rpow_add hp0]
    norm_num
    exact Real.rpow_neg_one (p : ℝ)
  have h1 : 1 / r ≤ 1 / u := one_div_le_one_div_of_le hu0 hr
  have h2 : 1 / u = p * u := by
    field_simp
    have := congrArg (· * (p : ℝ)) huu
    simp only [inv_mul_cancel₀ hp0.ne'] at this
    nlinarith [this]
  have hm1 : (1 : ℝ) / m ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hm)]; exact_mod_cast hm
  have hrad : ‖ε'‖ ≤ AbsoluteGrothendieck.normRootRadius ε' m := by
    rw [AbsoluteGrothendieck.normRootRadius]
    calc ‖ε'‖ = ‖ε'‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ‖ε'‖ ^ ((1 : ℝ) / m) := Real.rpow_le_rpow_of_exponent_ge hε0 hε2.le hm1
  calc 1 / r ≤ 1 / u := h1
    _ = p * u := h2
    _ ≤ ‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' m :=
        mul_le_mul hla (hε1.trans hrad) hu0.le (hp0.le.trans hla)

theorem descent_radius_pos_and_le {p m : ℕ} {ε' la' : K} {L : ℝ} (hp : 1 ≤ p) (hm : 0 < m)
    (hε1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖ε'‖) (hε2 : ‖ε'‖ < 1) (hla0 : la' ≠ 0)
    (hla : ‖la'‖ < L / ‖ε'‖ ^ ((1 : ℝ) / (2 * m))) :
    0 < ‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' m ∧
      ‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' m ≤ ‖ε'‖ ^ ((1 : ℝ) / (2 * m)) * L := by
  obtain ⟨hq0, -⟩ := descent_ratio_pos_and_lt_one hp hm hε1 hε2
  set q := ‖ε'‖ ^ ((1 : ℝ) / (2 * m)) with hq
  have hl0 : 0 < ‖la'‖ := norm_pos_iff.mpr hla0
  rw [normRootRadius_eq_rpow_mul_rpow hm ε', ← hq]
  refine ⟨by positivity, ?_⟩
  have h1 : ‖la'‖ * q < L := by rwa [lt_div_iff₀ hq0] at hla
  nlinarith

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
