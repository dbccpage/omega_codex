import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
namespace PadicSections.G.RelativeError

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem norm_sub_le_max_norm₉ (a b : F) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max a (-b)).trans_eq (by rw [norm_neg])

theorem norm_le_of_rel {x y : F} {ε : ℝ} (hε : ε ≤ 1) (h : ‖x - y‖ ≤ ε * ‖x‖) : ‖y‖ ≤ ‖x‖ := by
  have := norm_sub_le_max_norm₉ x (x - y)
  rw [show x - (x - y) = y by ring] at this
  exact this.trans (max_le le_rfl (h.trans (mul_le_of_le_one_left (norm_nonneg _) hε)))

theorem norm_eq_of_rel {x y : F} {ε : ℝ} (hε : ε < 1) (h : ‖x - y‖ ≤ ε * ‖x‖) : ‖y‖ = ‖x‖ := by
  apply le_antisymm (norm_le_of_rel hε.le h)
  by_contra hc
  rw [not_le] at hc
  have h1 := norm_sub_le_max_norm₉ (x - y) (-y)
  rw [show x - y - -y = x by ring, norm_neg] at h1
  rcases le_total ‖x - y‖ ‖y‖ with h2 | h2
  · rw [max_eq_right h2] at h1; linarith
  · rw [max_eq_left h2] at h1
    have : ‖x‖ ≤ ε * ‖x‖ := h1.trans h
    have hx : 0 < ‖x‖ := lt_of_le_of_lt (norm_nonneg _) hc
    nlinarith

theorem rel_mul {x y x' y' : F} {ε : ℝ} (hε : ε ≤ 1) (h : ‖x - y‖ ≤ ε * ‖x‖) (h' : ‖x' - y'‖ ≤ ε * ‖x'‖) :
    ‖x * x' - y * y'‖ ≤ ε * ‖x * x'‖ := by
  have e : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, norm_mul]
    calc ‖x‖ * ‖x' - y'‖ ≤ ‖x‖ * (ε * ‖x'‖) := mul_le_mul_of_nonneg_left h' (norm_nonneg _)
      _ = ε * (‖x‖ * ‖x'‖) := by ring
  · rw [norm_mul, norm_mul]
    calc ‖x - y‖ * ‖y'‖ ≤ (ε * ‖x‖) * ‖x'‖ :=
          mul_le_mul h (norm_le_of_rel hε h') (norm_nonneg _) (by
            have := norm_nonneg (x - y); linarith [this])
      _ = ε * (‖x‖ * ‖x'‖) := by ring

theorem rel_mono {x y : F} {ε ε' : ℝ} (hεε : ε ≤ ε') (h : ‖x - y‖ ≤ ε * ‖x‖) : ‖x - y‖ ≤ ε' * ‖x‖ :=
  h.trans (mul_le_mul_of_nonneg_right hεε (norm_nonneg _))

theorem rel_inv {x y : F} {ε : ℝ} (hε : ε < 1) (h : ‖x - y‖ ≤ ε * ‖x‖) :
    ‖x⁻¹ - y⁻¹‖ ≤ ε * ‖x⁻¹‖ := by
  by_cases hx : x = 0
  · have : ‖y‖ = 0 := by rw [norm_eq_of_rel hε h, hx, norm_zero]
    rw [norm_eq_zero] at this
    simp [hx, this]
  have hy : y ≠ 0 := by
    intro hy0
    have := norm_eq_of_rel hε h
    rw [hy0, norm_zero] at this
    exact hx (norm_eq_zero.mp this.symm)
  have e : x⁻¹ - y⁻¹ = (y - x) * (x⁻¹ * y⁻¹) := by field_simp
  rw [e, norm_mul, norm_mul, norm_inv, norm_inv, norm_eq_of_rel hε h, norm_sub_rev]
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  calc ‖x - y‖ * (‖x‖⁻¹ * ‖x‖⁻¹) ≤ (ε * ‖x‖) * (‖x‖⁻¹ * ‖x‖⁻¹) := by gcongr
    _ = ε * ‖x‖⁻¹ := by field_simp

theorem rel_pow {x y : F} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (h : ‖x - y‖ ≤ ε * ‖x‖) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ε * ‖x ^ n‖ := by
  induction n with
  | zero => simp [hε0]
  | succ n ih => rw [pow_succ, pow_succ]; exact rel_mul hε ih h

theorem rel_zpow {x y : F} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1) (h : ‖x - y‖ ≤ ε * ‖x‖) (n : ℤ) :
    ‖x ^ n - y ^ n‖ ≤ ε * ‖x ^ n‖ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using rel_pow hε0 hε.le h m
  · simp only [zpow_neg, zpow_natCast]
    exact rel_inv hε (rel_pow hε0 hε.le h m)

theorem rel_refl (x : F) {ε : ℝ} (hε : 0 ≤ ε) : ‖x - x‖ ≤ ε * ‖x‖ := by
  simp only [sub_self, norm_zero]; positivity

end PadicSections.G.RelativeError
