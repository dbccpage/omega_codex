import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.PointDifferences
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine

theorem padicComplex_norm_two_eq_one₂ {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) : ‖(2 : ℂ_[l])‖ = 1 := by
  have h : (2 : ℂ_[l]) = ((algebraMap ℚ_[l] (PadicAlgCl l) ((2 : ℕ) : ℚ_[l]) : PadicAlgCl l) : ℂ_[l]) := by
    rw [map_natCast, PadicComplex.coe_natCast]
    norm_num
  rw [h, PadicComplex.norm_extends]
  erw [PadicAlgCl.norm_extends]
  rw [Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes (Fact.out) Nat.prime_two).2 hl

theorem padicComplex_norm_add_eq_left {l : ℕ} [Fact l.Prime] {a b : ℂ_[l]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem padicComplex_norm_add_le_of_le₃ {l : ℕ} [Fact l.Prime] {a b : ℂ_[l]} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem sub_mem_nearOriginSubgroup_of_close {l : ℕ} [Fact l.Prime] (h2 : ‖(2 : ℂ_[l])‖ = 1) {la : ℂ_[l]} (hla : ‖la‖ ≤ 1) {p₀ p₁ : Pt la}
    {x₀ y₀ x₁ y₁ : ℂ_[l]} (h₀ : HasAffineCoordinates₂ p₀ x₀ y₀) (h₁ : HasAffineCoordinates₂ p₁ x₁ y₁) (hx₀ : ‖x₀‖ ≤ 1) (hy₀ : ‖y₀‖ = 1)
    (hx : ‖x₁ - x₀‖ < 1) (hy : ‖y₁ - y₀‖ < 1) : p₁ - p₀ ∈ NearOriginSubgroup la 1 := by
  obtain ⟨n₀, rfl⟩ := h₀
  obtain ⟨n₁, rfl⟩ := h₁
  have hx₁ : ‖x₁‖ ≤ 1 := by
    have : x₁ = (x₁ - x₀) + x₀ := by ring
    rw [this]; exact padicComplex_norm_add_le_of_le₃ hx.le hx₀
  have hy₁ : ‖y₁‖ ≤ 1 := by
    have : y₁ = (y₁ - y₀) + y₀ := by ring
    rw [this]; exact padicComplex_norm_add_le_of_le₃ hy.le hy₀.le
  have hs : ‖y₁ + y₀‖ = 1 := by
    have : y₁ + y₀ = 2 * y₀ + (y₁ - y₀) := by ring
    rw [this, padicComplex_norm_add_eq_left] <;> rw [norm_mul, h2, hy₀] <;> simpa using hy
  by_cases hxe : x₁ = x₀
  · subst hxe
    have e1 := ((nonsingular_iff _ _).1 n₁).1
    have e0 := ((nonsingular_iff _ _).1 n₀).1
    rw [equation_iff] at e1 e0
    have hyy : (y₁ - y₀) * (y₁ + y₀) = 0 := by
      simp only [LegendreAffineCurve] at e1 e0
      linear_combination e1 - e0
    have hne : y₁ + y₀ ≠ 0 := fun h => by rw [h, norm_zero] at hs; exact zero_ne_one hs
    have : y₁ = y₀ := sub_eq_zero.1 ((mul_eq_zero.1 hyy).resolve_right hne)
    subst this
    rw [sub_self]
    exact zero_mem _
  · rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hxe]
    apply AddSubgroup.subset_closure
    intro x y hC
    obtain ⟨hn, hp⟩ := hC
    simp only [Point.some.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hneg : (LegendreAffineCurve la).negY x₀ y₀ = -y₀ := by simp [LegendreAffineCurve, negY]
    rw [hneg]
    have hd : x₁ - x₀ ≠ 0 := sub_ne_zero.2 hxe
    set L := (LegendreAffineCurve la).slope x₁ x₀ y₁ (-y₀) with hL
    have hL' : L = (y₁ + y₀) / (x₁ - x₀) := by rw [hL, slope_of_X_ne hxe]; ring
    have hLn : 1 < ‖L‖ := by
      rw [hL', norm_div, hs]
      exact one_lt_one_div (norm_pos_iff.2 hd) hx
    have hX : ‖(LegendreAffineCurve la).addX x₁ x₀ L‖ = ‖L‖ ^ 2 := by
      have : (LegendreAffineCurve la).addX x₁ x₀ L = L ^ 2 + (1 + la - x₁ - x₀) := by simp [LegendreAffineCurve, addX]; ring
      rw [this, padicComplex_norm_add_eq_left, norm_pow]
      rw [norm_pow]
      refine lt_of_le_of_lt ?_ (one_lt_pow₀ hLn two_ne_zero)
      have : 1 + la - x₁ - x₀ = (1 + la) + (-x₁ + -x₀) := by ring
      rw [this]
      exact padicComplex_norm_add_le_of_le₃ (padicComplex_norm_add_le_of_le₃ (by simp) hla) (padicComplex_norm_add_le_of_le₃ (by simpa using hx₁) (by simp [hx₀]))
    have hX1 : 1 < ‖(LegendreAffineCurve la).addX x₁ x₀ L‖ := by rw [hX]; exact one_lt_pow₀ hLn two_ne_zero
    have hXx : ‖(LegendreAffineCurve la).addX x₁ x₀ L - x₁‖ = ‖L‖ ^ 2 := by
      rw [sub_eq_add_neg, padicComplex_norm_add_eq_left, hX]
      rw [norm_neg]; exact lt_of_le_of_lt hx₁ hX1
    have hY : ‖(LegendreAffineCurve la).addY x₁ x₀ y₁ L‖ = ‖L‖ ^ 3 := by
      have : (LegendreAffineCurve la).addY x₁ x₀ y₁ L = -(L * ((LegendreAffineCurve la).addX x₁ x₀ L - x₁) + y₁) := by simp [LegendreAffineCurve, addY, negY, negAddY]
      rw [this, norm_neg, padicComplex_norm_add_eq_left, norm_mul, hXx]
      · ring
      · rw [norm_mul, hXx]
        refine lt_of_le_of_lt hy₁ ?_
        have : (1 : ℝ) < ‖L‖ * ‖L‖ ^ 2 := by nlinarith
        exact this
    refine ⟨hX1, ?_⟩
    rw [hX, hY, one_mul]
    exact pow_le_pow_right₀ hLn.le (by norm_num)

end PadicSections.G.LocalCurveModels
