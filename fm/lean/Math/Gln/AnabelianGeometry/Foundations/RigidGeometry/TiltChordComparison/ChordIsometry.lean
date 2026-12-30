import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.TeichmullerLimit
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def ChordParameterOfSlope {S₀ : Type} [Field S₀] (la α x₀ x₁ y₁ : S₀) : S₀ :=
  α * (1 + (1 + la - x₁ - x₀) * α ^ 2) / (1 + α ^ 2 * (1 + la - 2 * x₁ - x₀) + y₁ * α ^ 3)

section MN
variable {S₀ : Type} [NormedField S₀] [IsUltrametricDist S₀]

theorem norm_add_le_of_norm_le_ultrametric {x y : S₀} {δ : ℝ} (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) : ‖x + y‖ ≤ δ :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem norm_sub_le_of_norm_le_of_norm_le₃ {x y : S₀} {δ : ℝ} (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) : ‖x - y‖ ≤ δ := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_norm_le_ultrametric hx (by rw [norm_neg]; exact hy)

theorem norm_mul_le_one_of_norm_le_one {a : S₀} (h : ‖a‖ ≤ 1) (b : S₀) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ h (norm_nonneg _) hb

theorem lipschitz_chordParameterOfSlope_isometry {la x₀ y₀ x₁ y₁ x₁' y₁' : S₀} (h2 : ‖(2 : S₀)‖ = 1) (hla : ‖la‖ ≤ 1) (hx0 : ‖x₀‖ ≤ 1)
    (hy0 : ‖y₀‖ = 1) (hx1 : ‖x₁ - x₀‖ < 1) (hy1 : ‖y₁ - y₀‖ < 1) (hx1' : ‖x₁' - x₀‖ < 1) (hy1' : ‖y₁' - y₀‖ < 1)
    (e1 : y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - la)) (e1' : y₁' ^ 2 = x₁' * (x₁' - 1) * (x₁' - la)) :
    ‖x₁ - x₁'‖ ≤ ‖ChordParameterOfSlope la ((x₁ - x₀) / (y₁ + y₀)) x₀ x₁ y₁ - ChordParameterOfSlope la ((x₁' - x₀) / (y₁' + y₀)) x₀ x₁' y₁'‖ ∧
      ‖y₁ - y₁'‖ ≤ ‖x₁ - x₁'‖ := by
  have hB := norm_add_eq_one_of_norm_sub_lt_one₂ h2 hy0 hy1
  have hB' := norm_add_eq_one_of_norm_sub_lt_one₂ h2 hy0 hy1'
  have hB0 : y₁ + y₀ ≠ 0 := fun h => by rw [h, norm_zero] at hB; exact zero_ne_one hB
  have hB0' : y₁' + y₀ ≠ 0 := fun h => by rw [h, norm_zero] at hB'; exact zero_ne_one hB'
  have hx1n : ‖x₁‖ ≤ 1 := by rw [show x₁ = (x₁ - x₀) + x₀ by ring]; exact norm_add_le_of_norm_le_ultrametric hx1.le hx0
  have hx1n' : ‖x₁'‖ ≤ 1 := by rw [show x₁' = (x₁' - x₀) + x₀ by ring]; exact norm_add_le_of_norm_le_ultrametric hx1'.le hx0
  have hy1n : ‖y₁‖ ≤ 1 := by rw [show y₁ = (y₁ - y₀) + y₀ by ring]; exact norm_add_le_of_norm_le_ultrametric hy1.le hy0.le
  have hy1n' : ‖y₁'‖ ≤ 1 := by rw [show y₁' = (y₁' - y₀) + y₀ by ring]; exact norm_add_le_of_norm_le_ultrametric hy1'.le hy0.le
  have hyy : ‖y₁ - y₁'‖ ≤ ‖x₁ - x₁'‖ := by
    have hs : ‖y₁ + y₁'‖ = 1 := by
      have e : y₁ + y₁' = ((y₁ - y₀) + (y₁' - y₀)) + 2 * y₀ := by ring
      have h3 : ‖2 * y₀‖ = 1 := by rw [norm_mul, h2, hy0, one_mul]
      have h4 : ‖(y₁ - y₀) + (y₁' - y₀)‖ < 1 := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hy1 hy1')
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h3]; exact h4.ne), h3]
      exact max_eq_right h4.le
    have hg : ‖x₁ ^ 2 + x₁ * x₁' + x₁' ^ 2 - (1 + la) * (x₁ + x₁') + la‖ ≤ 1 := by
      refine norm_add_le_of_norm_le_ultrametric (norm_sub_le_of_norm_le_of_norm_le₃ (norm_add_le_of_norm_le_ultrametric (norm_add_le_of_norm_le_ultrametric ?_ ?_) ?_) ?_) hla
      · rw [sq]; exact norm_mul_le_one_of_norm_le_one hx1n _ hx1n
      · exact norm_mul_le_one_of_norm_le_one hx1n _ hx1n'
      · rw [sq]; exact norm_mul_le_one_of_norm_le_one hx1n' _ hx1n'
      · exact norm_mul_le_one_of_norm_le_one (norm_add_le_of_norm_le_ultrametric (by simp) hla) _ (norm_add_le_of_norm_le_ultrametric hx1n hx1n')
    have e : (y₁ - y₁') * (y₁ + y₁') = (x₁ - x₁') * (x₁ ^ 2 + x₁ * x₁' + x₁' ^ 2 - (1 + la) * (x₁ + x₁') + la) := by
      linear_combination e1 - e1'
    have h5 := congrArg norm e
    rw [norm_mul, norm_mul, hs, mul_one] at h5
    rw [h5]
    exact mul_le_of_le_one_right (norm_nonneg _) hg
  refine ⟨?_, hyy⟩
  by_cases hxx : x₁ = x₁'
  · rw [hxx, sub_self, norm_zero]; exact norm_nonneg _
  have hd0 : 0 < ‖x₁ - x₁'‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx)
  set α := (x₁ - x₀) / (y₁ + y₀) with hαd
  set α' := (x₁' - x₀) / (y₁' + y₀) with hα'd
  have hα1 : ‖α‖ < 1 := by rw [hαd, norm_div, hB, div_one]; exact hx1
  have hα1' : ‖α'‖ < 1 := by rw [hα'd, norm_div, hB', div_one]; exact hx1'
  have hαα : ‖α - α'‖ = ‖x₁ - x₁'‖ := by
    have e : α - α' = ((x₁ - x₁') * (y₁' + y₀) + (x₁' - x₀) * (y₁' - y₁)) / ((y₁ + y₀) * (y₁' + y₀)) := by
      rw [hαd, hα'd]; field_simp; ring
    rw [e, norm_div, norm_mul (y₁ + y₀), hB, hB', mul_one, div_one]
    have h6 : ‖(x₁ - x₁') * (y₁' + y₀)‖ = ‖x₁ - x₁'‖ := by rw [norm_mul, hB', mul_one]
    have h7 : ‖(x₁' - x₀) * (y₁' - y₁)‖ < ‖x₁ - x₁'‖ := by
      rw [norm_mul, norm_sub_rev y₁' y₁]
      calc ‖x₁' - x₀‖ * ‖y₁ - y₁'‖ ≤ ‖x₁' - x₀‖ * ‖x₁ - x₁'‖ := mul_le_mul_of_nonneg_left hyy (norm_nonneg _)
        _ < 1 * ‖x₁ - x₁'‖ := mul_lt_mul_of_pos_right hx1' hd0
        _ = _ := one_mul _
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h6]; exact h7.ne'), h6]
    exact max_eq_left h7.le
  have h2x : ∀ x : S₀, ‖x‖ ≤ 1 → ‖2 * x‖ ≤ 1 := fun x hx => by rw [norm_mul, h2, one_mul]; exact hx
  have hcn : ∀ u : S₀, ‖u‖ ≤ 1 → ‖1 + la - u - x₀‖ ≤ 1 := fun u hu =>
    norm_sub_le_of_norm_le_of_norm_le₃ (norm_sub_le_of_norm_le_of_norm_le₃ (norm_add_le_of_norm_le_ultrametric (by simp) hla) hu) hx0
  have hsq : ∀ a b : S₀, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a ^ 2 - b ^ 2‖ ≤ ‖a - b‖ := fun a b ha hb => by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_add_le_of_norm_le_ultrametric ha hb)
  have hcu : ∀ a b : S₀, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a ^ 3 - b ^ 3‖ ≤ ‖a - b‖ := fun a b ha hb => by
    rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) (norm_add_le_of_norm_le_ultrametric (norm_add_le_of_norm_le_ultrametric ?_ (norm_mul_le_one_of_norm_le_one ha _ hb)) ?_)
    · rw [sq]; exact norm_mul_le_one_of_norm_le_one ha _ ha
    · rw [sq]; exact norm_mul_le_one_of_norm_le_one hb _ hb
  have hp2 : ∀ a : S₀, ‖a‖ < 1 → ‖a ^ 2‖ < 1 := fun a ha => by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
  have hp3 : ∀ a : S₀, ‖a‖ < 1 → ‖a ^ 3‖ < 1 := fun a ha => by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha (by norm_num)
  have hN : ‖(1 + (1 + la - x₁ - x₀) * α ^ 2) - 1‖ < 1 := by
    rw [add_sub_cancel_left, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hcn x₁ hx1n)) (hp2 α hα1)
  have hD1' : ‖(1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) - 1‖ < 1 := by
    rw [add_assoc, add_sub_cancel_left]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hcn _ (h2x x₁' hx1n'))) (hp2 α' hα1')
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hy1n') (hp3 α' hα1')
  have hDn := norm_one_add_sq_add_cube_eq_one (hcn _ (h2x x₁ hx1n)) hy1n hα1
  have hDn' := norm_one_add_sq_add_cube_eq_one (hcn _ (h2x x₁' hx1n')) hy1n' hα1'
  have hDn0 : (1 + α ^ 2 * (1 + la - 2 * x₁ - x₀) + y₁ * α ^ 3) ≠ 0 := fun h => by rw [h, norm_zero] at hDn; exact zero_ne_one hDn
  have hDn0' : (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) ≠ 0 := fun h => by rw [h, norm_zero] at hDn'; exact zero_ne_one hDn'
  have eR : ChordParameterOfSlope la α x₀ x₁ y₁ - ChordParameterOfSlope la α' x₀ x₁' y₁' =
      ((α - α') + ((α - α') * ((1 + (1 + la - x₁ - x₀) * α ^ 2) * (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) - 1) +
        α' * ((1 + (1 + la - x₁ - x₀) * α ^ 2) * (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) -
          (1 + (1 + la - x₁' - x₀) * α' ^ 2) * (1 + α ^ 2 * (1 + la - 2 * x₁ - x₀) + y₁ * α ^ 3)))) /
      ((1 + α ^ 2 * (1 + la - 2 * x₁ - x₀) + y₁ * α ^ 3) * (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3)) := by
    unfold ChordParameterOfSlope
    rw [div_sub_div _ _ hDn0 hDn0']
    congr 1
    ring
  rw [eR, norm_div, norm_mul, hDn, hDn', mul_one, div_one]
  have hX : ‖(1 + (1 + la - x₁ - x₀) * α ^ 2) * (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) - 1‖ < 1 := by
    have e : (1 + (1 + la - x₁ - x₀) * α ^ 2) * (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) - 1 =
        ((1 + (1 + la - x₁ - x₀) * α ^ 2) - 1) + (((1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) - 1) +
          ((1 + (1 + la - x₁ - x₀) * α ^ 2) - 1) * ((1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) - 1)) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hN (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt hD1' ?_)))
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hN hD1'.le
  have hNN : ‖(1 + (1 + la - x₁ - x₀) * α ^ 2) - (1 + (1 + la - x₁' - x₀) * α' ^ 2)‖ ≤ ‖x₁ - x₁'‖ := by
    rw [show (1 + (1 + la - x₁ - x₀) * α ^ 2) - (1 + (1 + la - x₁' - x₀) * α' ^ 2) =
      (1 + la - x₁ - x₀) * (α ^ 2 - α' ^ 2) + (x₁' - x₁) * α' ^ 2 by ring]
    refine norm_add_le_of_norm_le_ultrametric ?_ ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hcn x₁ hx1n)).trans ((hsq α α' hα1.le hα1'.le).trans hαα.le)
    · rw [norm_mul, norm_sub_rev]
      exact mul_le_of_le_one_right (norm_nonneg _) (hp2 α' hα1').le
  have hDD : ‖(1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) - (1 + α ^ 2 * (1 + la - 2 * x₁ - x₀) + y₁ * α ^ 3)‖ ≤ ‖x₁ - x₁'‖ := by
    rw [show (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) - (1 + α ^ 2 * (1 + la - 2 * x₁ - x₀) + y₁ * α ^ 3) =
      ((1 + la - 2 * x₁' - x₀) * (α' ^ 2 - α ^ 2) + (2 * (x₁ - x₁')) * α ^ 2) + (y₁' * (α' ^ 3 - α ^ 3) + (y₁' - y₁) * α ^ 3) by ring]
    have hαα' : ‖α' - α‖ ≤ ‖x₁ - x₁'‖ := by rw [norm_sub_rev]; exact hαα.le
    refine norm_add_le_of_norm_le_ultrametric (norm_add_le_of_norm_le_ultrametric ?_ ?_) (norm_add_le_of_norm_le_ultrametric ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hcn _ (h2x x₁' hx1n'))).trans ((hsq α' α hα1'.le hα1.le).trans hαα')
    · rw [norm_mul, norm_mul, h2, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hp2 α hα1).le
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hy1n').trans ((hcu α' α hα1'.le hα1.le).trans hαα')
    · rw [norm_mul, norm_sub_rev]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hp3 α hα1).le).trans hyy
  have hN'1 : ‖1 + (1 + la - x₁' - x₀) * α' ^ 2‖ ≤ 1 :=
    norm_add_le_of_norm_le_ultrametric (by simp) (norm_mul_le_one_of_norm_le_one (hcn x₁' hx1n') _ (hp2 α' hα1').le)
  have hND : ‖(1 + (1 + la - x₁ - x₀) * α ^ 2) * (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) -
      (1 + (1 + la - x₁' - x₀) * α' ^ 2) * (1 + α ^ 2 * (1 + la - 2 * x₁ - x₀) + y₁ * α ^ 3)‖ ≤ ‖x₁ - x₁'‖ := by
    rw [show (1 + (1 + la - x₁ - x₀) * α ^ 2) * (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) -
        (1 + (1 + la - x₁' - x₀) * α' ^ 2) * (1 + α ^ 2 * (1 + la - 2 * x₁ - x₀) + y₁ * α ^ 3) =
      ((1 + (1 + la - x₁ - x₀) * α ^ 2) - (1 + (1 + la - x₁' - x₀) * α' ^ 2)) * (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) +
      (1 + (1 + la - x₁' - x₀) * α' ^ 2) * ((1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) - (1 + α ^ 2 * (1 + la - 2 * x₁ - x₀) + y₁ * α ^ 3)) by ring]
    refine norm_add_le_of_norm_le_ultrametric ?_ ?_
    · rw [norm_mul, hDn', mul_one]; exact hNN
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hN'1).trans hDD
  have hpos : 0 < ‖α - α'‖ := by rw [hαα]; exact hd0
  have hrest : ‖(α - α') * ((1 + (1 + la - x₁ - x₀) * α ^ 2) * (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) - 1) +
      α' * ((1 + (1 + la - x₁ - x₀) * α ^ 2) * (1 + α' ^ 2 * (1 + la - 2 * x₁' - x₀) + y₁' * α' ^ 3) -
        (1 + (1 + la - x₁' - x₀) * α' ^ 2) * (1 + α ^ 2 * (1 + la - 2 * x₁ - x₀) + y₁ * α ^ 3))‖ < ‖α - α'‖ := by
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]; exact mul_lt_of_lt_one_right hpos hX
    · rw [norm_mul, hαα]
      calc ‖α'‖ * _ ≤ ‖α'‖ * ‖x₁ - x₁'‖ := mul_le_mul_of_nonneg_left hND (norm_nonneg _)
        _ < 1 * ‖x₁ - x₁'‖ := mul_lt_mul_of_pos_right hα1' hd0
        _ = _ := one_mul _
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne', max_eq_left hrest.le, hαα]
end MN

end PadicSections.G.LocalCurveModels
