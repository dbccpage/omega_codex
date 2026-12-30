import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Defs
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.RationalInverse
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LaurentUnitCriterion
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Additivity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem norm_chord_line_eval_eq_one {S : Type} [NormedField S] [IsUltrametricDist S] {la x₁ y₁ x₂ y₂ X Y : S}
    (h1 : y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - la)) (h2 : y₂ ^ 2 = x₂ * (x₂ - 1) * (x₂ - la)) (hx : ‖x₂ - x₁‖ = 1)
    (hx1 : ‖x₁‖ ≤ 1) (hy1 : ‖y₁‖ ≤ 1) (hy2 : ‖y₂‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (hXY : ‖Y ^ 2 - X * (X - 1) * (X - la)‖ < 1) (d1 : ‖x₁ - X‖ = 1) (d2 : ‖x₂ - X‖ = 1)
    (d3 : ‖((y₂ - y₁) / (x₂ - x₁)) ^ 2 + (1 + la) - x₁ - x₂ - X‖ = 1) :
    ‖Y - (y₂ - y₁) / (x₂ - x₁) * X - (y₁ - (y₂ - y₁) / (x₂ - x₁) * x₁)‖ = 1 := by
  have hne : x₂ - x₁ ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
  generalize hl : (y₂ - y₁) / (x₂ - x₁) = l at d3 ⊢
  have hl' : l * (x₂ - x₁) = y₂ - y₁ := by rw [← hl]; exact div_mul_cancel₀ _ hne
  have key : (x₁ - x₂) * (X * (X - 1) * (X - la) - (l * X + (y₁ - l * x₁)) ^ 2 -
      (X - x₁) * (X - x₂) * (X - (l ^ 2 + (1 + la) - x₁ - x₂))) = 0 := by
    linear_combination (-(X - x₂)) * h1 + (X - x₁) * h2 + (X - x₁) * (y₁ + l * (x₂ - x₁) + y₂) * hl'
  have hne' : x₁ - x₂ ≠ 0 := fun h => hne (by rw [← neg_sub, h, neg_zero])
  have hD := (mul_eq_zero.1 key).resolve_left hne'
  have hl1 : ‖l‖ ≤ 1 := by
    rw [← hl, norm_div, hx, div_one]
    exact ultrametric_norm_sub_le_of_le₈ hy2 hy1
  have hν : ‖y₁ - l * x₁‖ ≤ 1 := ultrametric_norm_sub_le_of_le₈ hy1 (norm_mul_le_of_le_one_of_le₄ hl1 hx1)
  have hlX : ‖l * X‖ ≤ 1 := norm_mul_le_of_le_one_of_le₄ hl1 hX
  have hA : ‖Y - l * X - (y₁ - l * x₁)‖ ≤ 1 := ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ hY hlX) hν
  have hB : ‖-Y - l * X - (y₁ - l * x₁)‖ ≤ 1 :=
    ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ (by rwa [norm_neg]) hlX) hν
  have hP : ‖(X - x₁) * (X - x₂) * (X - (l ^ 2 + (1 + la) - x₁ - x₂))‖ = 1 := by
    rw [norm_mul, norm_mul, norm_sub_rev X x₁, norm_sub_rev X x₂, norm_sub_rev X, d1, d2]
    have : l ^ 2 + (1 + la) - x₁ - x₂ - X = l ^ 2 + (1 + la) - x₁ - x₂ - X := rfl
    rw [d3]; norm_num
  have hprod : (Y - l * X - (y₁ - l * x₁)) * (-Y - l * X - (y₁ - l * x₁)) =
      -((X - x₁) * (X - x₂) * (X - (l ^ 2 + (1 + la) - x₁ - x₂))) +
        -(Y ^ 2 - X * (X - 1) * (X - la)) := by
    linear_combination (-1 : S) * hD
  have hn : ‖(Y - l * X - (y₁ - l * x₁)) * (-Y - l * X - (y₁ - l * x₁))‖ = 1 := by
    rw [hprod, ultrametric_norm_add_eq_of_norm_lt (by rw [norm_neg, norm_neg, hP]; exact hXY), norm_neg, hP]
  rw [norm_mul] at hn
  nlinarith [norm_nonneg (Y - l * X - (y₁ - l * x₁)), norm_nonneg (-Y - l * X - (y₁ - l * x₁))]

end PadicSections.G.LocalCurveModels
