import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement

namespace PadicSections
namespace Z

private lemma geo_le_one {l : ℕ} [Fact l.Prime] (y : PadicAlgCl l) (hy : ‖y‖ = 1) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, y ^ j‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
    rw [norm_pow, hy, one_pow]

private lemma pow_sub_le {l : ℕ} [Fact l.Prime] (y : PadicAlgCl l) (hy : ‖y‖ = 1) (i : ℕ) :
    ‖y ^ i - 1‖ ≤ ‖y - 1‖ := by
  have h := Commute.geom_sum₂_mul (Commute.one_right y) i
  rw [one_pow] at h
  rw [← h]
  simp only [one_pow, mul_one]
  rw [norm_mul]
  have h1 : ‖∑ j ∈ Finset.range i, y ^ j‖ ≤ 1 := geo_le_one y hy i
  calc ‖∑ j ∈ Finset.range i, y ^ j‖ * ‖y - 1‖ ≤ 1 * ‖y - 1‖ := by gcongr
    _ = ‖y - 1‖ := one_mul _

theorem padicGeomSumNormNearOne_holds : PadicSections.K.PadicGeomSumNormNearOne := by
  intro l _ y hyl
  have hl1 : ‖(l : PadicAlgCl l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ l
  have hy : ‖y‖ = 1 := by
    have hne : ‖y - 1‖ ≠ ‖(1 : PadicAlgCl l)‖ := by
      rw [norm_one]; exact ne_of_lt (lt_of_lt_of_le hyl hl1)
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rw [sub_add_cancel, norm_one] at this
    rw [this]; exact max_eq_right (le_of_lt (lt_of_lt_of_le hyl hl1))
  have hsplit : ∑ i ∈ Finset.range l, y ^ i =
      (l : PadicAlgCl l) + ∑ i ∈ Finset.range l, (y ^ i - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have hrest : ‖∑ i ∈ Finset.range l, (y ^ i - 1)‖ < ‖(l : PadicAlgCl l)‖ :=
    lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun i _ => pow_sub_le y hy i) hyl
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hrest)]
  exact max_eq_left (le_of_lt hrest)

end Z
end PadicSections
