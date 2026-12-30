import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.Statements

namespace PadicSections
namespace G

private theorem unit_hom_map_one {k Om D : Type} [Field k] [Field Om] [Algebra k Om] [AddCommGroup D]
    (d : KummerUnitHomTrivialOnConstants k Om D) : d.ka 1 = 0 := by
  have h := d.map_mul 1 1
  simp only [mul_one] at h
  have : d.ka 1 + d.ka 1 = d.ka 1 + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

private theorem unitHomTrivialOnConstants_neg_one {k Om D : Type} [Field k] [Field Om] [Algebra k Om] [AddCommGroup D]
    [NoZeroSMulDivisors ℤ D] (d : KummerUnitHomTrivialOnConstants k Om D) : d.ka (-1) = 0 := by
  have h := d.map_mul (-1) (-1)
  rw [neg_one_mul, neg_neg, unit_hom_map_one] at h
  have h2 : (2 : ℤ) • d.ka (-1) = 0 := by rw [two_zsmul]; exact h.symm
  rcases smul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact h3

private theorem unitHomTrivialOnConstants_inv {k Om D : Type} [Field k] [Field Om] [Algebra k Om] [AddCommGroup D]
    (d : KummerUnitHomTrivialOnConstants k Om D) (a : Omˣ) : d.ka a⁻¹ = - d.ka a := by
  have h := d.map_mul a a⁻¹
  rw [mul_inv_cancel, unit_hom_map_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem sum_law_of_two_value_law : SumLawOfTwoValueLaw := by
  intro k Om D _ _ _ _ _ d hT a b hab
  have hn := unitHomTrivialOnConstants_neg_one d
  have hs : (a : Om) + b ≠ 0 := by
    intro h0
    apply hab
    have hb : b = -1 * a := by
      ext; simp; linear_combination h0
    rw [hb, d.map_mul, hn, zero_add]
  refine ⟨hs, ?_⟩
  set z : Omˣ := -1 * b * a⁻¹ with hz
  have hz1 : (z : Om) - 1 ≠ 0 := by
    intro h0; apply hs
    have ha : (a : Om) ≠ 0 := a.ne_zero
    have : (z : Om) = -(b : Om) / a := by simp [hz]; ring
    rw [this] at h0
    field_simp at h0
    linear_combination -h0
  have hkz : d.ka z = d.ka b - d.ka a := by
    rw [hz, d.map_mul, d.map_mul, hn, unitHomTrivialOnConstants_inv]; abel
  have hkz0 : d.ka z ≠ 0 := by
    rw [hkz]; intro h; exact hab (sub_eq_zero.mp h).symm
  have heq : Units.mk0 _ hz1 = -1 * Units.mk0 _ hs * a⁻¹ := by
    ext
    have ha : (a : Om) ≠ 0 := a.ne_zero
    simp [hz]
    field_simp
    ring
  have hk : d.ka (Units.mk0 _ hz1) = d.ka (Units.mk0 _ hs) - d.ka a := by
    rw [heq, d.map_mul, d.map_mul, hn, unitHomTrivialOnConstants_inv]; abel
  rcases hT z hz1 hkz0 with h | h
  · left; rw [hk] at h; exact sub_eq_zero.mp h
  · right; rw [hk, hkz] at h; exact sub_left_inj.mp h

end G
end PadicSections
