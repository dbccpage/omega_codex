import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Ordinarity

noncomputable section

namespace PadicSections
namespace G

theorem kummerPartnerNotPow_holds : KummerPartnerNotPow := by
  intro k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l al z z' hl hz hz' H f f' apply_eq_root_pow_mul ta hta y hy hmv
  rintro ⟨c, hc⟩
  have hc1 : (c : maximalProLExtension k' L' A' l) ^ (l ^ 1) = f' := by rw [pow_one]; exact hc
  have e := apply_eq_root_pow_mul.2.2 ta hta y c (by rw [pow_one]; exact hy) hc1 1 (by rw [pow_one]; exact hmv)
  have hfix : al ta (c : maximalProLExtension k' L' A' l) = c :=
    (IntermediateField.mem_fixedField_iff _ _).1 c.2 (al ta) ⟨ta, hta, rfl⟩
  rw [hfix, pow_one] at e
  have hc0 : (c : maximalProLExtension k' L' A' l) ≠ 0 := by
    intro h0
    apply apply_eq_root_pow_mul.2.1
    rw [← hc1, h0, zero_pow (pow_ne_zero _ hl.ne_zero)]
  have h1z : (1 : maximalProLExtension k' L' A' l) = proLTowerConstant k' L' A' l (z' 1) := by
    have := congrArg (· * (c : maximalProLExtension k' L' A' l)⁻¹) e
    simp only [mul_assoc, mul_inv_cancel₀ hc0, mul_one] at this
    exact this
  have hz1 : z' 1 = 1 := by
    apply ((algebraMap L' (maximalProLExtension k' L' A' l)).comp (algebraMap k' L')).injective
    rw [map_one]
    exact h1z.symm
  have hp := (hz' 1).1
  rw [hz1, pow_one] at hp
  exact hl.one_lt.ne' (hp.eq_orderOf.trans orderOf_one)

end G
end PadicSections

end
