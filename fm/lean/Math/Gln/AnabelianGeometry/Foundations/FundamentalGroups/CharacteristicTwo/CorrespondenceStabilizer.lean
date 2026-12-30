import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Ordinarity

noncomputable section

namespace PadicSections
namespace G

theorem partnerStabilizerFixesRoot_holds : PartnerStabilizerFixesRoot := by
  intro k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l al z z' hl hz hz' H f f' hK r r' hr hr'
  have hr1 : r ^ (l ^ 1) = (f : maximalProLExtension k L A l) := by rw [pow_one]; exact hr
  have hr1' : r' ^ (l ^ 1) = f' := by rw [pow_one]; exact hr'
  have hpz := charTwoOrdinarity_prim (L := L) (A := A) z hz
  have hpz' := charTwoOrdinarity_prim (L := L') (A := A') z' hz'
  ext g'
  constructor
  · rintro ⟨g, ⟨hgH, hgr⟩, rfl⟩
    refine ⟨⟨g, hgH, rfl⟩, ?_⟩
    have hgr0 : g r = proLTowerConstant k L A l (z 1) ^ 0 * r := by
      rw [pow_zero, one_mul]; exact hgr
    have e := hK.2.2 g hgH r r' hr1 hr1' 0 hgr0
    rw [pow_zero, one_mul] at e
    exact e
  · rintro ⟨⟨g, hgH, rfl⟩, hgr'⟩
    refine ⟨g, ⟨hgH, ?_⟩, rfl⟩
    have hl0 : l ≠ 0 := hl.ne_zero
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hK.1 (by rw [← hr, zero_pow hl0])
    have hr0' : r' ≠ 0 := by
      rintro rfl
      exact hK.2.1 (by rw [← hr', zero_pow hl0])
    have hgf : g (f : maximalProLExtension k L A l) = f :=
      (IntermediateField.mem_fixedField_iff _ _).1 f.2 g hgH
    have hw : (g r * r⁻¹) ^ l = 1 := by
      rw [mul_pow, ← map_pow, hr, hgf, inv_pow, hr, mul_inv_cancel₀ hK.1]
    have : NeZero l := ⟨hl0⟩
    obtain ⟨i, -, hi⟩ := hpz.eq_pow_of_pow_eq_one hw
    have hgr : g r = proLTowerConstant k L A l (z 1) ^ i * r := by
      rw [hi, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
    have e := hK.2.2 g hgH r r' hr1 hr1' i hgr
    have hgr2 : al g r' = r' := hgr'
    rw [hgr2] at e
    have hz1 : proLTowerConstant k' L' A' l (z' 1) ^ i = 1 := by
      have := congrArg (· * r'⁻¹) e
      simp only [mul_assoc, mul_inv_cancel₀ hr0', mul_one] at this
      exact this.symm
    have hd := (hpz'.pow_eq_one_iff_dvd i).1 hz1
    have hz2 : proLTowerConstant k L A l (z 1) ^ i = 1 := (hpz.pow_eq_one_iff_dvd i).2 hd
    show g r = r
    rw [hgr, hz2, one_mul]

end G
end PadicSections

end
