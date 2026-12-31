import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.KummerCovers

namespace PadicSections
namespace G

open B

theorem kummerPartnerStabilizers_holds : KummerPartnerStabilizers := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' hH hK H hO h hh h'' hh'' hR y y'' hy hy''
  obtain ⟨-, hl, -⟩ := id hH
  obtain ⟨hz, hz', -⟩ := hK
  obtain ⟨h0, h''0, hR⟩ := hR
  have hy0 : y ≠ 0 := by rintro rfl; exact h0 (by rw [← hy, zero_pow hl.ne_zero])
  have hy''0 : y'' ≠ 0 := by rintro rfl; exact h''0 (by rw [← hy'', zero_pow hl.ne_zero])
  have hy1 : y ^ (l ^ 1) = h := by rw [pow_one]; exact hy
  have hy''1 : y'' ^ (l ^ 1) = h'' := by rw [pow_one]; exact hy''
  have hzp : IsPrimitiveRoot (proLTowerConstant k L A l (z 1)) l := by
    have := (hz 1).1
    rw [pow_one] at this
    exact this.map_of_injective (f := (algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L))
      (RingHom.injective _)
  have hzp' : IsPrimitiveRoot (proLTowerConstant k' L' A' l (z' 1)) l := by
    have := (hz' 1).1
    rw [pow_one] at this
    exact this.map_of_injective (f := (algebraMap L' (maximalProLExtension k' L' A' l)).comp (algebraMap k' L'))
      (RingHom.injective _)
  ext x
  constructor
  · rintro ⟨g, ⟨hgH, hgy⟩, rfl⟩
    have hgy' : g y = y := hgy
    have := hR g hgH y y'' hy1 hy''1 0 (by rw [pow_zero, one_mul]; exact hgy')
    rw [pow_zero, one_mul] at this
    exact ⟨⟨g, hgH, rfl⟩, (show al g • y'' = y'' from this)⟩
  · rintro ⟨⟨g, hgH, rfl⟩, hx⟩
    have hx' : al g y'' = y'' := hx
    have hgh : g h = h := (IntermediateField.mem_fixedField_iff _ _).1 hh g hgH
    have hζ : (g y / y) ^ l = 1 := by
      rw [div_pow, ← map_pow, hy, hgh, ← hy, div_self (pow_ne_zero _ hy0)]
    haveI : NeZero l := ⟨hl.ne_zero⟩
    obtain ⟨i, hil, hi⟩ := hzp.eq_pow_of_pow_eq_one hζ
    have hgy : g y = proLTowerConstant k L A l (z 1) ^ i * y := by rw [hi, div_mul_cancel₀ _ hy0]
    have h2 := hR g hgH y y'' hy1 hy''1 i hgy
    rw [hx'] at h2
    have h3 : proLTowerConstant k' L' A' l (z' 1) ^ i = 1 := by
      have h4 : (1 : maximalProLExtension k' L' A' l) * y'' = proLTowerConstant k' L' A' l (z' 1) ^ i * y'' := by
        rw [one_mul]; exact h2
      exact (mul_right_cancel₀ hy''0 h4).symm
    have hdi : l ∣ i := hzp'.dvd_of_pow_eq_one i h3
    have hi0 : i = 0 := Nat.eq_zero_of_dvd_of_lt hdi hil
    refine ⟨g, ⟨hgH, (show g • y = y from ?_)⟩, rfl⟩
    show g y = y
    rw [hgy, hi0, pow_zero, one_mul]

end G
end PadicSections
