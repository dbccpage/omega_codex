import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main

namespace PadicSections
namespace G

theorem kummerVanishingOffNondegenerate_holds : PadicSections.G.KummerVanishingOffNondegenerate := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo hCG d φ hφ hGG z w hz hkz hw
  have hzc : (z : D.Om) ∉ HE.algebraicConstants p D := by
    intro hc
    apply hkz
    rw [d.kummerMap_const z hc, map_one]
  obtain ⟨m, hm⟩ := hR.2.1.2.2.1 (z : D.Om)
  rcases hCG m (z : D.Om) hm hzc with h0 | hG
  · rcases h0 with h1 | h2 | h3
    · exact absurd (by rw [(d.kummerClass_zero_iff m z hm).1 h1, map_one]) hkz
    · left
      have hwm : (w : D.Om) ∈ D.Omm m := by
        rw [hw]; exact sub_mem hm (one_mem _)
      have : HE.KummerClassVanishes p l D m (w : D.Om) := by rw [hw]; exact h2
      rw [(d.kummerClass_zero_iff m w hwm).1 this, map_one]
    · right
      have hzne : (z : D.Om) ≠ 0 := z.ne_zero
      have hxm : ((w * z⁻¹ : D.Omˣ) : D.Om) ∈ D.Omm m := by
        rw [Units.val_mul, hw]
        exact mul_mem (sub_mem hm (one_mem _)) (by rw [Units.val_inv_eq_inv_val]; exact inv_mem hm)
      have hx : HE.KummerClassVanishes p l D m ((w * z⁻¹ : D.Omˣ) : D.Om) := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, hw, ← div_eq_mul_inv]; exact h3
      have h := (d.kummerClass_zero_iff m (w * z⁻¹) hxm).1 hx
      rw [map_mul, map_inv, mul_inv_eq_one] at h
      rw [h]
  · exact absurd (hGG m (z : D.Om) hm hzc hG) hz

end G
end PadicSections
