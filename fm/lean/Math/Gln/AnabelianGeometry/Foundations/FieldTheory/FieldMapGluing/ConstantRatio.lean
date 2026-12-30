import Mathlib

namespace PadicSections
namespace G

theorem endSame_eq {R F : Type} [CommRing R] [Field F] (kc : Subfield F) (φ ψ : R →+* F)
    (hne : ∃ h₀, ψ h₀ ∉ kc) (hc : ∀ h, ∃ c ∈ kc, φ h = c * ψ h) : φ = ψ := by
  have key : ∀ h, ψ h ∉ kc → φ h = ψ h := by
    intro h hh
    obtain ⟨c, hc₁, e₁⟩ := hc h
    obtain ⟨d, hd₁, e₂⟩ := hc (1 + h)
    have e₃ : 1 + c * ψ h = d * (1 + ψ h) := by
      have := e₂; rw [map_add, map_one, map_add, map_one, e₁] at this; exact this
    by_cases hcd : c = d
    · subst hcd
      have : (c - 1) * 1 = 0 := by linear_combination (-1 : F) * e₃
      have hc1 : c = 1 := by linear_combination this
      rw [e₁, hc1, one_mul]
    · exfalso
      apply hh
      have hne' : c - d ≠ 0 := sub_ne_zero.mpr hcd
      have : ψ h = (d - 1) / (c - d) := by
        field_simp
        linear_combination e₃
      rw [this]
      exact kc.div_mem (kc.sub_mem hd₁ kc.one_mem) (kc.sub_mem hc₁ hd₁)
  obtain ⟨h₀, hh₀⟩ := hne
  ext h
  by_cases hh : ψ h ∈ kc
  · by_cases h0 : ψ h = 0
    · obtain ⟨c, -, e⟩ := hc h
      rw [e, h0, mul_zero]
    · have hm : ψ (h * h₀) ∉ kc := by
        intro hm
        apply hh₀
        have : ψ h₀ = (ψ h)⁻¹ * ψ (h * h₀) := by
          rw [map_mul]; field_simp
        rw [this]; exact kc.mul_mem (kc.inv_mem hh) hm
      have e := key (h * h₀) hm
      have e0 := key h₀ hh₀
      rw [map_mul, map_mul, e0] at e
      have hz : ψ h₀ ≠ 0 := fun hz => hh₀ (hz ▸ kc.zero_mem)
      exact mul_right_cancel₀ hz e
  · exact key h hh

end G
end PadicSections
