import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.DivisorArithmetic

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem pow_mul_pow_sub_eq_pow_mul_mul_inv (p e : ℕ) (he : e < p) (a b : F) (hb : b ≠ 0) :
    a ^ e * b ^ (p - 1 - e) = b ^ p * (a ^ e * (b ^ (e + 1))⁻¹) := by
  have hpe : p - 1 - e + (e + 1) = p := by omega
  rw [show b ^ p = b ^ (p - 1 - e) * b ^ (e + 1) by rw [← pow_add, hpe]]
  field_simp

theorem kaehlerDifferential_smul_ne_zero {u : F} (hu : u ≠ 0) {ω : KaehlerDifferential k F} (hω : ω ≠ 0) : u • ω ≠ 0 := by
  intro h
  apply hω
  have : u⁻¹ • u • ω = ω := by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
  rw [← this, h, smul_zero]

theorem cartierReduction_holds (p : ℕ) : CartierReduction k F p := by
  intro C hC hK G A B e a b he ha hb hA hB
  set u : F := a ^ e * (b ^ (e + 1))⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (inv_ne_zero (pow_ne_zero _ hb))
  have hdu : IsDivOf k F u ((e : ℤ) • A - ((e + 1 : ℕ) : ℤ) • B) := by
    rw [sub_eq_add_neg]
    exact isDivOf_mul₂ (isDivOf_pow₂ hA e) (isDivOf_inv₂ (isDivOf_pow₂ hB (e + 1)))
  have hid : a ^ e * b ^ (p - 1 - e) = b ^ p * u := pow_mul_pow_sub_eq_pow_mul_mul_inv p e he a b hb
  constructor
  · rintro ⟨g, hg0, hg⟩
    refine ⟨u⁻¹ • dd (k := k) g, kaehlerDifferential_smul_ne_zero (inv_ne_zero hu0) hg0, ?_, ?_⟩
    · have := formIn_sub_smul (isDivOf_inv₂ hdu) hg
      convert this using 1
      abel
    · rw [smul_smul, hid, mul_assoc, mul_inv_cancel₀ hu0, mul_one, hC.semi, hC.exact, smul_zero]
  · rintro ⟨η, hη0, hη, hCη⟩
    have hC0 : C (u • η) = 0 := by
      rw [hid, ← smul_smul, hC.semi] at hCη
      exact (smul_eq_zero.mp hCη).resolve_left hb
    obtain ⟨g, hg⟩ := (hK _).mp hC0
    refine ⟨g, hg ▸ kaehlerDifferential_smul_ne_zero hu0 hη0, ?_⟩
    rw [← hg]
    have := formIn_sub_smul hdu hη
    convert this using 1
    abel

end G
end PadicSections

end
