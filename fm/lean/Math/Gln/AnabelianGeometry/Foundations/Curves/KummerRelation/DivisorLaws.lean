import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_inv₁₃ {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) : IsDivOf k F f⁻¹ (-D) :=
  fun V t ht => by rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_pow₁₀ {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) (n : ℕ) :
    IsDivOf k F (f ^ n) ((n : ℤ) • D) := by
  have := isDivOf_pow_nsmul₁₁ hD n
  rwa [natCast_zsmul]

theorem divisor_deg_zsmul₆ (m : ℤ) (D : HDiv k F) : (m • D).deg = m * D.deg := by
  show degHom k F (m • D) = m * degHom k F D
  rw [map_zsmul, smul_eq_mul]

theorem divisor_deg_add₁₀ (D E : HDiv k F) : (D + E).deg = D.deg + E.deg := by
  show degHom k F (D + E) = degHom k F D + degHom k F E
  rw [map_add]

theorem divisor_deg_sub₉ (D E : HDiv k F) : (D - E).deg = D.deg - E.deg := by
  show degHom k F (D - E) = degHom k F D - degHom k F E
  rw [map_sub]

theorem pow_of_zero [IsAlgClosed k] (hF : IsFunField k F) {n : ℕ} (hn : 0 < n) {x : F}
    (hx0 : x ≠ 0) (hx : IsDivOf k F x 0) : ∃ c : F, c ≠ 0 ∧ x = c ^ n := by
  obtain ⟨c, rfl⟩ := fontaineMazurCompatibleSystem₂_const hF hx
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  refine ⟨algebraMap k F z, ?_, by rw [← map_pow, hz]⟩
  intro h0
  apply hx0
  rw [← hz, map_pow, h0, zero_pow hn.ne']

theorem divisor_eq_of_natCast_zsmul_eq {n : ℕ} (hn : 0 < n) {X Y : HDiv k F} (h : (n : ℤ) • X = (n : ℤ) • Y) :
    X = Y := by
  ext V
  have := congrArg (fun Z : HDiv k F => Z V) h
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  exact mul_left_cancel₀ hn' this
end

end G
end PadicSections

end
