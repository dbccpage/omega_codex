import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CartierHypothesisStatement
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z

theorem differential_primitive_term {k F : Type} [Field k] [Field F] [Algebra k F] (p : ℕ) [CharP F p]
    (g t : F) (s : ℕ) (hs : s + 1 < p) :
    dd (k := k) (g ^ p * t ^ (s + 1) * (((s + 1 : ℕ) : F))⁻¹) = (g ^ p * t ^ s) • dd (k := k) t := by
  have hne : (((s + 1 : ℕ) : F)) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff F p] at h
    exact absurd (Nat.le_of_dvd (Nat.succ_pos s) h) (by omega)
  have hgp : dd (k := k) (g ^ p) = 0 := by
    simp only [dd, Derivation.leibniz_pow]
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
  have hc : dd (k := k) ((((s + 1 : ℕ) : F))⁻¹) = 0 := by
    have : (((s + 1 : ℕ) : F))⁻¹ = algebraMap k F ((((s + 1 : ℕ) : k))⁻¹) := by
      rw [map_inv₀, map_natCast]
    rw [this]; simp only [dd, Derivation.map_algebraMap]
  have htp : dd (k := k) (t ^ (s + 1)) = (((s + 1 : ℕ) : F) * t ^ s) • dd (k := k) t := by
    simp only [dd, Derivation.leibniz_pow, Nat.add_sub_cancel]
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_comm]
  simp only [dd] at hgp hc htp ⊢
  rw [Derivation.leibniz, hc, smul_zero, zero_add, Derivation.leibniz, hgp, smul_zero, add_zero,
    htp, smul_smul, smul_smul]
  congr 1
  field_simp

end G
end PadicSections
