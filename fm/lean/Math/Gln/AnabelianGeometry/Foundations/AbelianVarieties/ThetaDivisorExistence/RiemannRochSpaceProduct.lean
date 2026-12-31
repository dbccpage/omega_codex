import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ThetaRatioRational
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.NegativeDegree

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem zpow_le_zpow_of_lt_one_of_le {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Γ} (h0 : v ≠ 0)
    (h1 : v < 1) {m n : ℤ} (h : m ≤ n) : v ^ n ≤ v ^ m := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  have e : n = m + k := by omega
  rw [e, zpow_add₀ h0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' h1.le k)

theorem le_of_zpow_le_zpow_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Γ} (h0 : v ≠ 0)
    (h1 : v < 1) {m n : ℤ} (h : v ^ n ≤ v ^ m) : m ≤ n := by
  rcases le_or_gt m n with h' | hlt
  · exact h'
  exfalso
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt.le)
  have hk0 : k ≠ 0 := by omega
  have e : m = n + k := by omega
  rw [e, zpow_add₀ h0, zpow_natCast] at h
  have hn : v ^ n ≠ 0 := zpow_ne_zero _ h0
  have h3 := mul_le_mul' h (le_refl (v ^ n)⁻¹)
  rw [mul_inv_cancel₀ hn, mul_right_comm, mul_inv_cancel₀ hn, one_mul] at h3
  exact absurd h3 (not_le.2 (pow_lt_one' h1 hk0))

theorem valuation_eq_of_isUnif₁₂ {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {V : B.HPlace Ω F}
    {t u : F} (ht : B.IsUnif V t) (hu : B.IsUnif V u) : V.1.valuation t = V.1.valuation u :=
  le_antisymm (hu.2 t ht.1) (ht.2 u hu.1)

theorem inL_add_mul {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {X Y : B.HDiv Ω F}
    {f g : F} (hf : B.InL X f) (hg : B.InL Y g) : B.InL (X + Y) (f * g) := by
  intro V t ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (B.Voc_unif_ne_zero V ht)]
  exact mul_le_mul' (hf V t ht) (hg V t ht)

end PadicSections.G.Mv
