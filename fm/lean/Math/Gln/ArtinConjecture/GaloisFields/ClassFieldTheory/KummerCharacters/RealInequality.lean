import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.BrauerHassePrinciple
set_option autoImplicit false
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb DecompositionGroupAt)
noncomputable section
namespace ArtinGaloisProofs.KummerLocalPowers

theorem cc_spec (φ : Qb →+* ℂ) : ∀ z, φ (ArtinGalois.Data.ccOf φ z) = star (φ z) :=
  Classical.epsilon_spec (p := fun c : AbsGaloisRat => ∀ z, φ (c z) = star (φ z))
    (by obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ; exact ⟨c, fun z => by rw [hc]; rfl⟩)

theorem cc_sq (φ : Qb →+* ℂ) : ArtinGalois.Data.ccOf φ * ArtinGalois.Data.ccOf φ = 1 := by
  ext z; exact φ.injective (by simp [AlgEquiv.mul_apply, cc_spec])

theorem inf_local {F : Fld} {l : ℕ} (hl : l.Prime) (hμ : ∀ z : Qb, z ^ l = 1 → z ∈ F) (φ : Qb →+* ℂ)
    {a b : Qb} (ha : a ∈ F) (a0 : a ≠ 0) (b0 : b ≠ 0) (hb : ∀ g ∈ ArtinGalois.Data.DecompositionGroupAt₂ F (.inr φ), g b = b)
    (hs : l = 2 → ArtinGalois.Data.ccOf φ ∈ Gal F → 0 < (φ (a / b)).re) :
    ∃ y : Qb, y ≠ 0 ∧ (∀ g ∈ ArtinGalois.Data.DecompositionGroupAt₂ F (.inr φ), g y = y) ∧ a = b * y ^ l := by
  set c := ArtinGalois.Data.ccOf φ with hc
  have hD : ArtinGalois.Data.DecompositionGroupAt₂ F (.inr φ) = Subgroup.zpowers c ⊓ Gal F := rfl
  have c2 : c * c = 1 := cc_sq φ
  obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hl.pos
  have y00 : y0 ≠ 0 := by
    rintro rfl; rw [zero_pow hl.ne_zero] at hy0; exact div_ne_zero a0 b0 hy0.symm
  have fin : a = b * y0 ^ l := by rw [hy0, mul_div_cancel₀ _ b0]
  refine ⟨y0, y00, fun g hg => ?_, fin⟩
  rw [hD] at hg
  obtain ⟨hgz, hgF⟩ := Subgroup.mem_inf.1 hg
  by_cases hcF : c ∈ Gal F
  · have cy : c y0 = y0 := by
      have cb : c b = b := hb c (by rw [hD]; exact ⟨Subgroup.mem_zpowers c, hcF⟩)
      have ca : c a = a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hcF a ha
      set w := c y0 / y0 with hw
      have w1 : w ^ l = 1 := by
        rw [hw, div_pow, ← map_pow, hy0, map_div₀, ca, cb, div_self (div_ne_zero a0 b0)]
      have cw : c w = w := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hcF w (hμ w w1)
      have cyw : c y0 = w * y0 := by rw [hw, div_mul_cancel₀ _ y00]
      have ww : w * w = 1 := by
        have e : (c * c) y0 = y0 := by rw [c2]; rfl
        rw [AlgEquiv.mul_apply, cyw, map_mul, cw, cyw, ← mul_assoc] at e
        exact mul_right_cancel₀ y00 (e.trans (one_mul y0).symm)
      suffices h : w = 1 by rw [cyw, h, one_mul]
      rcases hl.eq_two_or_odd' with h2 | ⟨k, hk⟩
      · subst h2
        rcases mul_self_eq_one_iff.1 ww with h | h
        · exact h
        exfalso
        have e1 : φ (c y0) = star (φ y0) := cc_spec φ y0
        rw [cyw, h, neg_one_mul, map_neg] at e1
        have hre : (φ y0).re = 0 := by
          have := congrArg Complex.re e1
          rw [Complex.neg_re, Complex.star_def, Complex.conj_re] at this
          linarith
        have := hs rfl hcF
        rw [← hy0, map_pow, sq, Complex.mul_re, hre] at this
        nlinarith [sq_nonneg (φ y0).im]
      · have : w ^ l = w := by rw [hk, pow_succ, pow_mul, sq, ww, one_pow, one_mul]
        exact this.symm.trans w1
    have hst : Subgroup.zpowers c ≤ MulAction.stabilizer AbsGaloisRat y0 :=
      Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 cy)
    exact MulAction.mem_stabilizer_iff.1 (hst hgz)
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hgz
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have : c ^ (2 * m) = 1 := by rw [zpow_mul, zpow_two, c2, one_zpow]
      rw [this]; rfl
    · exfalso; apply hcF
      have : c ^ (2 * m + 1) = c := by rw [zpow_add, zpow_mul, zpow_two, c2, one_zpow, one_mul, zpow_one]
      rw [← this]; exact hgF

theorem int_mul (x : Qb) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : Qb) * x) := by
  have hx : IsIntegral ℚ x := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨⟨m, hm⟩, h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x hx
  refine ⟨m, nonZeroDivisors.ne_zero hm, ?_⟩
  simpa [Submonoid.smul_def, zsmul_eq_mul] using h

theorem real_key (A r X R s d2 : ℝ) (hs : s = 1 ∨ s = -1) (hr : r ≠ 0) (hX : |X - R * s * r| < 1)
    (hR : (|r| + |A|) / r ^ 2 < R) (hd : 1 ≤ d2) : 0 < s * (A + d2 * r * X) := by
  have r2 : 0 < r ^ 2 := by positivity
  have hR' : |r| + |A| < R * r ^ 2 := by rwa [div_lt_iff₀ r2] at hR
  obtain ⟨h1, h2⟩ := abs_lt.1 hX
  have hA := neg_abs_le A
  have hA' := le_abs_self A
  rcases hs with rfl | rfl
  · have hrX : R * r ^ 2 - |r| < r * X := by
      rcases lt_or_gt_of_ne hr with h | h
      · rw [abs_of_neg h]; nlinarith
      · rw [abs_of_pos h]; nlinarith
    have : 0 ≤ (d2 - 1) * (r * X) := mul_nonneg (by linarith) (by nlinarith [abs_nonneg A])
    nlinarith
  · have hrX : R * r ^ 2 - |r| < -(r * X) := by
      rcases lt_or_gt_of_ne hr with h | h
      · rw [abs_of_neg h]; nlinarith
      · rw [abs_of_pos h]; nlinarith
    have : 0 ≤ (d2 - 1) * (-(r * X)) := mul_nonneg (by linarith) (by nlinarith [abs_nonneg A])
    nlinarith

end ArtinGaloisProofs.KummerLocalPowers
