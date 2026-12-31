import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.MatchingOrders

namespace PadicSections
namespace G

open PadicSections.B

theorem zpow_le_max_one_zpow_iff {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (h0 : 0 < γ)
    (h1 : γ < 1) (m n : ℤ) : γ ^ m ≤ max 1 (γ ^ n) ↔ min 0 n ≤ m := by
  have hanti := zpow_right_strictAnti₀ h0 h1
  have hmax : max 1 (γ ^ n) = γ ^ (min 0 n) := by
    rcases le_total 0 n with h | h
    · rw [min_eq_left h, zpow_zero, max_eq_left]
      rw [← zpow_zero γ]; exact hanti.antitone h
    · rw [min_eq_right h, max_eq_right]
      rw [← zpow_zero γ]; exact hanti.antitone h
  rw [hmax, hanti.le_iff_ge]

theorem isDivOf_pow₄ {k F : Type} [Field k] [Field F] [Algebra k F] {f : F} {D : HDiv k F}
    (hf : IsDivOf k F f D) (n : ℕ) : IsDivOf k F (f ^ n) (n • D) := fun V t ht => by
  rw [map_pow, hf V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

variable {k L k' L' L₁ L₁' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L']
  [Algebra k' L'] [Field L₁] [Field L₁'] [Algebra L L₁] [Algebra L' L₁'] [Algebra k L₁]
  [Algebra k' L₁'] [IsScalarTower k L L₁] [IsScalarTower k' L' L₁']
  {l : ℕ} {be : HPlace k L ≃ HPlace k' L'} {be₁ : HPlace k L₁ ≃ HPlace k' L₁'} {h : L}
  {E : HDiv k L} {h' : L'} {y : L₁} {y' : L₁'}

theorem kummerGenerator_ne_algebraMap (H : KummerCoverMatchHypotheses l be be₁ h E h' y y') (b : k) : y ≠ algebraMap k L₁ b := by
  intro hyb
  have hh : h = algebraMap k L (b ^ l) := by
    apply (algebraMap L L₁).injective
    rw [← H.hy, hyb, ← map_pow, IsScalarTower.algebraMap_apply k L L₁]
  haveI := H.ne
  by_cases hb : b = 0
  · rw [hb, zero_pow H.prime.ne_zero, map_zero] at hh
    exact ne_zero_of_isDivOf₃ H.u H.hE hh
  · have h0 : IsDivOf k L h 0 := by rw [hh]; exact isDivOf_algebraMap_zero₃ (pow_ne_zero _ hb)
    exact H.E0 (isDivOf_unique₄ H.u H.hE h0)

theorem kummerRoot_divisor_eq_push (H : KummerCoverMatchHypotheses l be be₁ h E h' y y') {Dy : HDiv k L₁} (hDy : IsDivOf k L₁ y Dy)
    {Dy' : HDiv k' L₁'} (hDy' : IsDivOf k' L₁' y' Dy') : Dy' = DivisorPushforward be₁ Dy := by
  have h1 := divisor_algebraMap_eq_divisorPushforward H H.hE H.hE' (by rw [← H.hy]; exact isDivOf_pow₄ hDy l)
    (by rw [← H.hy']; exact isDivOf_pow₄ hDy' l)
  rw [map_nsmul] at h1
  ext W
  have := congrArg (fun D => D W) h1
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast H.prime.ne_zero) this


theorem exists_isDivOf_generator_sub_const_pushforward (H : KummerCoverMatchHypotheses l be be₁ h E h' y y') {ζ' : k'} (hζ' : IsPrimitiveRoot ζ' l)
    (a : k) {D : HDiv k L₁} (hD : IsDivOf k L₁ (y - algebraMap k L₁ a) D) :
    ∃ c' : k', IsDivOf k' L₁' (y' - algebraMap k' L₁' c') (DivisorPushforward be₁ D) := by
  have hsub : y - algebraMap k L₁ a ≠ 0 := sub_ne_zero.2 (kummerGenerator_ne_algebraMap H a)
  obtain ⟨f', hf'0, hf'⟩ := (H.principal_iff_push D).1 ⟨_, hsub, hD⟩
  have hy0 : y ≠ 0 := by simpa using kummerGenerator_ne_algebraMap H 0
  have hy'0 : y' ≠ 0 := by
    rintro rfl
    have hy2 := H.hy'
    rw [zero_pow H.prime.ne_zero] at hy2
    haveI := H.ne'
    exact ne_zero_of_isDivOf₃ H.u' H.hE' ((_root_.map_eq_zero_iff _ (algebraMap L' L₁').injective).1
      hy2.symm)
  obtain ⟨Dy, hDy⟩ := H.dv₁ y hy0
  obtain ⟨Dy', hDy'⟩ := H.dv₁' y' hy'0
  have hmatch := kummerRoot_divisor_eq_push H hDy hDy'
  have hbound : ∀ W' : HPlace k' L₁', W'.1.valuation f' ≤ max 1 (W'.1.valuation y') := by
    intro W'
    rw [← be₁.apply_symm_apply W']
    set W := be₁.symm W'
    obtain ⟨t₁, ht₁⟩ := H.u₁ W
    obtain ⟨t₁', ht₁'⟩ := H.u₁' (be₁ W)
    have hγ := zero_lt_iff.2 (Voc_unif_ne_zero W ht₁)
    have hγ' := zero_lt_iff.2 (Voc_unif_ne_zero (be₁ W) ht₁')
    have hW : W.1.valuation (y - algebraMap k L₁ a) ≤ max 1 (W.1.valuation y) := by
      refine le_trans (Valuation.map_sub _ _ _) (max_le (le_max_right _ _) ?_)
      exact le_trans ((ValuationSubring.valuation_le_one_iff _ _).2 (W.2.1 a)) (le_max_left _ _)
    rw [hD W t₁ ht₁, hDy W t₁ ht₁, zpow_le_max_one_zpow_iff hγ ht₁.1] at hW
    rw [hf' (be₁ W) t₁' ht₁', hDy' (be₁ W) t₁' ht₁', hmatch, divisorPushforward_apply,
      divisorPushforward_apply, zpow_le_max_one_zpow_iff hγ' ht₁'.1]
    exact hW
  haveI := H.ne'
  obtain ⟨a', b', hab⟩ := exists_eq_const_add_const_mul_of_valuation_le_max H.u' H.u₁' H.dv' H.dv₁' H.L0₁' H.prime H.lk' hζ' H.hy'
    H.dim' H.hE' (isReducedDivisor_divisorPushforward H.red) (divisorPushforward_ne_zero H.E0) hbound
  have hb' : b' ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, add_zero] at hab
    have ha' : a' ≠ 0 := by rintro rfl; exact hf'0 (by rw [hab, map_zero])
    have h0 : DivisorPushforward be₁ D = 0 := isDivOf_unique₄ H.u₁' hf' (by rw [hab]; exact isDivOf_algebraMap_zero₃ ha')
    have hD0 : D = 0 := by
      by_contra hne; exact divisorPushforward_ne_zero hne h0
    rw [hD0] at hD
    obtain ⟨c0, hc0⟩ := exists_eq_const_of_valuation_le_one H.L0₁ (z := y - algebraMap k L₁ a) (fun W => by
      obtain ⟨t, ht⟩ := H.u₁ W
      rw [hD W t ht]; simp)
    exact kummerGenerator_ne_algebraMap H (c0 + a) (by rw [map_add, ← hc0]; ring)
  refine ⟨-(a' / b'), ?_⟩
  have heq : y' - algebraMap k' L₁' (-(a' / b')) = algebraMap k' L₁' b'⁻¹ * f' := by
    rw [hab, map_neg, map_div₀, map_inv₀]
    have : algebraMap k' L₁' b' ≠ 0 := (_root_.map_ne_zero _).2 hb'
    field_simp
    ring
  rw [heq]
  exact isDivOf_algebraMap_mul (inv_ne_zero hb') hf'

end G
end PadicSections
