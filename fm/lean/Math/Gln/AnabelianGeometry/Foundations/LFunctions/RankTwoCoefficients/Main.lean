import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.RankTwoCoefficients.CoefficientReflection
import Gln.AnabelianGeometry.Foundations.LFunctions.RankTwoCoefficients.NormalizedEigenvalues
import Gln.AnabelianGeometry.Foundations.LFunctions.RankTwoCoefficients.CoefficientScaling
import Gln.AnabelianGeometry.Foundations.LFunctions.RankTwoCoefficients.AlgebraicIdentity
import Gln.AnabelianGeometry.Foundations.LFunctions.RankTwoCoefficients.Part02

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem bFinOf_of (hEC : EulerProductCoefficientIdentity) : BFinOf := by
  intro h1 h2 h3 hGG _hC _hE hFL _hBa hTP l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv E _ _ _ _ _ j W s hCtx sq hsq x0 hx0 M ch hx0M hH hT z
  obtain ⟨hW, hD, hsc, hs2, hs1⟩ := hCtx
  have hF := hEnv.1
  have hFP := hFL ka K hF
  choose b hb0 hb using fun x : B.HPlace ka K => exists_normalizedTrace_pow_eq_pow_add_inv_pow hTP j W s hs2 (frX x)
  have hHi : IsHecke M ch⁻¹ := by
    obtain ⟨⟨n, hn, hpow⟩, hc, hu⟩ := hH
    exact ⟨⟨n, hn, fun x => by rw [MonoidHom.inv_apply, inv_pow, hpow, inv_one]⟩,
      fun x hx => by rw [MonoidHom.inv_apply, hc x hx, inv_one],
      fun x hx1 hx2 => by rw [MonoidHom.inv_apply, hu x hx1 hx2, inv_one]⟩
  have hTi : TrivAt x0 ch⁻¹ := fun x hx => by rw [MonoidHom.inv_apply, hT x hx, inv_one]
  obtain ⟨A, hA1, hAc, hAt, hAp⟩ :=
    h1 l p hp hlp ka K g K0 om ψ pi hEnv E j W hW hD s hsc hs2 hs1 M x0 ch hx0M hx0 hH hT
  obtain ⟨A', hA1', hAc', hAt', hAp'⟩ :=
    h1 l p hp hlp ka K g K0 om ψ pi hEnv E j W hW hD s hsc hs2 hs1 M x0 ch⁻¹ hx0M hx0 hHi hTi
  have hA' := h2 l p hp hlp ka K g K0 om ψ pi hEnv E j W s ⟨hW, hD, hsc, hs2, hs1⟩ M x0 ch hx0M
    hx0 hH hT A A' ⟨hA1, hAc, hAt, hAp⟩ ⟨hA1', hAc', hAt', hAp'⟩
  have hpr := h3 l p hp hlp ka K g K0 om ψ pi hEnv E j W s ⟨hW, hD, hsc, hs2, hs1⟩ M x0 ch hx0M
    hx0 hH hT A ⟨hA1, hAc, hAt, hAp⟩
  obtain ⟨hNC, hGs⟩ := hGG l p hp hlp ka K g K0 om ψ pi hEnv M ch hH
  rw [hNC] at hAt'
  have hcf := npoFinOfS_cf hEC hF hFP pi (HeckeConductorPlaces M ch) (y0 j W s) ch b hb0 hb A hAt
  have hcf' := npoFinOfS_cf hEC hF hFP pi (HeckeConductorPlaces M ch) (y0 j W s) ch⁻¹ b hb0 hb A' hAt'
  rw [cf_laW_eq_pow_mul_cf sq hsq _ pi ch, cf_laW_eq_pow_mul_cf sq hsq _ pi ch⁻¹, hcf, hcf']
  have hq0 : (Nat.card ka : EllAdicAlgClosure l) ≠ 0 := by
    have : 0 < Nat.card ka := Nat.card_pos
    exact_mod_cast this.ne'
  have hs0 : sq ≠ 0 := by
    rintro rfl
    apply hq0
    rw [← hsq]
    ring
  have hqz : ∀ k : ℤ, (Nat.card ka : EllAdicAlgClosure l) ^ k = sq ^ (2 * k) := by
    intro k
    rw [← hsq, ← zpow_natCast, ← zpow_mul]
    norm_cast
  have hAne : ∀ a ∈ A, a ≠ 0 := fun a ha h => by
    have := hA1 a ha
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hev : Even A.card := by
    have : Even (A.card : ℤ) := ⟨cC g M ch, by rw [hAc]; ring⟩
    exact_mod_cast this
  have hN : (A.card : ℤ) = 2 * (2 * g - 2 + (fD (HeckeConductorPlaces M ch)).deg) := by rw [hAc]; rfl
  have href := prodOneSubCoeffInt_map_div_reflect (Nat.card ka : EllAdicAlgClosure l) hq0 A hAne
  rw [← hA', hev.neg_one_pow] at href
  simp only [one_mul, hN] at href
  have hcard' : (A'.card : ℤ) = 2 * (2 * g - 2 + (fD (HeckeConductorPlaces M ch)).deg) := by
    rw [hA', Multiset.card_map, hN]
  set N : ℤ := 2 * (2 * g - 2 + (fD (HeckeConductorPlaces M ch)).deg) with hNdef
  by_cases hz0 : z < 0
  · rw [prodOneSubCoeffInt, if_pos hz0, prodOneSubCoeffInt_high A' (N - z) (by omega)]
    ring
  by_cases hzN : N < z
  · rw [prodOneSubCoeffInt_high A z (by omega), prodOneSubCoeffInt, if_pos (show N - z < 0 by omega)]
    ring
  replace hz0 : 0 ≤ z := by omega
  replace hzN : z ≤ N := by omega
  rw [← zpow_natCast sq z.toNat, Int.toNat_of_nonneg hz0, ← zpow_natCast sq (N - z).toNat,
    Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ N - z), hqz, hqz, hNdef]
  apply rankTwo_functionalEquation_rescale_identity sq _ _ _ _ A.prod z g (fD (HeckeConductorPlaces M ch)).deg hs0
  · rw [hpr, epC, hqz]
  · rw [hGs, hqz]
  · rw [href z, hqz]

end FunctionFieldLFunctionRoots
end G
end PadicSections
