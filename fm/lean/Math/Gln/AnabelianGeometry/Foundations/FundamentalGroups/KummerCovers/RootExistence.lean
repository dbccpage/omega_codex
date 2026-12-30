import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.Ramification
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.RootOrder
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.PlacesBelow
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.MatchingOrders
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k F F₁ : Type} [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]

theorem valuation_algebraMap_eq_zpow₂ {V : HPlace k F} {W : HPlace k F₁} (hO : PlaceLiesOver₂ W V) {t g : F}
    (ht : IsUnif V t) {n : ℤ} (hg : V.1.valuation g = V.1.valuation t ^ n) :
    W.1.valuation (algebraMap F F₁ g) = W.1.valuation (algebraMap F F₁ t) ^ n := by
  have ht0 : t ≠ 0 := PadicSections.H.uniformizer_ne_zero₇ ht
  have hvt : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hu : V.1.valuation (g * t ^ (-n)) = 1 := by
    rw [map_mul, map_zpow₀, hg, ← zpow_add₀ hvt, add_neg_cancel, zpow_zero]
  have h1 := valuation_algebraMap_eq_one_of_liesOver hO hu
  have hg' : g = g * t ^ (-n) * t ^ n := by
    rw [mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
  have e : algebraMap F F₁ g = algebraMap F F₁ (g * t ^ (-n)) * (algebraMap F F₁ t) ^ n := by
    rw [← map_zpow₀, ← map_mul, ← hg']
  rw [e, map_mul, h1, one_mul, map_zpow₀]

end

theorem gLCovCore : KummerRootInPartnerCover := by
  intro k F F₁ k' F' F₁' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF hF₁ hF' hF₁' l hl hlk hlk' hdim hdim'
    be be₁ hov hprin₁ h E hh0 hE hred y hy h' hE' h'' D'' hh''0 hD'' hram y'' hy''
  obtain ⟨-, hu₁, hdv₁, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F₁ hF₁
  obtain ⟨-, hu', -, -, hinf', -, -⟩ := PadicSections.V.CBaseT_base k' F' hF'
  obtain ⟨-, hu₁', -, hL₁', -, -, -⟩ := PadicSections.V.CBaseT_base k' F₁' hF₁'
  have : Nonempty (HPlace k' F') := hinf'.nonempty
  have hfd : FiniteDimensional F F₁ := Module.finite_of_finrank_pos (by rw [hdim]; exact hl.pos)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero, eq_comm, map_eq_zero] at hy
    exact hh0 hy
  have hh'0 : h' ≠ 0 := ne_zero_of_isDivOf₃ hu' hE'
  obtain ⟨Dy, hDy⟩ := hdv₁ y hy0
  obtain ⟨z, hz0, hz⟩ := (hprin₁ Dy).1 ⟨y, hy0, hDy⟩
  have key : ∀ (W' : HPlace k' F₁') (t₁ : F₁'), IsUnif W' t₁ →
      W'.1.valuation (z ^ l) = W'.1.valuation (algebraMap F' F₁' h') := by
    intro W' t₁ ht₁
    set W := be₁.symm W' with hW
    have hWW : be₁ W = W' := by rw [hW, Equiv.apply_symm_apply]
    obtain ⟨V, hO⟩ := gLCovUnder k F F₁ hfd W
    have hO' : PlaceLiesOver₂ W' (be V) := hWW ▸ (hov V W).1 hO
    obtain ⟨tW, htW⟩ := hu₁ W
    have hDyW : Dy W = E V := by
      apply valuation_unif_zpow_inj₂ htW
      rw [← hDy W tW htW]
      exact gLCovOrdY k F F₁ hF hF₁ l hl hdim h y hh0 hy E hE hred V W hO tW htW
    have hzv : W'.1.valuation z = W'.1.valuation t₁ ^ E V := by
      rw [hz W' t₁ ht₁, ← hWW, divisorPushforward_apply, hDyW]
    obtain ⟨t', ht'⟩ := hu' (be V)
    have hh'v : (be V).1.valuation h' = (be V).1.valuation t' ^ E V := by
      rw [hE' (be V) t' ht', divisorPushforward_apply]
    rw [valuation_algebraMap_eq_zpow₂ hO' ht' hh'v, map_pow, hzv, ← zpow_natCast, ← zpow_mul]
    by_cases hEV : E V = 0
    · rw [hEV, zero_mul, zpow_zero, zpow_zero]
    · have hm := hram V hEV
      have hv'' := hD'' (be V) t' ht'
      rw [gLCovRam k' F' F₁' hF' hF₁' l hl hdim' h'' y'' hh''0 hy'' (be V) W' hO' t' t₁ ht' ht₁
        (D'' (be V)) hm hv'', ← zpow_mul, mul_comm]
  have hh'0' : algebraMap F' F₁' h' ≠ 0 := (map_ne_zero _).2 hh'0
  have hdiv0 : IsDivOf k' F₁' (z ^ l * (algebraMap F' F₁' h')⁻¹) 0 := by
    intro W' t₁ ht₁
    rw [Finsupp.zero_apply, zpow_zero, map_mul, map_inv₀, key W' t₁ ht₁]
    exact mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hh'0')
  obtain ⟨c, hc⟩ := PadicSections.V.exists_eq_const_of_isDivOf_zero hL₁' hdiv0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero, inv_eq_zero] at hc
    rcases hc with hc | hc
    · exact hz0 (pow_eq_zero_iff hl.ne_zero |>.1 hc)
    · exact hh'0' hc
  obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hl.pos
  refine ⟨algebraMap k' F₁' c₀ * z, ?_⟩
  have hzl : z ^ l = algebraMap k' F₁' c * algebraMap F' F₁' h' := by
    rw [← hc, mul_assoc, inv_mul_cancel₀ hh'0', mul_one]
  rw [mul_pow, ← map_pow, hc₀, hzl, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one,
    one_mul]

end G
end PadicSections
