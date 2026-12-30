import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.LocalCoefficients

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem BOrdRegOutB_ord (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hDI : DerivIntegralOfIntegralOn k F) (hDt : DUniformizerNeZeroOn k F) {ω : KaehlerDifferential k F} {Z : HDiv k F}
    (hZ : FormDivIs ω Z) {V : HPlace k F} {t : F} (ht : IsUnif V t) {h : F}
    (hω : ω = h • dd (k := k) t) (hh : h ≠ 0) : PlaceOrder₂ V h = Z V := by
  have hin : FormIn (-Z) ω := (hZ (-Z)).2 (by simp)
  have hval := valuation_eq_zpow_placeOrder₂ hU hD hh V ht
  have key : ∀ m n : ℤ, V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
    fun m n => zpow_le_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos₃ ht) ht.1
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hF : FormIn (-Z - Finsupp.single V 1) ω := by
      intro V' t' ht'
      by_cases hV : V' = V
      · subst hV
        obtain ⟨c, hc, hcv⟩ := BOrdRegOutA_chg hDI hDt ht ht'
        refine ⟨h * c, by rw [hω, hc, mul_smul], ?_⟩
        rw [map_mul, hcv, mul_one, hval, ← valuation_eq_of_isUnif₇ ht ht', key]
        simp only [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
          Finsupp.single_eq_same]
        omega
      · obtain ⟨h0, e0, v0⟩ := hin V' t' ht'
        refine ⟨h0, e0, ?_⟩
        have : (Finsupp.single V (1 : ℤ)) V' = 0 := by
          exact Finsupp.single_eq_of_ne hV
        simpa [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply, this] using v0
    have h0 := (hZ _).1 hF V
    simp at h0 <;> omega
  · obtain ⟨h0, e0, v0⟩ := hin V t ht
    have : h0 = h := BOrdRegOutA_coef (hDt V t ht) e0 hω
    subst this
    rw [hval, key] at v0
    simpa using v0

end
end G
end PadicSections
