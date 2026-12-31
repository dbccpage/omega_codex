import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.Openness
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.MovingDivisor
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem OOpPar_unif (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hDI : DerivIntegralOfIntegralOn k F) (hDt : DUniformizerNeZeroOn k F) {t : F} (hdt : dd (k := k) t ≠ 0)
    {K : HDiv k F} (hK : FormDivIs (dd (k := k) t) K) {Q : HPlace k F} (hKQ : K Q = 0)
    {s : F} (hs : Q.1.valuation s < 1) (hds : dd (k := k) s = dd (k := k) t) : IsUnif Q s := by
  obtain ⟨u, hu⟩ := hU Q
  have hu0 : u ≠ 0 := ne_zero_of_isUnif₁₄ hu
  obtain ⟨h, hh, -⟩ := ((hK (-K)).2 (by simp)) Q u hu
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hdt (by rw [hh, zero_smul])
  have hord := BOrdRegOutB_ord hU hD hDI hDt hK hu hh hh0
  have hvh : Q.1.valuation h = 1 := by
    rw [valuation_eq_zpow_placeOrder₂ hU hD hh0 Q hu, hord, hKQ, zpow_zero]
  refine ⟨hs, fun a ha => ?_⟩
  suffices hus : Q.1.valuation u ≤ Q.1.valuation s from (hu.2 a ha).trans hus
  by_contra hlt
  push Not at hlt
  have hvu := isUnif_valuation_pos₃ hu
  have h1 : Q.1.valuation (s / u) < 1 := by
    rw [map_div₀, div_lt_one₀ hvu]; exact hlt
  have h2 : Q.1.valuation (s / u) ≤ Q.1.valuation u := hu.2 _ h1
  have hgv : Q.1.valuation (s / u / u) ≤ 1 := by
    rw [map_div₀ _ (s / u), div_le_one₀ hvu]; exact h2
  have hsg : s = u ^ 2 * (s / u / u) := by field_simp
  obtain ⟨g', hg', hg'v⟩ := hDI Q u hu (s / u / u) hgv
  have e : dd (k := k) t = (u * (u * g' + (s / u / u + s / u / u))) • dd (k := k) u := by
    rw [← hds]
    conv_lhs => rw [hsg]
    have hdg : KaehlerDifferential.D k F (s / u / u) = g' • KaehlerDifferential.D k F u := hg'
    simp only [dd, Derivation.leibniz, Derivation.leibniz_pow, hdg]
    module
  have hx := BOrdRegOutA_coef (hDt Q u hu) hh e
  have hmu : u ∈ Q.1 := (Q.1.valuation_le_one_iff u).1 hu.1.le
  have hmg : s / u / u ∈ Q.1 := (Q.1.valuation_le_one_iff _).1 hgv
  have hmg' : g' ∈ Q.1 := (Q.1.valuation_le_one_iff _).1 hg'v
  have hmx : u * g' + (s / u / u + s / u / u) ∈ Q.1 :=
    Q.1.add_mem _ _ (Q.1.mul_mem _ _ hmu hmg') (Q.1.add_mem _ _ hmg hmg)
  have hvx := (Q.1.valuation_le_one_iff _).2 hmx
  have : Q.1.valuation h < 1 := by
    rw [hx, map_mul]
    calc Q.1.valuation u * Q.1.valuation (u * g' + (s / u / u + s / u / u))
        ≤ Q.1.valuation u * 1 := by gcongr
      _ = Q.1.valuation u := mul_one _
      _ < 1 := hu.1
  rw [hvh] at this
  exact lt_irrefl _ this

theorem OOpPar_fin [IsAlgClosed k] (hF : IsFunField k F)
    (hDI : DerivIntegralOfIntegralOn k F) (hDt : DUniformizerNeZeroOn k F) (t : F) (hdt : dd (k := k) t ≠ 0) :
    {Q : HPlace k F | ¬ ∃ c : k, IsUnif Q (t - algebraMap k F c)}.Finite := by
  classical
  obtain ⟨-, hU, hD, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨K, hK⟩ := PadicSections.V.exists_form_divisor k F hF _ hdt
  have hKd : FormDivIs (dd (k := k) t) K := fun E => (hK E).trans neg_le_iff_add_nonneg'
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hdt (by simp [dd])
  obtain ⟨D, hDt0⟩ := hD t ht0
  refine Set.Finite.subset (K.support ∪ D.support).finite_toSet fun Q hQ => ?_
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff]
  by_contra hn
  push Not at hn
  have htQ : t ∈ Q.1 := (placeOrder_nonneg_iff_mem hU hD ht0 Q).1 (by rw [placeOrder_eq_of_isDivOf hU hDt0]; omega)
  obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hF Q htQ
  exact hQ ⟨c, OOpPar_unif hU hD hDI hDt hdt hKd hn.1 hc (differential_sub_algebraMap t c)⟩

end

def LocalFormsCharZero : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharP k 0]
  [Field F] [Algebra k F], IsFunField k F → DerivIntegralOfIntegralOn k F ∧ DUniformizerNeZeroOn k F

theorem OOpPar_charP : ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
    [Field F] [Algebra k F], p.Prime → IsFunField k F → ∀ t : F, dd (k := k) t ≠ 0 →
    {Q : HPlace k F | ¬ ∃ c : k, IsUnif Q (t - algebraMap k F c)}.Finite := by
  intro p k F _ _ _ _ _ hp hF t hdt
  exact OOpPar_fin hF (PadicSections.Y.derivIntegralOfIntegral_holds p k F hp hF)
    (PadicSections.Y.uniformizer_differential_ne_zero_universe_zero p k F hp hF) t hdt

theorem cofiniteShiftIsParameter_of (h0 : LocalFormsCharZero) : CofiniteShiftIsParameter := by
  intro k F _ _ _ _ hF t hdt
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · exact OOpPar_charP (ringChar k) k F hp hF t hdt
  · have : CharP k 0 := hp ▸ ringChar.charP k
    obtain ⟨hDI, hDt⟩ := h0 k F hF
    exact OOpPar_fin hF hDI hDt t hdt

end G
end PadicSections
end
