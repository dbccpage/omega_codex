import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscProductStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

section L

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem valuation_eq_of_isUnif_of_isUnif {V : HPlace E F} {a b : F} (ha : IsUnif V a) (hb : IsUnif V b) :
    V.1.valuation a = V.1.valuation b :=
  le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

omit [Algebra E F] in
theorem prod_zpow_eq_zpow_sum_of_ne_zero₂ {Γ : Type} [CommGroupWithZero Γ] {ι : Type} (s : Finset ι) {γ : Γ}
    (hγ : γ ≠ 0) (e : ι → ℤ) :
    ∏ p ∈ s, γ ^ e p = γ ^ (∑ p ∈ s, e p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hγ]

open Classical in
theorem valuation_sub_const_on_residueDisc (hU : DiscParameterShiftIsUniformizer) (hD : Api_Disc5G.{0}) (hC : ClosedRk1G E O)
    (hR : PerfectField (IsLocalRing.ResidueField O)) (G : GoodRed E O F Fb) (hN : G.NoDefect)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) (hW : W.deg = 1) (s : F) (hs : s ∈ G.discRing2 W)
    (hsu : IsUnif W (G.red s)) (P : HPlace E F) (hP : P.deg = 1) (hPW : G.RedAt P W) (c : E)
    (hc : IsValueAtPlace P s c) (V : HPlace E F) (hV : V.deg = 1) (hVW : G.RedAt V W) (π : F)
    (hπ : IsUnif V π) :
    V.1.valuation (s - algebraMap E F c) = V.1.valuation π ^ (if P = V then (1 : ℤ) else 0) := by
  by_cases hPV : P = V
  · subst hPV
    rw [if_pos rfl, zpow_one]
    exact valuation_eq_of_isUnif_of_isUnif (hU E O F Fb hC hR G hN W hW s hs hsu P hP hPW c hc) hπ
  · rw [if_neg hPV, zpow_zero]
    obtain ⟨io, hio, -⟩ := hD E O F Fb hC hR G hN W hW s hs hsu
    obtain ⟨hcO, hc1, -⟩ := hio.2.2.2.1 P hP hPW c hc
    have hle : V.1.valuation (s - algebraMap E F c) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]
      exact V.1.sub_mem (hs.2.2 V hVW) (V.2.1 c)
    refine le_antisymm hle (not_lt.1 fun hlt => hPV ?_)
    exact (hio.2.2.2.2 c hcO hc1).2 P V hP hV hPW hVW hc hlt

theorem place_ne_of_redAt_ne (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) {P V : HPlace E F}
    (hV : V.deg = 1) {W W' : HPlace (IsLocalRing.ResidueField O) Fb} (hPW : G.RedAt P W)
    (hVW : G.RedAt V W') (hne : W ≠ W') : P ≠ V := by
  rintro rfl
  exact hne ((h P hV).2 W W' hPW hVW)

theorem redAt_redPt_and_deg_eq_one (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (P0 : HPlace E F)
    (hP0 : P0.deg = 1) : G.RedAt P0 (G.redPt2 h P0 hP0) ∧ (G.redPt2 h P0 hP0).deg = 1 :=
  (h P0 hP0).1.choose_spec

open Classical in
theorem valuation_one_sub_mul_inv_parameter (hU : DiscParameterShiftIsUniformizer) (hD : Api_Disc5G.{0}) (hC : ClosedRk1G E O)
    (hR : PerfectField (IsLocalRing.ResidueField O)) (G : GoodRed E O F Fb) (hN : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (P0 : HPlace E F) (hP0 : P0.deg = 1) (t : F)
    (ht : t ∈ G.discRing2 (G.redPt2 h P0 hP0)) (htu : IsUnif (G.redPt2 h P0 hP0) (G.red t))
    (ht0 : IsValueAtPlace P0 t 0) (Q : HPlace E F) (hQ : Q.deg = 1)
    (hQW : G.RedAt Q (G.redPt2 h P0 hP0)) (x : E) (hx : IsValueAtPlace Q t x) (V : HPlace E F)
    (hV : V.deg = 1) (hVW : G.RedAt V (G.redPt2 h P0 hP0)) (π : F) (hπ : IsUnif V π) :
    V.1.valuation (1 - algebraMap E F x * t⁻¹) = V.1.valuation π ^
      ((if Q = V then (1 : ℤ) else 0) - (if P0 = V then 1 else 0)) := by
  have hW := (redAt_redPt_and_deg_eq_one G h P0 hP0).2
  have hPW := (redAt_redPt_and_deg_eq_one G h P0 hP0).1
  have hu0 := hU E O F Fb hC hR G hN _ hW t ht htu P0 hP0 hPW 0 ht0
  have ht0' : t ≠ 0 := by
    intro h0
    have h1 := Voc_unif_ne_zero P0 hu0
    rw [h0, map_zero, sub_zero, map_zero] at h1
    exact h1 rfl
  have e : 1 - algebraMap E F x * t⁻¹ = (t - algebraMap E F x) * t⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ ht0']
  have e2 : V.1.valuation t = V.1.valuation π ^ (if P0 = V then (1 : ℤ) else 0) := by
    have h1 := valuation_sub_const_on_residueDisc hU hD hC hR G hN _ hW t ht htu P0 hP0 hPW 0 ht0 V hV hVW π hπ
    rwa [map_zero, sub_zero] at h1
  rw [e, map_mul, map_inv₀, valuation_sub_const_on_residueDisc hU hD hC hR G hN _ hW t ht htu Q hQ hQW x hx V hV hVW π hπ,
    e2, zpow_sub₀ (Voc_unif_ne_zero V hπ), div_eq_mul_inv]

open Classical in
theorem valuation_one_sub_mul_inv_sub_const (hU : DiscParameterShiftIsUniformizer) (hD : Api_Disc5G.{0}) (hC : ClosedRk1G E O)
    (hR : PerfectField (IsLocalRing.ResidueField O)) (G : GoodRed E O F Fb) (hN : G.NoDefect)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) (hW : W.deg = 1) (u : F) (hu : u ∈ G.discRing2 W)
    (huu : IsUnif W (G.red u)) (A B : HPlace E F) (hA : A.deg = 1) (hB : B.deg = 1)
    (hAW : G.RedAt A W) (hBW : G.RedAt B W) (α β : E) (hα : IsValueAtPlace A u α)
    (hβ : IsValueAtPlace B u β) (V : HPlace E F) (hV : V.deg = 1) (hVW : G.RedAt V W) (π : F)
    (hπ : IsUnif V π) :
    V.1.valuation (1 - algebraMap E F (α - β) * (u - algebraMap E F β)⁻¹) = V.1.valuation π ^
      ((if A = V then (1 : ℤ) else 0) - (if B = V then 1 else 0)) := by
  have hb := hU E O F Fb hC hR G hN W hW u hu huu B hB hBW β hβ
  have hb0 : u - algebraMap E F β ≠ 0 := by
    intro h0
    have h1 := Voc_unif_ne_zero B hb
    rw [h0, map_zero] at h1
    exact h1 rfl
  have e : 1 - algebraMap E F (α - β) * (u - algebraMap E F β)⁻¹ =
      (u - algebraMap E F α) * (u - algebraMap E F β)⁻¹ := by
    have e1 : u - algebraMap E F α = (u - algebraMap E F β) - algebraMap E F (α - β) := by
      rw [map_sub]; ring
    rw [e1, sub_mul, mul_inv_cancel₀ hb0]
  rw [e, map_mul, map_inv₀, valuation_sub_const_on_residueDisc hU hD hC hR G hN W hW u hu huu A hA hAW α hα V hV hVW π hπ,
    valuation_sub_const_on_residueDisc hU hD hC hR G hN W hW u hu huu B hB hBW β hβ V hV hVW π hπ,
    zpow_sub₀ (Voc_unif_ne_zero V hπ), div_eq_mul_inv]

end L

open Classical in
theorem discProductValuations_of_parameterShift (hU : DiscParameterShiftIsUniformizer) (hD : Api_Disc5G.{0}) : DiscProductValuations := by
  intro E _ O F _ _ Fb _ _ hC hR G hN h g P0 hP0 t hinj ht htu ht0 m n Q x m' n' A B W u α β
    hQd hQr hQv hAB hWu hαβ f hf hfD W' V hVW'
  have : IsAlgClosed E := hC.1
  have hBs := CBaseT_base E F G.fun_F
  have hV : V.deg = 1 := hBs.2.2.2.2.2.1 V
  obtain ⟨π, hπ⟩ := hBs.2.1 V
  have hπ0 := Voc_unif_ne_zero V hπ
  have h1 : ∀ p : Fin m × Fin g, V.1.valuation ((1 - algebraMap E F (x p.1 p.2) * (t p.2)⁻¹) ^
      (if G.redPt2 h (P0 p.2) (hP0 p.2) = W' then n p.1 else 0)) = V.1.valuation π ^
        (n p.1 * ((if Q p.1 p.2 = V then (1 : ℤ) else 0) - (if P0 p.2 = V then 1 else 0))) := by
    intro p
    rw [map_zpow₀]
    by_cases hw : G.redPt2 h (P0 p.2) (hP0 p.2) = W'
    · rw [if_pos hw]
      subst hw
      rw [valuation_one_sub_mul_inv_parameter hU hD hC hR G hN h (P0 p.2) (hP0 p.2) (t p.2) (ht p.2) (htu p.2) (ht0 p.2)
        (Q p.1 p.2) (hQd _ _) (hQr _ _) _ (hQv _ _) V hV hVW' π hπ, ← zpow_mul, mul_comm]
    · rw [if_neg hw, zpow_zero]
      have hq : Q p.1 p.2 ≠ V := place_ne_of_redAt_ne G h hV (hQr _ _) hVW' hw
      have hp : P0 p.2 ≠ V := place_ne_of_redAt_ne G h hV (redAt_redPt_and_deg_eq_one G h _ _).1 hVW' hw
      rw [if_neg hq, if_neg hp, sub_zero, mul_zero, zpow_zero]
  have h2 : ∀ j : Fin m', V.1.valuation ((1 - algebraMap E F (α j - β j) *
      (u j - algebraMap E F (β j))⁻¹) ^ (if W j = W' then n' j else 0)) = V.1.valuation π ^
        (n' j * ((if A j = V then (1 : ℤ) else 0) - (if B j = V then 1 else 0))) := by
    intro j
    rw [map_zpow₀]
    by_cases hw : W j = W'
    · rw [if_pos hw]
      subst hw
      rw [valuation_one_sub_mul_inv_sub_const hU hD hC hR G hN (W j) (hWu j).1 (u j) (hWu j).2.1 (hWu j).2.2 (A j) (B j)
        (hAB j).1 (hAB j).2.1 (hAB j).2.2.1 (hAB j).2.2.2 (α j) (β j) (hαβ j).1 (hαβ j).2 V hV hVW'
        π hπ, ← zpow_mul, mul_comm]
    · rw [if_neg hw, zpow_zero]
      have ha : A j ≠ V := place_ne_of_redAt_ne G h hV (hAB j).2.2.1 hVW' hw
      have hb : B j ≠ V := place_ne_of_redAt_ne G h hV (hAB j).2.2.2 hVW' hw
      rw [if_neg ha, if_neg hb, sub_zero, mul_zero, zpow_zero]
  rw [hfD V π hπ, map_mul, map_prod, map_prod]
  simp only [h1, h2]
  rw [prod_zpow_eq_zpow_sum_of_ne_zero₂ _ hπ0, prod_zpow_eq_zpow_sum_of_ne_zero₂ _ hπ0, ← zpow_add₀ hπ0]
  congr 1
  simp only [Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Finsupp.sub_apply, Finsupp.single_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

end V
end G
end PadicSections
