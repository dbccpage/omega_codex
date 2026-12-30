import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.DivisorOfFunction
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.Basic

noncomputable section

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

private theorem exp_oneG {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (h0 : 0 < q) (h1 : q < 1) {S : ℤ} (h : q = q ^ S) : S = 1 := by
  rcases lt_trichotomy S 1 with hS | hS | hS
  · have := zpow_lt_zpow_right_of_lt_one₀ h0 h1 hS
    rw [zpow_one, ← h] at this
    exact absurd this (lt_irrefl _)
  · exact hS
  · have := zpow_lt_zpow_right_of_lt_one₀ h0 h1 hS
    rw [zpow_one, ← h] at this
    exact absurd this (lt_irrefl _)

private theorem nonneg_of_eq_zpow_of_le_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q x : Γ}
    (h0 : 0 < q) (h1 : q < 1) {n : ℤ} (h : x = q ^ n) (hx : x ≤ 1) : 0 ≤ n := by
  by_contra hn
  push Not at hn
  have := zpow_lt_zpow_right_of_lt_one₀ h0 h1 hn
  rw [zpow_zero, ← h] at this
  exact absurd hx (not_le.2 this)

private theorem pos_of_eq_zpow_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q x : Γ}
    (h0 : 0 < q) (h1 : q < 1) {n : ℤ} (h : x = q ^ n) (hx : x < 1) : 0 < n := by
  by_contra hn
  push Not at hn
  have := zpow_le_zpow_right_of_le_one₀ h0 h1.le hn
  rw [zpow_zero, ← h] at this
  exact absurd hx (not_lt.2 this)

private theorem one_neG {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (h0 : 0 < q) (h1 : q < 1) {n : ℤ} (hn : 1 ≤ n) : (1 : Γ) ≠ q ^ n := by
  intro h
  have := zpow_le_zpow_right_of_le_one₀ h0 h1.le hn
  rw [zpow_one, ← h] at this
  exact absurd h1 (not_lt.2 this)

private theorem val_oneG {F : Type} [Field F] (S : ValuationSubring F) {x : F}
    (hx : x ∈ S) (hxi : x⁻¹ ∈ S) (h0 : x ≠ 0) : S.valuation x = 1 := by
  have a := (S.valuation_le_one_iff x).2 hx
  have b := (S.valuation_le_one_iff x⁻¹).2 hxi
  have e : S.valuation x * S.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  refine le_antisymm a ?_
  calc (1 : _) = S.valuation x * S.valuation x⁻¹ := e.symm
    _ ≤ S.valuation x * 1 := by gcongr
    _ = S.valuation x := mul_one _

private theorem discUniformizer_keyG (hRU : Api_RedUnit5G.{0}) {E : Type} [Field E]
    {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
    {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (hC : ClosedRk1G E O) (hP : PerfectField (IsLocalRing.ResidueField O))
    (G : GoodRed E O F Fb) (hG : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) (V0 : HPlace E F)
    (t : F) (htu : IsUnif W (G.red t)) (u : F) (huA : u ∈ G.A)
    (hu0 : G.red u ≠ 0) (hreg : ∀ V' : HPlace E F, G.RedAt V' W → u ∈ V'.1)
    (hV : V0.deg = 1) (hVW : G.redPt2 h V0 hV = W) (hlt : V0.1.valuation u < 1) :
    ∃ D : HDiv E F, IsDivOf E F u D ∧ 1 ≤ D V0 ∧ D V0 ≤ G.redDiv2 h D W ∧
      W.1.valuation (G.red u) = W.1.valuation (G.red t) ^ (G.redDiv2 h D W) := by
  classical
  have hac := hC.1
  have hfun := G.fun_F
  have hv1 : G.A.valuation u = 1 := by
    refine le_antisymm (G.A.valuation_le_one ⟨u, huA⟩) ?_
    by_contra hlt'
    push Not at hlt'
    have h0 : G.res ⟨u, huA⟩ = 0 := (G.res_eq_zero ⟨u, huA⟩).2 hlt'
    apply hu0
    rw [V.Defs_red_mem G huA, h0]
  have hne : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨D, hD, hDdeg⟩ := F0Help_div E F hac hfun u hne
  have hRD := hRU E O F Fb hC hP G hG h u D huA hv1 hD hDdeg
  have hsum : G.redDiv2 h D W = ∑ P ∈ D.support,
      (if hP : P.deg = 1 then Finsupp.single (G.redPt2 h P hP) (D P) W else 0) := by
    unfold V.GoodRed.redDiv2
    rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs <;> simp
  have hterm : ∀ P ∈ D.support, 0 ≤ (if hP : P.deg = 1 then
      Finsupp.single (G.redPt2 h P hP) (D P) W else 0) := by
    intro P _
    split_ifs with hP
    · rw [Finsupp.single_apply]
      split_ifs with hPW
      · have hRA : G.RedAt P (G.redPt2 h P hP) := (h P hP).1.choose_spec.1
        rw [hPW] at hRA
        obtain ⟨s, hs⟩ := Y.exists_isUnif_of_isFunField₆ hfun P
        exact nonneg_of_eq_zpow_of_le_one (zero_lt_iff.2 (Voc_unif_ne_zero P hs)) hs.1 (hD P s hs)
          ((P.1.valuation_le_one_iff u).2 (hreg P hRA))
      · exact le_rfl
    · exact le_rfl
  obtain ⟨s, hs⟩ := Y.exists_isUnif_of_isFunField₆ hfun V0
  have hpos : 0 < D V0 :=
    pos_of_eq_zpow_of_lt_one (zero_lt_iff.2 (Voc_unif_ne_zero V0 hs)) hs.1 (hD V0 s hs) hlt
  have hmem : V0 ∈ D.support := Finsupp.mem_support_iff.2 hpos.ne'
  have hVterm : (if hP : V0.deg = 1 then
      Finsupp.single (G.redPt2 h V0 hP) (D V0) W else 0) = D V0 := by
    rw [dif_pos hV, hVW, Finsupp.single_apply, if_pos rfl]
  have h2 := Finset.single_le_sum hterm hmem
  rw [hVterm, ← hsum] at h2
  exact ⟨D, hD, hpos, h2, hRD W (G.red t) htu⟩


theorem discUniformizerOfReduction_of_unit_divisor_reduction (hRU : Api_RedUnit5G.{0}) : DiscUniformizerOfReduction := by
  intro E _ O F _ _ Fb _ _ hC hP G hG h W V0 hV hVW t ht htu
  classical
  have ht' : t ∈ G.A ∧ G.red t ∈ W.1 ∧ ∀ V' : HPlace E F, G.RedAt V' W → t ∈ V'.1 := ht
  obtain ⟨htA, -, htV⟩ := ht'
  have hRA : G.RedAt V0 W := by rw [← hVW]; exact (h V0 hV).1.choose_spec.1
  obtain ⟨c, hc⟩ := K.exists_const_congr_of_mem_place V0 hV (htV V0 hRA)
  have hfun := G.fun_F
  have hW0 : W.1.valuation (G.red t) ≠ 0 := Voc_unif_ne_zero W htu
  have hWpos : 0 < W.1.valuation (G.red t) := zero_lt_iff.2 hW0
  have hconst : ∀ (V' : HPlace E F) (x : E), algebraMap E F x ∈ V'.1 := fun V' x => V'.2.1 x
  by_cases hcO : c ∈ O
  · have hcA : algebraMap E F c ∈ G.A := (G.int_iff c).2 hcO
    have huA : t - algebraMap E F c ∈ G.A := G.A.sub_mem htA hcA
    set b : Fb := algebraMap (IsLocalRing.ResidueField O) Fb
      (IsLocalRing.residue O ⟨c, hcO⟩) with hb
    have hredc : G.red (algebraMap E F c) = b := by
      rw [V.Defs_red_mem G hcA]; exact G.res_const c hcO
    have hred : G.red (t - algebraMap E F c) = G.red t - b := by
      rw [V.Defs_red_mem G huA, V.Defs_red_mem G htA, ← hredc, V.Defs_red_mem G hcA, ← map_sub]
      rfl
    have hreg : ∀ V' : HPlace E F, G.RedAt V' W → t - algebraMap E F c ∈ V'.1 :=
      fun V' hV' => V'.1.sub_mem (htV V' hV') (hconst V' c)
    by_cases hb0 : b = 0
    · rw [hb0, sub_zero] at hred
      obtain ⟨D, hD, h1, h2, h3⟩ := discUniformizer_keyG hRU hC hP G hG h W V0 t htu _ huA
        (by rw [hred]; exact (Valuation.ne_zero_iff _).1 hW0) hreg hV hVW hc
      rw [hred] at h3
      have hn := exp_oneG hWpos htu.1 h3
      have hD1 : D V0 = 1 := by omega
      obtain ⟨s, hs⟩ := Y.exists_isUnif_of_isFunField₆ hfun V0
      have hv : V0.1.valuation (t - algebraMap E F c) = V0.1.valuation s := by
        rw [hD V0 s hs, hD1, zpow_one]
      exact ⟨c, hc, fun a ha => by rw [hv]; exact hs.2 a ha⟩
    · exfalso
      have hbv : W.1.valuation b = 1 := by
        refine val_oneG W.1 (by rw [hb]; exact W.2.1 _) ?_ hb0
        rw [hb, ← map_inv₀]; exact W.2.1 _
      have hv1 : W.1.valuation (G.red t - b) = 1 := by
        rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hbv]; exact htu.1), hbv]
      obtain ⟨D, hD, h1, h2, h3⟩ := discUniformizer_keyG hRU hC hP G hG h W V0 t htu _ huA
        (by rw [hred]; intro h0; rw [h0, map_zero] at hv1; exact zero_ne_one hv1) hreg hV hVW hc
      rw [hred, hv1] at h3
      exact one_neG hWpos htu.1 (h1.trans h2) h3
  · exfalso
    have hc0 : c ≠ 0 := fun h0 => hcO (h0 ▸ O.zero_mem)
    have hciO : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hcO
    have hciA : algebraMap E F c⁻¹ ∈ G.A := (G.int_iff _).2 hciO
    have hcilt : G.A.valuation (algebraMap E F c⁻¹) < 1 := by
      by_contra hge
      push Not at hge
      have he : G.A.valuation (algebraMap E F c⁻¹) = 1 :=
        le_antisymm ((G.A.valuation_le_one_iff _).2 hciA) hge
      apply hcO
      refine (G.int_iff c).1 ((G.A.valuation_le_one_iff _).1 ?_)
      have : algebraMap E F c = (algebraMap E F c⁻¹)⁻¹ := by rw [map_inv₀, inv_inv]
      rw [this, map_inv₀, he, inv_one]
    have hredci : G.red (algebraMap E F c⁻¹) = 0 := by
      rw [V.Defs_red_mem G hciA]; exact (G.res_eq_zero _).2 hcilt
    set u : F := algebraMap E F c⁻¹ * t - 1 with hu
    have huA : u ∈ G.A := G.A.sub_mem (G.A.mul_mem _ _ hciA htA) G.A.one_mem
    have hred : G.red u = -1 := by
      have e : G.red u = G.red (algebraMap E F c⁻¹) * G.red t - 1 := by
        rw [V.Defs_red_mem G huA, V.Defs_red_mem G hciA, V.Defs_red_mem G htA, ← map_mul,
          ← map_one G.res, ← map_sub]
        rfl
      rw [e, hredci, zero_mul, zero_sub]
    have hueq : u = algebraMap E F c⁻¹ * (t - algebraMap E F c) := by
      rw [hu, mul_sub, ← map_mul, inv_mul_cancel₀ hc0, map_one]
    have hreg : ∀ V' : HPlace E F, G.RedAt V' W → u ∈ V'.1 := fun V' hV' =>
      V'.1.sub_mem (V'.1.mul_mem _ _ (hconst V' _) (htV V' hV')) V'.1.one_mem
    have hlt : V0.1.valuation u < 1 := by
      rw [hueq, map_mul, val_oneG V0.1 (hconst V0 _)
        (by rw [← map_inv₀, inv_inv]; exact hconst V0 c) ((map_ne_zero _).2 (inv_ne_zero hc0)),
        one_mul]
      exact hc
    obtain ⟨D, hD, h1, h2, h3⟩ := discUniformizer_keyG hRU hC hP G hG h W V0 t htu u huA
      (by rw [hred]; exact neg_ne_zero.2 one_ne_zero) hreg hV hVW hlt
    rw [hred, Valuation.map_neg, map_one] at h3
    exact one_neG hWpos htu.1 (h1.trans h2) h3

end Z
end G
end PadicSections
