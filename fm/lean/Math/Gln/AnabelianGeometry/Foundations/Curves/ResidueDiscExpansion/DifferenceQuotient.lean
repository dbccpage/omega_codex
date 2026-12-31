import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Constants
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

namespace PadicSections
namespace G
namespace K



open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodRed_red_mul₃ (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a * b) = G.red a * G.red b := by
  rw [Defs_red_mem G ha, Defs_red_mem G hb, Defs_red_mem G (G.A.mul_mem _ _ ha hb), ← map_mul]
  rfl

theorem goodRed_red_sub (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a - b) = G.red a - G.red b := by
  rw [Defs_red_mem G ha, Defs_red_mem G hb, Defs_red_mem G (G.A.sub_mem ha hb), ← map_sub]
  rfl

theorem goodRed_red_one (G : GoodRed E O F Fb) : G.red 1 = 1 := by
  rw [Defs_red_mem G G.A.one_mem, ← map_one G.res]
  rfl

theorem goodRed_red_eq_zero_of_valuation_lt_one (G : GoodRed E O F Fb) {a : F} (ha : a ∈ G.A)
    (h : G.A.valuation a < 1) : G.red a = 0 := by
  rw [Defs_red_mem G ha]
  exact (G.res_eq_zero ⟨a, ha⟩).2 h

theorem valuation_div_le_one_of_le₂ {K : Type} [Field K] (R : ValuationSubring K) {x y : K}
    (h : R.valuation x ≤ R.valuation y) : R.valuation (x / y) ≤ 1 := by
  rw [map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem discRingDivisionByParameter_of_unitReductionVanishing (hZ : DiscUnitReductionVanishing) : DiscRingDivisionByParameter := by
  intro E _ O F _ _ Fb _ _ hE G hND h W _hW t ht htu V0 hV0W hV0t hV0u f hf
  have : IsAlgClosed E := hE.1
  have htA : t ∈ G.A := ht.1
  have hfA : f ∈ G.A := hf.1
  have hred0 : G.red t ≠ 0 := fun h0 => by
    have := Voc_unif_ne_zero W htu
    rw [h0, map_zero] at this
    exact this rfl
  have htv : G.A.valuation t = 1 := by
    have h1 : G.A.valuation t ≤ 1 := (G.A.valuation_le_one_iff _).2 htA
    rcases h1.lt_or_eq with h1 | h1
    · exact absurd (goodRed_red_eq_zero_of_valuation_lt_one G htA h1) hred0
    · exact h1
  obtain ⟨a, ha⟩ := CPDeg1_value G.fun_F V0 (hf.2.2 V0 hV0W)
  have haO : a ∈ O := by
    by_contra haO
    have hnA : algebraMap E F a ∉ G.A := fun hm => haO ((G.int_iff a).1 hm)
    have ha0 : a ≠ 0 := fun e => haO (e ▸ O.zero_mem)
    have hgt : 1 < G.A.valuation (algebraMap E F a) := by
      by_contra hle
      exact hnA ((G.A.valuation_le_one_iff _).1 (not_lt.1 hle))
    have hiA : algebraMap E F a⁻¹ ∈ G.A := by
      rw [map_inv₀]
      exact (G.A.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ hgt).le)
    have hilt : G.A.valuation (algebraMap E F a⁻¹) < 1 := by
      rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
    set x := f * algebraMap E F a⁻¹ with hx
    have hxA : x ∈ G.A := G.A.mul_mem _ _ hfA hiA
    have hxlt : G.A.valuation x < 1 := by
      rw [hx, map_mul]
      exact (mul_le_of_le_one_left' ((G.A.valuation_le_one_iff _).2 hfA)).trans_lt hilt
    have huA : 1 - x ∈ G.A := G.A.sub_mem G.A.one_mem hxA
    have huv : G.A.valuation (1 - x) = 1 := by
      rw [Valuation.map_one_sub_of_lt _ hxlt]
    have hreg : ∀ V : HPlace E F, G.RedAt V W → 1 - x ∈ V.1 := fun V hV =>
      V.1.sub_mem V.1.one_mem (V.1.mul_mem _ _ (hf.2.2 V hV) (V.2.1 _))
    have hz : V0.1.valuation (1 - x) < 1 := by
      have e : 1 - x = (algebraMap E F a - f) * algebraMap E F a⁻¹ := by
        rw [hx, sub_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one]
      rw [e, map_mul, ← Valuation.map_neg, neg_sub]
      exact (mul_le_of_le_one_right' ((V0.1.valuation_le_one_iff _).2 (V0.2.1 _))).trans_lt ha
    have hW := (hZ E O F Fb hE G hND h W (1 - x) huA huv hreg).2.1 ⟨V0, hV0W, hz⟩
    rw [goodRed_red_sub G G.A.one_mem hxA, goodRed_red_one, goodRed_red_eq_zero_of_valuation_lt_one G hxA hxlt,
      sub_zero, map_one] at hW
    exact lt_irrefl _ hW
  refine ⟨⟨a, haO⟩, ha, ?_⟩
  set g := f - algebraMap E F a with hg
  have hgD : g ∈ G.discRing2 W := (G.discRing2 W).sub_mem hf (constantsMemDiscRing_holds E O F Fb G W ⟨a, haO⟩)
  have hgA : g ∈ G.A := hgD.1
  have hgv : G.A.valuation g ≤ 1 := (G.A.valuation_le_one_iff _).2 hgA
  have hqA : g / t ∈ G.A := (G.A.valuation_le_one_iff _).1 (by rw [map_div₀, htv, div_one]; exact hgv)
  have hWg : W.1.valuation (G.red g) < 1 := by
    rcases hgv.lt_or_eq with hl | hl
    · rw [goodRed_red_eq_zero_of_valuation_lt_one G hgA hl, map_zero]; exact zero_lt_one
    · exact (hZ E O F Fb hE G hND h W g hgA hl hgD.2.2).2.1 ⟨V0, hV0W, ha⟩
  have ht0 : t ≠ 0 := by rintro rfl; exact hred0 (by rw [Defs_red_mem G htA]; exact (G.res_eq_zero _).2 (by simp))
  have hmul : G.red (g / t) * G.red t = G.red g := by
    rw [← goodRed_red_mul₃ G hqA htA, div_mul_cancel₀ _ ht0]
  refine ⟨hqA, ?_, fun V hV => ?_⟩
  · have e : G.red (g / t) = G.red g / G.red t := eq_div_of_mul_eq hred0 hmul
    rw [e]
    exact (W.1.valuation_le_one_iff _).1 (valuation_div_le_one_of_le₂ W.1 (htu.2 _ hWg))
  · by_cases hVV : V = V0
    · subst hVV
      exact (V.1.valuation_le_one_iff _).1 (valuation_div_le_one_of_le₂ V.1 (hV0t.2 _ ha))
    · have hvt : V.1.valuation t = 1 := by
        have h1 : V.1.valuation t ≤ 1 := (V.1.valuation_le_one_iff _).2 (ht.2.2 V hV)
        rcases h1.lt_or_eq with h1 | h1
        · exact absurd (hV0u V hV h1) hVV
        · exact h1
      refine (V.1.valuation_le_one_iff _).1 ?_
      rw [map_div₀, hvt, div_one]
      exact (V.1.valuation_le_one_iff _).2 (hgD.2.2 V hV)

end K
end G
end PadicSections
