import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

theorem goodRed_red_mul₄ {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a * b) = G.red a * G.red b := by
  rw [Defs_red_mem G ha, Defs_red_mem G hb, Defs_red_mem G (G.A.mul_mem _ _ ha hb), ← map_mul]
  rfl

theorem goodRed_valuation_eq_one_of_red_ne_zero {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) {a : F} (ha : a ∈ G.A) (h0 : G.red a ≠ 0) :
    G.A.valuation a = 1 := by
  refine le_antisymm ((G.A.valuation_le_one_iff a).2 ha) ?_
  by_contra hlt
  push Not at hlt
  apply h0
  rw [Defs_red_mem G ha]
  exact (G.res_eq_zero ⟨a, ha⟩).2 hlt

theorem le_of_valuation_unif_zpow_le {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) {u : L}
    (hu : IsUnif V u) {m n : ℤ} (h : V.1.valuation u ^ m ≤ V.1.valuation u ^ n) : n ≤ m :=
  (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.mpr (Voc_unif_ne_zero V hu)) hu.1).1 h


theorem integralFormsReduceInto_of_discUniformizer (hT : SeparatingDerivationReduction) (hS : FormInOfMemFormSpan) (hU : UniformizerDifferentialNeZero)
    (hF : DivisorReductionFibreSum) (hL : RegularFunctionLiftsToDisc) (hDU : DiscUniformizerOfReduction)
    (hR : Api_RedUnit5G.{0}) : IntegralFormsReduceInto := by
  intro E _ O F _ _ Fb _ _ hC hP G hG h D hDs ω hω ωb hred
  obtain ⟨h0, t', hh0, ht', hdt', rfl, rfl⟩ := hred
  have : IsAlgClosed E := hC.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  have hBase := CBaseT_base E F G.fun_F
  have hBlockCandidateLiftData := CBaseT_base (IsLocalRing.ResidueField O) Fb G.isFunField_reduction
  have hFI := hS E F D _ hω
  apply Submodule.subset_span
  intro W s hs
  obtain ⟨t, htR, hts⟩ := hL E O F Fb hC hP G hG h W s ((W.1.valuation_le_one_iff s).1 hs.1.le)
  have htA : t ∈ G.A := htR.1
  have hds := hU _ Fb G.isFunField_reduction W s hs
  obtain ⟨hdt0, hder⟩ := hT E O F Fb hC hP G hG t htA (by rw [hts]; exact hds)
  obtain ⟨g, hgA, hdeq, hdbeq⟩ := hder t' ht'
  have h1A : h0 * g ∈ G.A := G.A.mul_mem _ _ hh0 hgA
  have hωeq : h0 • KaehlerDifferential.D E F t' = (h0 * g) • KaehlerDifferential.D E F t := by
    rw [hdeq, smul_smul]
  have hωbeq : G.red h0 • KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t') =
      G.red (h0 * g) • KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb s := by
    rw [hdbeq, smul_smul, goodRed_red_mul₄ G hh0 hgA, hts]
  refine ⟨G.red (h0 * g), hωbeq, ?_⟩
  by_cases hz : G.red (h0 * g) = 0
  · rw [hz, map_zero]; exact zero_le
  have hne : h0 * g ≠ 0 := by
    intro h00; apply hz; rw [h00, Defs_red_mem G G.A.zero_mem]; exact map_zero _
  obtain ⟨Dh, hDh⟩ := hBase.2.2.1 _ hne
  have hRD := hR E O F Fb hC hP G hG h (h0 * g) Dh h1A (goodRed_valuation_eq_one_of_red_ne_zero G h1A hz) hDh
    (fun V _ => hBase.2.2.2.2.2.1 V)
  have exists_place_above₆ : 0 ≤ G.redDiv2 h (Dh + D) W := by
    refine hF E O F Fb G h (Dh + D) W fun V hV hVW => ?_
    obtain ⟨c, hc⟩ := hDU E O F Fb hC hP G hG h W V hV hVW t htR (by rw [hts]; exact hs)
    obtain ⟨g', hg'eq, hg'v⟩ := hFI V _ hc
    have hdu : PadicSections.O.dd (k := E) (t - algebraMap E F c) = KaehlerDifferential.D E F t := by
      show KaehlerDifferential.D E F (t - algebraMap E F c) = _
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [hdu, hωeq] at hg'eq
    have hgg : h0 * g = g' := smul_left_injective F hdt0 hg'eq
    rw [← hgg, hDh V _ hc] at hg'v
    have := le_of_valuation_unif_zpow_le V hc hg'v
    rw [Finsupp.add_apply]
    omega
  rw [map_add, Finsupp.add_apply] at exists_place_above₆
  rw [hRD W s hs]
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.mpr (Voc_unif_ne_zero W hs)) hs.1).2
    (by omega)

end Z
end G
end PadicSections
