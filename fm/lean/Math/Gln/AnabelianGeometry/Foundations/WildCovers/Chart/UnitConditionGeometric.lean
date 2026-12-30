import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionLinear
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.ReductionStatements
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.FormsOnResidueDisc
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.DiscExpansion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.RankOne
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.LiftingFunctions
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.LiftingDivisor
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.ReductionOfPlacesSurjective
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.RegularFunctions
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.ResidueDiscUniformizers
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.ReductionOfDerivations.DerivationAlongParameter
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.ReductionOfDerivations.BoundedDerivation
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.ReductionIntoForms
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.PadicIntegerPullback
import Gln.AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.IsometryOnIntegers

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.Z PadicSections.O

theorem residue_eq_zero_of_norm_lt_one₅ {q : ℕ} [Fact q.Prime] {E : Type} [Field E] (io : E →+* ℂ_[q])
    (x : (PadicComplexInt q).comap io) (hx : ‖io (x : E)‖ < 1) :
    IsLocalRing.residue _ x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ‖io (((u⁻¹ : Units _) : (PadicComplexInt q).comap io) : E)‖ ≤ 1 :=
    (PadicSections.K.mem_comap_padicComplexInt_iff _).1 ((u⁻¹ : Units _) : (PadicComplexInt q).comap io).2
  have h3 := congrArg (fun z : (PadicComplexInt q).comap io => ‖io (z : E)‖) u.mul_inv
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one, norm_mul,
    norm_one] at h3
  have : ‖io ((u : (PadicComplexInt q).comap io) : E)‖ *
      ‖io (((u⁻¹ : Units _) : (PadicComplexInt q).comap io) : E)‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h1) hx
  rw [h3] at this
  exact lt_irrefl _ this

theorem goodRed_red_sub₅ {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : V.GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a - b) = G.red a - G.red b := by
  rw [V.Defs_red_mem G ha, V.Defs_red_mem G hb, V.Defs_red_mem G (G.A.sub_mem ha hb), ← map_sub]
  rfl

theorem goodRed_red_algebraMap_eq_zero {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : V.GoodRed E O F Fb) {c : E} (hc : c ∈ O) (hv : O.valuation c < 1) :
    G.red (algebraMap E F c) = 0 := by
  rw [V.Defs_red_mem G ((G.int_iff c).2 hc), G.res_const c hc]
  have : IsLocalRing.residue O ⟨c, hc⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (ValuationSubring.valuation_lt_one_iff O _).2 hv
  rw [this, map_zero]

theorem derivIntegralOfIntegral_holds (q : ℕ) : DerivIntegralOfIntegral.{0} q := by
  have hFA := finiteOverTranscendentalUnconditional_holds.{0} q
  have hF := frobeniusUniformizerPowersSpanImplication_holds.{0} q (frobeniusRankLeImplication_holds.{0} q hFA) (frobeniusNonPowerPowersIndepUnconditional_holds.{0} q)
    (uniformizerNotQthPowerUnconditional_holds.{0} q)
  have hDA := placesDiscreteImplication_holds.{0} q (placeHasTranscendentalUnconditional_holds.{0} q) hFA (valueCosetsBoundUnconditional_holds.{0} q)
    (discreteOfCosetBoundUnconditional_holds.{0} q)
  have hD := valueZPowUniformizerImplication_holds.{0} q hDA
  exact derivIntegralOfIntegralImplication_holds.{0} q hF hD (frobeniusTermOrderGeImplication_holds.{0} q hD)

theorem exists_unif_form_expansion_unit_coeff (hBa : ReducedFormsAreBasis) {K F : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] (D : L0Data K F) (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h)
    (hHb : ChartHypothesesNewForms D B) :
    ∃ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt D.q).comap D.C.io)) D.C.Fb)
      (s : D.C.FZ) (cz : Fin D.C.h → ℕ → D.C.E),
      D.C.G.RedAt D.C.zst W ∧ s ∈ D.C.G.discRing2 W ∧ IsUnif W (D.C.G.red s) ∧
      IsUnif D.C.zst s ∧ (∀ j, IsFormSer D.C.zst s (B.et j) (cz j)) ∧
      (∀ j, ‖D.C.io (cz j 0)‖ ≤ 1) ∧ ∃ j, ‖D.C.io (cz j 0)‖ = 1 := by
  classical
  have hH : ChartOverFormsHypotheses D B := hHb.1
  obtain ⟨hOK, -, -, -, hOrd, -⟩ := hH.1
  obtain ⟨hOrd1, -, -, -, hEigenvalueRatioOrderGtFive, -⟩ := hOrd
  obtain ⟨-, hCR, -, -, -, -, -, -, -, hND, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hzdeg⟩ := hOK
  have : IsAlgClosed D.C.E := hCR.1
  have : CharZero D.C.E := hCR.2.1
  have : IsAlgClosed (IsLocalRing.ResidueField ((PadicComplexInt D.q).comap D.C.io)) :=
    hCR.2.2.2.1
  have hperf : PerfectField (IsLocalRing.ResidueField ((PadicComplexInt D.q).comap D.C.io)) :=
    IsAlgClosed.perfectField _
  have : CharP (IsLocalRing.ResidueField ((PadicComplexInt D.q).comap D.C.io)) D.q :=
    charP_residueField_comap_padicComplexInt D.q D.C.io
  have hRP := PadicSections.K.rankOne_placeReduction D.C.E _ D.C.FZ D.C.Fb hCR hperf D.C.G hND
  obtain ⟨hW, -⟩ := hRP D.C.zst hzdeg
  obtain ⟨W, hWz, hWd⟩ := hW
  have hWeq : D.C.G.redPt2 hRP D.C.zst hzdeg = W :=
    (hRP D.C.zst hzdeg).2 _ _ (hRP D.C.zst hzdeg).1.choose_spec.1 hWz
  obtain ⟨-, hUb, -⟩ := @PadicSections.V.CBaseT_base _ D.C.Fb _ inferInstance _ _ D.C.G.isFunField_reduction
  obtain ⟨τ, hτ⟩ := hUb W
  have hLift : PadicSections.Z.RegularFunctionLiftsToDisc₂ := PadicSections.Z.regular_function_lifts_to_disc_of_lifting_divisor PadicSections.K.rankOne_riemannRochSpaceLift
    (PadicSections.Z.disc_lifting_divisor_of_surjective_of_riemannRoch (PadicSections.Z.place_reduction_surjective PadicSections.K.rankOne_unitReduction) PadicSections.K.riemannRoch_algClosed)
    PadicSections.Z.regular_of_mem_riemannRochSpace
  obtain ⟨t, htR, hts⟩ := hLift D.C.E _ D.C.FZ D.C.Fb hCR hperf D.C.G hND hRP W τ
    ((W.1.valuation_le_one_iff τ).1 hτ.1.le)
  have htU : IsUnif W (D.C.G.red t) := by rw [hts]; exact hτ
  obtain ⟨c, hc⟩ := PadicSections.Z.disc_uniformizer_of_unit_reduction PadicSections.K.rankOne_unitReduction D.C.E _ D.C.FZ D.C.Fb hCR hperf
    D.C.G hND hRP W D.C.zst hzdeg hWeq t htR htU
  obtain ⟨ext, hext, -⟩ := PadicSections.K.rankOne_residueDisc D.C.E _ D.C.FZ D.C.Fb hCR hperf D.C.G hND W hWd t
    htR htU
  obtain ⟨hcO, hcv, -⟩ := hext.2.2.2.1 D.C.zst hzdeg hWz c hc.1
  have hcd : algebraMap D.C.E D.C.FZ c ∈ D.C.G.discRing2 W := by
    refine ⟨(D.C.G.int_iff c).2 hcO, ?_, fun V _ => V.2.1 c⟩
    rw [goodRed_red_algebraMap_eq_zero D.C.G hcO hcv]; exact W.1.zero_mem
  have hsR : t - algebraMap D.C.E D.C.FZ c ∈ D.C.G.discRing2 W :=
    (D.C.G.discRing2 W).sub_mem htR hcd
  have hred : D.C.G.red (t - algebraMap D.C.E D.C.FZ c) = τ := by
    rw [goodRed_red_sub₅ D.C.G htR.1 hcd.1, goodRed_red_algebraMap_eq_zero D.C.G hcO hcv, sub_zero,
      hts]
  have hsU : IsUnif W (D.C.G.red (t - algebraMap D.C.E D.C.FZ c)) := by rw [hred]; exact hτ
  obtain ⟨ex, hex, -⟩ := PadicSections.K.rankOne_residueDisc D.C.E _ D.C.FZ D.C.Fb hCR hperf D.C.G hND W hWd _ hsR
    hsU
  obtain ⟨b, hb⟩ := discExpansion_keyB K F D B hH W _ ex hex
  have hser := fun j => discExpansionEqAdicExpansion_holds D.C.E _ D.C.FZ D.C.Fb D.C.G hCR hND W hWd _ ex hex D.C.zst
    hzdeg hWz hc (b j)
  refine ⟨W, t - algebraMap D.C.E D.C.FZ c,
    fun j n => ((PowerSeries.coeff n (ex (b j)) : (PadicComplexInt D.q).comap D.C.io) : D.C.E),
    hWz, hsR, hsU, hc, fun j => ⟨b j, hb j, hser j⟩,
    fun j => (PadicSections.K.mem_comap_padicComplexInt_iff _).1 (PowerSeries.coeff 0 (ex (b j))).2, ?_⟩

  by_contra hne
  push Not at hne
  have hlt : ∀ j, ‖D.C.io ((PowerSeries.coeff 0 (ex (b j)) :
      (PadicComplexInt D.q).comap D.C.io) : D.C.E)‖ < 1 := fun j =>
    lt_of_le_of_ne ((PadicSections.K.mem_comap_padicComplexInt_iff _).1 (PowerSeries.coeff 0 (ex (b j))).2) (hne j)
  have hbW : ∀ j, W.1.valuation (D.C.G.red (b j : D.C.FZ)) < 1 := by
    intro j
    have h1 := hex.2.2.1 (b j) 1
    simp only [Finset.sum_range_one, pow_zero, mul_one, pow_one,
      residue_eq_zero_of_norm_lt_one₅ D.C.io _ (hlt j), map_zero, sub_zero] at h1
    exact lt_of_le_of_lt h1 hsU.1
  obtain ⟨ωb, hωr, -, hspan⟩ := hBa K F D B hHb
  have hT := PadicSections.Z.derivativeCommutesReduction_of_bounded PadicSections.Z.RFwdBdd_main
  have hωb : ∀ j, ωb j = D.C.G.red (b j : D.C.FZ) •
      KaehlerDifferential.D _ D.C.Fb (D.C.G.red (t - algebraMap D.C.E D.C.FZ c)) := by
    intro j
    obtain ⟨h0, t', hh0, ht', hdt', heq, hωeq⟩ := hωr j
    obtain ⟨hdt0, hder⟩ := hT D.C.E _ D.C.FZ D.C.Fb hCR hperf D.C.G hND t' ht' hdt'
    obtain ⟨g, hgA, hdsg, hdsbar⟩ := hder _ hsR.1
    have hh : h0 = (b j : D.C.FZ) * g := by
      apply smul_left_injective D.C.FZ hdt0
      change h0 • KaehlerDifferential.D D.C.E D.C.FZ t' =
        ((b j : D.C.FZ) * g) • KaehlerDifferential.D D.C.E D.C.FZ t'
      rw [← heq, hb j, hdsg, smul_smul]
    rw [hωeq, hdsbar, smul_smul, hh, PadicSections.Z.reduction_mul_of_mem₂ D.C.G (b j).2.1 hgA]
  obtain ⟨ω, hωV, hωn⟩ := hEigenvalueRatioOrderGtFive W
  have hωV' := hωV
  rw [← hspan] at hωV'
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hωV'
  have hωg : ω = (∑ j, a j • D.C.G.red (b j : D.C.FZ)) •
      KaehlerDifferential.D _ D.C.Fb (D.C.G.red (t - algebraMap D.C.E D.C.FZ c)) := by
    rw [← ha, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hωb j, smul_assoc]
  have hggv : W.1.valuation (∑ j, a j • D.C.G.red (b j : D.C.FZ)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 (W.2.1 _)))
      (hbW j)
  apply hωn
  intro V t' ht'
  by_cases hVW : V = W
  · subst hVW
    obtain ⟨h', hdh, hh'⟩ := derivIntegralOfIntegral_holds D.q _ D.C.Fb (Fact.out : D.q.Prime)
      D.C.G.isFunField_reduction V t' ht' _ hsU.1.le
    refine ⟨(∑ j, a j • D.C.G.red (b j : D.C.FZ)) * h', ?_, ?_⟩
    · rw [hωg]
      change _ • KaehlerDifferential.D _ _ _ = _
      rw [show KaehlerDifferential.D _ D.C.Fb (D.C.G.red (t - algebraMap D.C.E D.C.FZ c)) =
        h' • PadicSections.O.dd t' from hdh, smul_smul]
    · simp only [Finsupp.neg_apply, neg_neg, Finsupp.single_eq_same, zpow_one, map_mul]
      exact le_trans (mul_le_of_le_one_right' hh') (ht'.2 _ hggv)
  · obtain ⟨h0, h0eq, h0v⟩ := hOrd1 ω hωV V t' ht'
    refine ⟨h0, h0eq, ?_⟩
    have hz : -((-(Finsupp.single W (1 : ℤ))) V) = -((0 : HDiv _ D.C.Fb) V) := by
      simp [Ne.symm hVW]
    rw [hz]; exact h0v

end Y
end PadicSections
