import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

section Red

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodRed_red_sub_of_mem (G : GoodRed E O F Fb) {f g : F} (hf : f ∈ G.A) (hg : g ∈ G.A) :
    G.red (f - g) = G.red f - G.red g := by
  rw [Defs_red_mem G hf, Defs_red_mem G hg, Defs_red_mem G (G.A.sub_mem hf hg), ← map_sub]
  rfl

theorem CPGapP_red_addG (G : GoodRed E O F Fb) {f g : F} (hf : f ∈ G.A) (hg : g ∈ G.A) :
    G.red (f + g) = G.red f + G.red g := by
  rw [Defs_red_mem G hf, Defs_red_mem G hg, Defs_red_mem G (G.A.add_mem _ _ hf hg), ← map_add]
  rfl

theorem goodRed_red_mul_eq_mul (G : GoodRed E O F Fb) {f g : F} (hf : f ∈ G.A) (hg : g ∈ G.A) :
    G.red (f * g) = G.red f * G.red g := by
  rw [Defs_red_mem G hf, Defs_red_mem G hg, Defs_red_mem G (G.A.mul_mem _ _ hf hg), ← map_mul]
  rfl

theorem CPGapP_red_constG (G : GoodRed E O F Fb) {c : E} (hc : c ∈ O) :
    G.red (algebraMap E F c) = algebraMap (IsLocalRing.ResidueField O) Fb
      (IsLocalRing.residue O ⟨c, hc⟩) := by
  rw [Defs_red_mem G ((G.int_iff c).2 hc)]
  exact G.res_const c hc

theorem valuation_eq_one_of_red_ne_zero (G : GoodRed E O F Fb) {f : F} (hf : f ∈ G.A) (hr : G.red f ≠ 0) :
    G.A.valuation f = 1 := by
  apply le_antisymm ((G.A.valuation_le_one_iff f).2 hf)
  rw [Defs_red_mem G hf] at hr
  have h1 := mt (G.res_eq_zero ⟨f, hf⟩).2 hr
  exact not_lt.1 h1

theorem goodRed_valuation_lt_one_iff_algebraMap (G : GoodRed E O F Fb) (c : E) :
    O.valuation c < 1 ↔ G.A.valuation (algebraMap E F c) < 1 := by
  by_cases hc : c = 0
  · simp [hc]
  have hc' : algebraMap E F c ≠ 0 := (map_ne_zero _).2 hc
  have h1 : O.valuation c < 1 ↔ 1 < O.valuation c⁻¹ := by
    rw [Valuation.one_lt_val_iff _ (inv_ne_zero hc), inv_inv]
  have h2 : G.A.valuation (algebraMap E F c) < 1 ↔ 1 < G.A.valuation (algebraMap E F c)⁻¹ := by
    rw [Valuation.one_lt_val_iff _ (inv_ne_zero hc'), inv_inv]
  rw [h1, h2, ← map_inv₀, ← not_le, ← not_le, O.valuation_le_one_iff, G.A.valuation_le_one_iff,
    G.int_iff]

end Red


section Opt

theorem optimalConstantMultiple_of_dimReduction (hDim : K.RCore0_DimRed.{0}) : OptimalConstantMultiple := by
  intro E _ O F _ _ Fb _ _ hC hP G hN f hfA hf1 hfr
  classical
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf1
  by_cases hconst : ∃ e : E, algebraMap E F e = f
  · obtain ⟨e, rfl⟩ := hconst
    have he : e ≠ 0 := by rintro rfl; exact hf0 (map_zero _)
    refine ⟨e⁻¹, 0, 1, inv_ne_zero he, G.A.one_mem, ?_, by simp, Or.inl rfl⟩
    rw [← map_mul, inv_mul_cancel₀ he, map_one, map_zero, zero_mul, add_zero]
  have hli : LinearIndependent E ![(1 : F), f] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro a ha
    exact hconst ⟨a, by rw [Algebra.algebraMap_eq_smul_one]; exact ha⟩
  have hfinL : FiniteDimensional E (Submodule.span E (Set.range ![(1 : F), f])) :=
    FiniteDimensional.span_of_finite E (Set.finite_range _)
  have hrk : Module.finrank E (Submodule.span E (Set.range ![(1 : F), f])) = 2 := by
    rw [finrank_span_eq_card hli]; simp
  have hred := hDim E O F Fb hC.1 G hN _ hfinL
  rw [hrk] at hred
  obtain ⟨hh, hhL, hhA, hhnc⟩ : ∃ hh : F, hh ∈ Submodule.span E (Set.range ![(1 : F), f]) ∧
      hh ∈ G.A ∧ ∀ γ : IsLocalRing.ResidueField O,
        G.red hh ≠ algebraMap (IsLocalRing.ResidueField O) Fb γ := by
    by_contra hcon
    simp only [not_exists, not_and, not_forall, not_not] at hcon
    have hle : K.ReductionSpan G (Submodule.span E (Set.range ![(1 : F), f])) ≤
        Submodule.span (IsLocalRing.ResidueField O) {(1 : Fb)} := by
      unfold K.ReductionSpan
      rw [Submodule.span_le]
      rintro _ ⟨x, ⟨hxL, hxA⟩, rfl⟩
      obtain ⟨γ, hγ⟩ := hcon x hxL hxA
      rw [hγ, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h1 := Submodule.finrank_mono hle
    rw [hred, finrank_span_singleton one_ne_zero] at h1
    omega
  obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hhL
  rw [Fin.sum_univ_two] at hcc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcc
  have hc1 : cc 1 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero, Algebra.smul_def, mul_one] at hcc
    have hO : cc 0 ∈ O := (G.int_iff _).1 (hcc ▸ hhA)
    apply hhnc (IsLocalRing.residue O ⟨cc 0, hO⟩)
    rw [← hcc, CPGapP_red_constG G hO]
  have hc1' : algebraMap E F (cc 1) ≠ 0 := (map_ne_zero _).2 hc1
  have hfab : f = algebraMap E F (cc 1)⁻¹ * hh + algebraMap E F (-((cc 1)⁻¹ * cc 0)) := by
    rw [← hcc, Algebra.smul_def, Algebra.smul_def, mul_one]
    simp only [map_inv₀, map_neg, map_mul]
    field_simp
    ring
  have ha0 : (cc 1)⁻¹ ≠ 0 := inv_ne_zero hc1
  generalize -((cc 1)⁻¹ * cc 0) = b at hfab
  generalize (cc 1)⁻¹ = a at hfab ha0
  have hh1 : G.A.valuation hh = 1 :=
    valuation_eq_one_of_red_ne_zero G hhA (fun h0 => hhnc 0 (by rw [h0, map_zero]))
  have ha : G.A.valuation (algebraMap E F a) < 1 := by
    by_contra hge
    rw [not_lt] at hge
    by_cases hba : G.A.valuation (algebraMap E F b) ≤ G.A.valuation (algebraMap E F a)
    · have hai : algebraMap E F a⁻¹ ∈ G.A := by
        rw [← G.A.valuation_le_one_iff, map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ hge
      have hba' : algebraMap E F (b / a) ∈ G.A := by
        rw [← G.A.valuation_le_one_iff, map_div₀, map_div₀]; exact div_le_one_of_le₀ hba zero_le
      have ha' : algebraMap E F a ≠ 0 := (map_ne_zero _).2 ha0
      have e1 : algebraMap E F a⁻¹ * f = hh + algebraMap E F (b / a) := by
        rw [hfab, map_inv₀, map_div₀]; field_simp
      have r1 := goodRed_red_mul_eq_mul G hai hfA
      rw [hfr, mul_one, e1, CPGapP_red_addG G hhA hba'] at r1
      have hO1 := (G.int_iff _).1 hai
      have hO2 := (G.int_iff _).1 hba'
      rw [CPGapP_red_constG G hO1, CPGapP_red_constG G hO2] at r1
      apply hhnc (IsLocalRing.residue O ⟨a⁻¹, hO1⟩ - IsLocalRing.residue O ⟨b / a, hO2⟩)
      rw [map_sub]
      linear_combination r1
    · rw [not_le] at hba
      have h1 : G.A.valuation (algebraMap E F a * hh) < G.A.valuation (algebraMap E F b) := by
        rw [map_mul, hh1, mul_one]; exact hba
      have h2 := Valuation.map_add_eq_of_lt_right G.A.valuation h1
      rw [← hfab, hf1] at h2
      have h3 := lt_of_le_of_lt hge hba
      rw [← h2] at h3
      exact lt_irrefl _ h3
  have hb1 : G.A.valuation (algebraMap E F b) = 1 := by
    have h1 : G.A.valuation (algebraMap E F a * hh) < G.A.valuation f := by
      rw [map_mul, hh1, mul_one, hf1]; exact ha
    have e2 : algebraMap E F b = f - algebraMap E F a * hh := by rw [hfab]; ring
    rw [e2, Valuation.map_sub_eq_of_lt_left _ h1, hf1]
  have hb0 : b ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at hb1; exact zero_ne_one hb1
  refine ⟨b⁻¹, a / b, hh, inv_ne_zero hb0, hhA, ?_, ?_, Or.inr ⟨hh1, hhnc⟩⟩
  · have hb' : algebraMap E F b ≠ 0 := (map_ne_zero _).2 hb0
    rw [hfab, map_inv₀, map_div₀]
    field_simp
    ring
  · rw [goodRed_valuation_lt_one_iff_algebraMap G, map_div₀, map_div₀, hb1, div_one]
    exact ha

end Opt


section Unif

theorem discParameterShiftIsUniformizer_of_reduction (hBase : CurveBasicProperties.{0}) (hPl : Api_RedPlace5G.{0}) (hUn : Api_RedUnit5G.{0})
    (hDisc : Api_Disc5G.{0}) : DiscParameterShiftIsUniformizer := by
  intro E _ O F _ _ Fb _ _ hC hP G hN W hW t ht htu V hV hVW ta hta
  classical
  obtain ⟨hEac, -, -, -, -⟩ := id hC
  obtain ⟨-, hunifE, hdivE, -, -, hallE, -⟩ := hBase E F G.fun_F
  have h := hPl E O F Fb hC hP G hN
  obtain ⟨io, hio, -⟩ := hDisc E O F Fb hC hP G hN W hW t ht htu
  obtain ⟨htaO, htam, -⟩ := hio.2.2.2.1 V hV hVW ta hta
  have htA : t ∈ G.A := ht.1
  have hcA : algebraMap E F ta ∈ G.A := (G.int_iff ta).2 htaO
  have hsA : t - algebraMap E F ta ∈ G.A := G.A.sub_mem htA hcA
  have hres0 : IsLocalRing.residue O ⟨ta, htaO⟩ = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 htam)
  have hred : G.red (t - algebraMap E F ta) = G.red t := by
    rw [goodRed_red_sub_of_mem G htA hcA, CPGapP_red_constG G htaO, hres0, map_zero, sub_zero]
  have hrt0 : G.red t ≠ 0 := fun h0 => Voc_unif_ne_zero W htu (by rw [h0, map_zero])
  have hs1 : G.A.valuation (t - algebraMap E F ta) = 1 :=
    valuation_eq_one_of_red_ne_zero G hsA (by rw [hred]; exact hrt0)
  have hs0 : t - algebraMap E F ta ≠ 0 := by
    intro h0; rw [h0, map_zero] at hs1; exact zero_ne_one hs1
  obtain ⟨D, hD⟩ := hdivE _ hs0
  have hUn' := hUn E O F Fb hC hP G hN h (t - algebraMap E F ta) D hsA hs1 hD
    (fun V' _ => hallE V')
  rw [hred] at hUn'
  have hW1 : G.redDiv2 h D W = 1 := by
    have h1 := hUn' W (G.red t) htu
    have h2 : (W.1.valuation (G.red t)) ^ (1 : ℤ) =
        (W.1.valuation (G.red t)) ^ (G.redDiv2 h D W) := by rw [zpow_one]; exact h1
    exact (zpow_right_injective₀ (valuation_pos_and_lt_one_of_isUnif htu).1 (valuation_pos_and_lt_one_of_isUnif htu).2.ne h2).symm
  obtain ⟨u, hu⟩ := hunifE V
  have hDV := hD V u hu
  have hDVpos : 1 ≤ D V := by
    have h1 : V.1.valuation u ^ (D V) < V.1.valuation u ^ (0 : ℤ) := by
      rw [← hDV, zpow_zero]; exact hta
    rw [zpow_lt_zpow_iff_right_of_lt_one₀ (valuation_pos_and_lt_one_of_isUnif hu).1 (valuation_pos_and_lt_one_of_isUnif hu).2] at h1
    omega
  have hnn : ∀ V', G.redPt2 h V' (hallE V') = W → 0 ≤ D V' := fun V' he => by
    obtain ⟨u', hu'⟩ := hunifE V'
    have hRA : G.RedAt V' W := he ▸ (h V' (hallE V')).1.choose_spec.1
    have hreg : t - algebraMap E F ta ∈ V'.1 := V'.1.sub_mem (ht.2.2 V' hRA) (V'.2.1 ta)
    have h1 : V'.1.valuation (t - algebraMap E F ta) ≤ 1 := (V'.1.valuation_le_one_iff _).2 hreg
    rw [hD V' u' hu', ← zpow_zero (V'.1.valuation u'),
      zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_and_lt_one_of_isUnif hu').1 (valuation_pos_and_lt_one_of_isUnif hu').2] at h1
    exact h1
  have hVW' : G.redPt2 h V (hallE V) = W := (h V (hallE V)).2 _ _ (h V (hallE V)).1.choose_spec.1 hVW
  have hsum := redDiv_apply_eq_sum_support G h hallE D W
  rw [hW1] at hsum
  have hle : D V ≤ 1 := by
    have h1 := Finset.single_le_sum
      (f := fun V' => if G.redPt2 h V' (hallE V') = W then D V' else 0)
      (fun V' _ => by
        split_ifs with he
        · exact hnn V' he
        · exact le_refl 0)
      (Finsupp.mem_support_iff.2 (by omega : D V ≠ 0))
    simp only [hVW', if_true] at h1
    exact le_of_le_of_eq h1 hsum.symm
  have hDV1 : D V = 1 := le_antisymm hle hDVpos
  refine ⟨hta, fun a ha => ?_⟩
  rw [hDV, hDV1, zpow_one]
  exact hu.2 a ha

end Unif

end V
end G
end PadicSections
