import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.EqualResidues

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem placesSeparatedByFunction_holds : placesSeparatedByFunction := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hL hF htr hcomp htop hex x z hxz
  have hFC : IsConstantCompositum k L κ F := ⟨hL, hF, hcomp, htop⟩
  letI := compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_constants_compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_functionField_compositeConstantAlgebra hFC
  have hM := isModel_of_isConstantCompositum hFC
  have hC1 := (UltralimitFunctionField.constantExtension_one_holds k κ L F hM).1
  let e : B.HPlace k L → B.HPlace κ F := fun y => (hC1 y).exists.choose
  have he : ∀ y, UltralimitFunctionField.Over y (e y) := fun y => (hC1 y).exists.choose_spec
  obtain ⟨⟨g, hgL⟩, huL, hdL, -, hinfL, hdegL, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨-, huF, hdF, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base κ F hF
  have hgF : B.IsGenus κ F (g : ℤ) := curveBaseChange_third_part_holds k L κ F hFC g hgL
  have heinj : Function.Injective e := fun y1 y2 h => Subtype.ext (by rw [← he y1, ← he y2, h])
  have := hinfL
  obtain ⟨y, hyx, hyz⟩ : ∃ y, e y ≠ x ∧ e y ≠ z := by
    by_contra hno
    push Not at hno
    have hsub : Set.range e ⊆ {x, z} := by
      rintro _ ⟨y, rfl⟩
      by_cases h : e y = x
      · exact Or.inl h
      · exact Or.inr (hno y h)
    exact Set.infinite_range_of_injective heinj ((Set.toFinite _).subset hsub)
  set n : ℤ := 2 * (g : ℤ) + 1 with hn
  have hspan := riemannRochSpace_mapDomain_eq_span_of_large_deg hM e he hgL hgF (Finsupp.single y n)
    (by rw [deg_single_of_forall_deg_eq_one₂ hdegL]; omega)
  rw [Finsupp.mapDomain_single] at hspan
  set D1 : B.HDiv κ F := Finsupp.single (e y) n - Finsupp.single x 1 with hD1
  set D2 : B.HDiv κ F := D1 - Finsupp.single z 1 with hD2
  have hdD1 : D1.deg = n - 1 := by
    rw [hD1, sub_eq_add_neg, deg_add_of_forall_deg_eq_one hdegF, ← Finsupp.single_neg, deg_single_of_forall_deg_eq_one₂ hdegF,
      deg_single_of_forall_deg_eq_one₂ hdegF]; ring
  have hdD2 : D2.deg = n - 2 := by
    rw [hD2, sub_eq_add_neg, deg_add_of_forall_deg_eq_one hdegF, ← Finsupp.single_neg, deg_single_of_forall_deg_eq_one₂ hdegF, hdD1]
    ring
  have r1 := riemannRoch_finrank_LSp_of_isGenus hF hgF D1 (by rw [hdD1]; omega)
  have r2 := riemannRoch_finrank_LSp_of_isGenus hF hgF D2 (by rw [hdD2]; omega)
  obtain ⟨f, hf1, hf2⟩ : ∃ f ∈ B.LSp D1, f ∉ B.LSp D2 := by
    by_contra hno
    push Not at hno
    have hle : B.LSp D1 ≤ B.LSp D2 := hno
    have := (hgF.1 D2).1
    have hm := Submodule.finrank_mono hle
    rw [hdD1] at r1
    rw [hdD2] at r2
    omega
  have hf0 : f ≠ 0 := by rintro rfl; exact hf2 (Submodule.zero_mem _)
  have hE := isDivOf_principalDivisor hdF hf0
  have hn1 := (mem_riemannRochSpace_iff_functionDivisor_add_nonneg huF hdF hf0 D1).1 hf1
  have hn2 : ¬ 0 ≤ dvF κ f + D2 := fun h => hf2 ((mem_riemannRochSpace_iff_functionDivisor_add_nonneg huF hdF hf0 D2).2 h)
  have D1x : D1 x = -1 := by
    rw [hD1, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, if_neg hyx, Finsupp.single_eq_same]
    norm_num
  have D1z : D1 z = 0 := by
    rw [hD1, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, if_neg hyz, Finsupp.single_apply,
      if_neg hxz]
    norm_num
  have hfx : x.1.valuation f < 1 := valuation_lt_one_of_isDivOf_of_one_le (huF x) hE (by
    have h1 := hn1 x
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply, D1x] at h1
    omega)
  have hfz : z.1.valuation f = 1 := valuation_eq_one_of_divisor_apply_eq_zero (huF z) hE (by
    have h1 := hn1 z
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply, D1z] at h1
    by_contra hne
    apply hn2
    intro V
    have h2 := hn1 V
    simp only [hD2, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero,
      Pi.zero_apply] at h2 ⊢
    rw [Finsupp.single_apply]
    split_ifs with hV
    · subst hV
      rw [D1z]
      omega
    · omega)
  have hsubD : D1 ≤ Finsupp.single (e y) n := sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
  have hfs : f ∈ Submodule.span κ (algebraMap L F '' (B.LSp (Finsupp.single y n) : Set L)) := by
    rw [← hspan]; exact riemannRochSpace_mono₄ hsubD hf1
  have hreg : ∀ s ∈ B.LSp (Finsupp.single y n), ∀ V : B.HPlace κ F, V ≠ e y →
      algebraMap L F s ∈ V.1 := by
    intro s hs V hV
    have hs' : algebraMap L F s ∈ B.LSp (Finsupp.single (e y) n) := by
      rw [hspan]; exact Submodule.subset_span ⟨s, hs, rfl⟩
    by_cases hs0 : s = 0
    · rw [hs0, map_zero]; exact V.1.zero_mem
    have hs0' : algebraMap L F s ≠ 0 := (map_ne_zero _).2 hs0
    have h3 := (mem_riemannRochSpace_iff_functionDivisor_add_nonneg huF hdF hs0' _).1 hs' V
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply,
      if_neg (Ne.symm hV), add_zero] at h3
    obtain ⟨t, ht⟩ := huF V
    rw [← ValuationSubring.valuation_le_one_iff, isDivOf_principalDivisor hdF hs0' V t ht]
    calc V.1.valuation t ^ (dvF κ (algebraMap L F s) V) ≤ V.1.valuation t ^ (0 : ℤ) :=
          (valuation_unif_zpow_le_iff₅ ht _ _).2 h3
      _ = 1 := zpow_zero _
  obtain ⟨s, hs, hsQ⟩ : ∃ s ∈ B.LSp (Finsupp.single y n), algebraMap L F s ∉ equalResidueFunctions x z := by
    by_contra hno
    push Not at hno
    have hle : Submodule.span κ (algebraMap L F '' (B.LSp (Finsupp.single y n) : Set L)) ≤
        equalResidueFunctions x z := Submodule.span_le.2 (by rintro _ ⟨s, hs, rfl⟩; exact hno s hs)
    obtain ⟨c, hc1, hc2⟩ := hle hfs
    by_cases hc : c = 0
    · rw [hc, map_zero, sub_zero, hfz] at hc2
      exact lt_irrefl _ hc2
    · have := valuation_eq_one_of_valuation_sub_const_lt_one x hc hc1
      rw [this] at hfx
      exact lt_irrefl _ hfx
  have hsx := hreg s hs x (Ne.symm hyx)
  have hsz := hreg s hs z (Ne.symm hyz)
  have hvne : vl x (algebraMap L F s) ≠ vl z (algebraMap L F s) := by
    intro heq
    apply hsQ
    exact ⟨vl x (algebraMap L F s), valuation_sub_vl_lt_one hF x _ hsx, heq ▸ valuation_sub_vl_lt_one hF z _ hsz⟩
  have : Infinite k := inferInstance
  obtain ⟨_, ⟨c0, rfl⟩, hc0⟩ := (Set.infinite_range_of_injective
    (algebraMap k κ).injective).exists_notMem_finset
    ({-vl x (algebraMap L F s), -vl z (algebraMap L F s)} : Finset κ)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc0
  have hmt : algebraMap L F (s + algebraMap k L c0) =
      algebraMap L F s + algebraMap κ F (algebraMap k κ c0) := by rw [map_add, hcomp]
  have hvt : ∀ V : B.HPlace κ F, algebraMap L F s ∈ V.1 →
      V.1.valuation (algebraMap L F (s + algebraMap k L c0) -
        algebraMap κ F (vl V (algebraMap L F s) + algebraMap k κ c0)) < 1 := by
    intro V hV
    have h4 := valuation_sub_vl_lt_one hF V _ hV
    rw [hmt, map_add]
    convert h4 using 2
    ring
  have hvx := vl_eq_of_isFunField_of_valuation_lt_one hF x _ _ (hvt x hsx)
  have hvz := vl_eq_of_isFunField_of_valuation_lt_one hF z _ _ (hvt z hsz)
  have hnx : vl x (algebraMap L F s) + algebraMap k κ c0 ≠ 0 := fun h =>
    hc0.1 (eq_neg_of_add_eq_zero_right h)
  have hnz : vl z (algebraMap L F s) + algebraMap k κ c0 ≠ 0 := fun h =>
    hc0.2 (eq_neg_of_add_eq_zero_right h)
  have hux := valuation_eq_one_of_valuation_sub_const_lt_one x hnx (hvt x hsx)
  have huz := valuation_eq_one_of_valuation_sub_const_lt_one z hnz (hvt z hsz)
  refine ⟨s + algebraMap k L c0, (x.1.valuation_le_one_iff _).1 hux.le,
    (z.1.valuation_le_one_iff _).1 huz.le, ?_, ?_, ?_⟩
  · rw [map_inv₀]
    exact (x.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hux, inv_one])
  · rw [map_inv₀]
    exact (z.1.valuation_le_one_iff _).1 (by rw [map_inv₀, huz, inv_one])
  · rw [hvx, hvz]
    intro h
    exact hvne (add_right_cancel h)

theorem genericConstantReduction_holds : GenericConstantReduction := gen_of_placeReductionInjectiveOnFinite (placeReductionInjectiveOnFinite_of_separated placesSeparatedByFunction_holds)

theorem genericReductionImplication_holds : GenericityOfReduction := fun _ => genericConstantReduction_holds

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
