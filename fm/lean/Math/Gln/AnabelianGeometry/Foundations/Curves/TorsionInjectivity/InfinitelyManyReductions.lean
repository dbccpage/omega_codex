import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.TorsionReduction.RiemannRochSpaces

namespace PadicSections
namespace G
namespace Z

open PadicSections.Z

open B V

theorem redDiv_apply_eq_zero_of_forall_redPt_ne {E : Type} [Field E] {O : ValuationSubring E} {F : Type}
    [Field F] [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (D : B.HDiv E F)
    (W : HPlace (IsLocalRing.ResidueField O) Fb)
    (hW : ∀ (V : HPlace E F) (hV : V.deg = 1), G.redPt2 h V hV ≠ W) : G.redDiv2 h D W = 0 := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun V _ => ?_
  split_ifs with hV
  · simp only [Finsupp.singleAddHom_apply]
    exact Finsupp.single_eq_of_ne (Ne.symm (hW V hV))
  · rfl

theorem hplace_valuation_algebraMap_eq_one {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L)
    (c : K) (hc : c ≠ 0) : V.1.valuation (algebraMap K L c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.1.valuation (algebraMap K L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem infinite_reductions_of_degree_one_places (hB : CurveBasicProperties.{0}) (hRU : Api_RedUnit5G.{0}) (E : Type) [Field E]
    (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F] (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (hC : ClosedRk1G E O)
    (hk : PerfectField (IsLocalRing.ResidueField O)) (hAll : AllDegOne E F)
    (G : GoodRed E O F Fb) (hND : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) :
    {W : HPlace (IsLocalRing.ResidueField O) Fb |
      ∃ (V : HPlace E F) (hV : V.deg = 1), G.redPt2 h V hV = W}.Infinite := by
  have : IsAlgClosed E := hC.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  obtain ⟨-, -, hdivE, -, -, -, -⟩ := hB E F G.fun_F
  obtain ⟨-, -, -, hL0, -, -, -⟩ := hB (IsLocalRing.ResidueField O) Fb G.isFunField_reduction
  obtain ⟨x, hx, -⟩ := G.isFunField_reduction.2.1
  obtain ⟨a, ha⟩ := G.res_surj x
  have key : ∀ c : IsLocalRing.ResidueField O, ∃ W : HPlace (IsLocalRing.ResidueField O) Fb,
      (∃ (V : HPlace E F) (hV : V.deg = 1), G.redPt2 h V hV = W) ∧
      W.1.valuation (x - algebraMap (IsLocalRing.ResidueField O) Fb c) < 1 := by
    intro c
    obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective c
    have hcA : algebraMap E F (c' : E) ∈ G.A := (G.int_iff _).2 c'.2
    set f : F := (a : F) - algebraMap E F (c' : E) with hf
    have hfA : f ∈ G.A := sub_mem a.2 hcA
    have hred : G.red f = x - algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O c') := by
      rw [Defs_red_mem G hfA]
      have e : (⟨f, hfA⟩ : G.A) = a - ⟨algebraMap E F (c' : E), hcA⟩ := rfl
      rw [e, map_sub, ha]
      congr 1
      have := G.res_const (c' : E) c'.2
      simpa using this
    have hx0 : x - algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O c') ≠ 0 := by
      intro h0
      apply hx
      rw [sub_eq_zero] at h0
      rw [h0]
      exact isAlgebraic_algebraMap _
    have hfu : G.A.valuation f = 1 := by
      refine le_antisymm ((G.A.valuation_le_one_iff f).2 hfA) (not_lt.1 fun hlt => hx0 ?_)
      rw [← hred, Defs_red_mem G hfA]
      exact (G.res_eq_zero ⟨f, hfA⟩).2 hlt
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0] at hfu
      simp at hfu
    obtain ⟨D, hD⟩ := hdivE f hf0
    have hrd := hRU E O F Fb hC hk G hND h f D hfA hfu hD (fun V _ => hAll V)
    rw [hred] at hrd
    have hnc : ¬ InL (0 : B.HDiv (IsLocalRing.ResidueField O) Fb) (x - algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O c'))⁻¹ := by
      intro hin
      obtain ⟨d, hd⟩ := RTorsInjNS_A_L0 hL0 _ hin
      apply hx
      have hd' : x = algebraMap (IsLocalRing.ResidueField O) Fb
          (IsLocalRing.residue O c' + d⁻¹) := by
        rw [map_add, map_inv₀, ← hd, inv_inv]; ring
      rw [hd']
      exact isAlgebraic_algebraMap _
    simp only [InL, not_forall, Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero,
      not_le] at hnc
    obtain ⟨W, t, ht, hlt⟩ := hnc
    rw [map_inv₀] at hlt
    have hv : W.1.valuation (x - algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O c')) < 1 := by
      have hne : W.1.valuation (x - algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O c')) ≠ 0 := by
        rw [Valuation.ne_zero_iff]; exact hx0
      exact (one_lt_inv_iff₀.1 hlt).2
    refine ⟨W, ?_, hv⟩
    by_contra hWS
    push Not at hWS
    have h0 := redDiv_apply_eq_zero_of_forall_redPt_ne G h D W hWS
    have := hrd W t ht
    rw [h0, zpow_zero] at this
    rw [this] at hv
    exact lt_irrefl _ hv
  choose Z hZS hZv using key
  refine Set.infinite_of_injective_forall_mem (f := Z) ?_ hZS
  intro c c' hcc
  by_contra hne
  have h1 := hZv c
  have h2 := hZv c'
  rw [hcc] at h1
  have h3 : (Z c').1.valuation (algebraMap (IsLocalRing.ResidueField O) Fb (c' - c)) < 1 := by
    have e : algebraMap (IsLocalRing.ResidueField O) Fb (c' - c) = (x - algebraMap (IsLocalRing.ResidueField O) Fb c) - (x - algebraMap (IsLocalRing.ResidueField O) Fb c') := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  rw [hplace_valuation_algebraMap_eq_one _ _ (sub_ne_zero.2 (Ne.symm hne))] at h3
  exact lt_irrefl _ h3

end Z
end G
end PadicSections
