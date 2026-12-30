import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.DivisorOfFunction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.UniformizerOrderOne

noncomputable section

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

theorem redDiv_apply_eq_zero_of_no_place_reduces {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (W : HPlace (IsLocalRing.ResidueField O) Fb)
    (hW : ∀ (V : HPlace E F) (hV : V.deg = 1), G.redPt2 h V hV ≠ W) (D : HDiv E F) :
    G.redDiv2 h D W = 0 := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum_apply]
  apply Finset.sum_eq_zero
  intro V _
  dsimp only
  by_cases hV : V.deg = 1
  · rw [dif_pos hV]
    simp only [Finsupp.singleAddHom_apply]
    exact Finsupp.single_eq_of_ne (Ne.symm (hW V hV))
  · rw [dif_neg hV]
    rfl

theorem placeReductionSurjective_of_unit_divisor_reduction (hRU : Api_RedUnit5G.{0}) : PlaceReductionSurjective := by
  intro E _ O F _ _ Fb _ _ hC hP G hG h W
  by_contra hne
  have hW : ∀ (V : HPlace E F) (hV : V.deg = 1), G.redPt2 h V hV ≠ W := by
    intro V hV he
    exact hne ⟨V, hV, he⟩
  obtain ⟨τ, hτ⟩ := Sec4RUnifB_unif.{0} (IsLocalRing.ResidueField O) Fb G.isFunField_reduction W
  have hτ0 : τ ≠ 0 := by
    intro h0
    exact Voc_unif_ne_zero W hτ (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ := G.res_surj τ
  have hgA : (a : F) ∈ G.A := a.2
  have hred : G.red (a : F) = τ := by
    rw [Defs_red_mem G hgA]
    exact ha
  have hv : G.A.valuation (a : F) = 1 := by
    apply le_antisymm ((G.A.valuation_le_one_iff _).2 hgA)
    by_contra hlt
    rw [not_le] at hlt
    exact hτ0 (ha ▸ (G.res_eq_zero a).2 hlt)
  have hg0 : (a : F) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact zero_ne_one hv
  obtain ⟨D, hD, hsupp⟩ := F0Help_div E F hC.1 G.fun_F (a : F) hg0
  have hDb := hRU E O F Fb hC hP G hG h (a : F) D hgA hv hD hsupp
  rw [hred] at hDb
  have hpos := (PadicSections.K.RDiscZeroB_max W hτ hDb).1 hτ.1
  rw [redDiv_apply_eq_zero_of_no_place_reduces G h W hW D] at hpos
  exact lt_irrefl 0 hpos

end Z
end G
end PadicSections
