import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

theorem redDiv_apply_eq_sum_support₂ {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (X : HDiv E F)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    G.redDiv2 h X W = ∑ V ∈ X.support,
      (if hV : V.deg = 1 then Finsupp.single (G.redPt2 h V hV) (X V) else 0) W := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  by_cases hV : V.deg = 1
  · simp [hV]
  · simp [hV]

open Classical in
theorem divisorReductionFibreSum_holds : DivisorReductionFibreSum := by
  intro E _ O F _ _ Fb _ _ G h X W hX
  rw [redDiv_apply_eq_sum_support₂]
  refine Finset.sum_nonneg fun V _ => ?_
  by_cases hV : V.deg = 1
  · rw [dif_pos hV, Finsupp.single_apply]
    split_ifs with hW
    · exact hX V hV hW
    · exact le_rfl
  · rw [dif_neg hV]; simp

end Z
end G
end PadicSections
