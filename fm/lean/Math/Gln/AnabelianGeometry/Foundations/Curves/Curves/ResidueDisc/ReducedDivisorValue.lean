import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.Statements

noncomputable section

namespace PadicSections
namespace K

open B V

theorem RDiscZeroA_zpow {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (h0 : x ≠ 0)
    (h1 : x < 1) {m n : ℤ} : x ^ m ≤ x ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) h1

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem RDiscZeroA_redPt_iff (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (V : HPlace E F)
    (hV : V.deg = 1) (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    G.redPt2 h V hV = W ↔ G.RedAt V W := by
  unfold GoodRed.redPt2
  constructor
  · rintro rfl; exact (h V hV).1.choose_spec.1
  · intro hW; exact (h V hV).2 _ _ (h V hV).1.choose_spec.1 hW

open Classical in
theorem RDiscZeroA_apply (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hall : ∀ V : HPlace E F, V.deg = 1) (D : HDiv E F) (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    G.redDiv2 h D W = ∑ V ∈ D.support, if G.RedAt V W then D V else 0 := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [dif_pos (hall V)]
  rw [Finsupp.singleAddHom_apply]
  by_cases hW : G.RedAt V W
  · rw [if_pos hW, (RDiscZeroA_redPt_iff G h V (hall V) W).2 hW, Finsupp.single_eq_same]
  · rw [if_neg hW, Finsupp.single_apply, if_neg]
    exact fun heq => hW ((RDiscZeroA_redPt_iff G h V (hall V) W).1 heq)

end K
end PadicSections
