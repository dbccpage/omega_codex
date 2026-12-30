import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ConstantPoints
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem valuation_zpow_lt_one_iff_of_isUnif {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F) {t : F}
    (ht : IsUnif V t) (n : ℤ) : V.1.valuation t ^ n < 1 ↔ 0 < n :=
  zpow_lt_one_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1

theorem valuation_zpow_le_one_iff_of_isUnif {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F) {t : F}
    (ht : IsUnif V t) (n : ℤ) : V.1.valuation t ^ n ≤ 1 ↔ 0 ≤ n :=
  zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1

theorem le_reducedDivisor_coeff {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (hdeg : ∀ V : HPlace E F, V.deg = 1)
    (D : HDiv E F) (W : HPlace (IsLocalRing.ResidueField O) Fb) (P : HPlace E F)
    (hP : G.redPt2 h P (hdeg P) = W) (hpos : ∀ V : HPlace E F, G.redPt2 h V (hdeg V) = W → 0 ≤ D V) :
    D P ≤ G.redDiv2 h D W := by
  classical
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  have hterm : ∀ V : HPlace E F, ((if hV : V.deg = 1 then Finsupp.singleAddHom (G.redPt2 h V hV)
      else 0 : ℤ →+ HDiv (IsLocalRing.ResidueField O) Fb) (D V)) W =
      if G.redPt2 h V (hdeg V) = W then D V else 0 := by
    intro V
    rw [dif_pos (hdeg V)]
    simp only [Finsupp.singleAddHom_apply, Finsupp.single_apply]
  simp only [hterm]
  by_cases hP0 : D P = 0
  · rw [hP0]
    refine Finset.sum_nonneg (fun V _ => ?_)
    split_ifs with hV
    · exact hpos V hV
    · exact le_refl _
  · have hmem : P ∈ D.support := Finsupp.mem_support_iff.2 hP0
    have := Finset.single_le_sum (f := fun V => if G.redPt2 h V (hdeg V) = W then D V else 0)
      (fun V _ => by
        show (0 : ℤ) ≤ if G.redPt2 h V (hdeg V) = W then D V else 0
        split_ifs with hV
        · exact hpos V hV
        · exact le_refl _) hmem
    simpa [hP] using this

end G
end PadicSections
