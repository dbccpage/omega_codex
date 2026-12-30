import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.TorsionInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.Curves.TorsionInjectivity.InfinitelyManyReductions
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.TorsionReduction.LoweringAtManyPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems

namespace PadicSections
namespace G
namespace Z

open PadicSections.Z

open PadicSections.B PadicSections.V PadicSections.G.V

theorem deg_sum_single_one_eq_card₄ {K F : Type} [Field K] [Field F] [Algebra K F]
    (hdeg : ∀ V : HPlace K F, V.deg = 1) (s : Finset (HPlace K F)) :
    HDiv.deg (∑ W ∈ s, Finsupp.single W (1 : ℤ)) = (s.card : ℤ) := by
  have e : ∀ D : B.HDiv K F, HDiv.deg D = degHom K F D := fun _ => rfl
  rw [e, map_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [← e, HDiv.deg, Finsupp.sum_single_index (by simp), hdeg W]
  simp

theorem nonspecialReducedPointsExist_of_riemannRoch (hB : CurveBasicProperties.{0}) (hRR : RiemannRochAlgClosed.{0}) (hRU : Api_RedUnit5G.{0}) :
    NonspecialReducedPointsExist := by
  intro E _ O F _ _ Fb _ _ hC hk hAll G hND h
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  obtain ⟨⟨g, hg⟩, hunif, hdiv, hL0, -, hdeg, -⟩ := hB (IsLocalRing.ResidueField O) Fb G.isFunField_reduction
  have hgg : G.genus = (g : ℤ) := RTorsInjNS_A_genus_uniq G.isGenus_reduction hg
  have hgn : G.genus.toNat = g := by omega
  refine ⟨by omega, ?_⟩
  rw [hgn]
  obtain ⟨K0, hK⟩ := hRR _ Fb G.isFunField_reduction g hg
  have hK0 : Module.finrank (IsLocalRing.ResidueField O) (LSp K0) = g := by
    have := hK 0
    rw [hL0, sub_zero] at this
    have h0 : HDiv.deg (0 : B.HDiv (IsLocalRing.ResidueField O) Fb) = 0 := by simp [HDiv.deg]
    rw [h0] at this
    omega
  have hS := infinite_reductions_of_degree_one_places hB hRU E O F Fb hC hk hAll G hND h
  obtain ⟨s, hsS, hsc, hsl⟩ := RTorsInjNS_E_greedy (fun D => (hg.1 D).1) hdiv hunif hdeg _ hS
    K0 g hK0.ge
  have hD := hK (∑ W ∈ s, Finsupp.single W (1 : ℤ))
  rw [deg_sum_single_one_eq_card₄ hdeg, hsc] at hD
  have hl : Module.finrank (IsLocalRing.ResidueField O) (LSp (∑ W ∈ s, Finsupp.single W (1 : ℤ))) = 1 := by omega
  let e : Fin g ≃ s := (Finset.equivFinOfCardEq hsc).symm
  have hw : ∀ i, ∃ (V : HPlace E F) (hV : V.deg = 1), G.redPt2 h V hV = (e i : HPlace (IsLocalRing.ResidueField O) Fb) :=
    fun i => hsS (e i).2
  choose P hP hPe using hw
  refine ⟨P, hP, ?_, ?_⟩
  · intro i j hij
    have hij' : ((e i : s) : HPlace (IsLocalRing.ResidueField O) Fb) = e j := by
      rw [← hPe i, ← hPe j]; exact hij
    exact e.injective (Subtype.ext hij')
  · have hsum : (∑ i, Finsupp.single (G.redPt2 h (P i) (hP i)) (1 : ℤ)) =
        ∑ W ∈ s, Finsupp.single W (1 : ℤ) := by
      rw [← Finset.sum_coe_sort s (fun W => Finsupp.single W (1 : ℤ)),
        ← Equiv.sum_comp e (fun W : s => Finsupp.single (W : HPlace (IsLocalRing.ResidueField O) Fb) (1 : ℤ))]
      exact Finset.sum_congr rfl fun i _ => by rw [hPe i]
    rw [hsum]
    exact hl

end Z
end G
end PadicSections
