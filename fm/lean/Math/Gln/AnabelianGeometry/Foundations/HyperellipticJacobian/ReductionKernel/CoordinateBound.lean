import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.DiscReduction
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.WeakLinearity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.DiscReduction

noncomputable section
open Polynomial
namespace PadicSections
namespace J
universe u
open PadicSections.K

theorem reduction_sum_same_disc_eq_zero (hRed : DiscPlacesCommonReduction.{u}) {Om : Type u} [Field Om] [IsAlgClosed Om]
    (O : ValuationSubring Om) (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (C : KCurve Om F (fO.map (algebraMap O Om)))
    (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
    (red : PadicSections.B.Pic Om F →+ PadicSections.B.Pic (IsLocalRing.ResidueField O) Fb)
    (hG : HasHyperellipticGoodReduction O fO g) (hR : KIsRed C Cb g red) (m : ℕ) (n : Fin m → ℤ)
    (A Bq : Fin m → PadicSections.B.HPlace Om F) (d : Fin m → Om) (hD : ∀ j, IsCoordinateDifference O C g (A j) (Bq j) (d j)) :
    red (DivisorClass₂ (∑ j, n j • (Finsupp.single (A j) 1 - Finsupp.single (Bq j) 1))) = 0 := by
  have hK : ∀ D, DivisorClass₂ D = QuotientAddGroup.mk' (PadicSections.B.Prin Om F) D := fun _ => rfl
  rw [hK, map_sum, map_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [map_zsmul, map_zsmul, map_sub, map_sub]
  obtain ⟨W, h1, h2, -⟩ := (hRed Om O fO g F Fb C Cb hG).1 (A j) (Bq j) (d j) (hD j)
  have e1 : red (QuotientAddGroup.mk' (PadicSections.B.Prin Om F) (Finsupp.single (A j) 1)) =
    DivisorClass₂ (Finsupp.single W 1) := hR _ _ h1
  have e2 : red (QuotientAddGroup.mk' (PadicSections.B.Prin Om F) (Finsupp.single (Bq j) 1)) =
    DivisorClass₂ (Finsupp.single W 1) := hR _ _ h2
  rw [e1, e2, sub_self, smul_zero]


theorem classNormLeDiscDifferences_of_commonReduction (hRed : DiscPlacesCommonReduction.{u}) (hEx : S1Exist.{u}) (hLZ : S1LinZ.{u}) : ClassNormLeDiscDifferences.{u} := by
  intro Om _ _ _ O fO g F _ _ Fb _ _ C Cb red hG hR R hRG m n A Bq d r hD hnd hd2
  classical
  have hra := reduction_sum_same_disc_eq_zero hRed O fO g F Fb C Cb red hG hR m n A Bq d hD
  obtain ⟨r0, hr0, P, e, hPa, hPe⟩ := hEx Om O fO g F Fb C Cb red hG hR R hRG _ hra
  by_cases hall : ∀ i, O.valuation (e i) ≤ r
  · exact ⟨P, e, hPa, fun i => ⟨(hPe i).1, hall i⟩⟩
  exfalso
  rw [not_forall] at hall
  obtain ⟨i0, hi0⟩ := hall
  rw [not_le] at hi0
  obtain ⟨is, -, his⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (e i))
    ⟨i0, Finset.mem_univ _⟩
  have hgt : r < O.valuation (e is) := hi0.trans_le (his i0 (Finset.mem_univ _))
  have hne : e is ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hgt
    exact not_lt.2 zero_le hgt
  have hlt1 : O.valuation (e is) < 1 := ((hPe is).2).trans_lt hr0
  have hK : ∀ D, DivisorClass₂ D = QuotientAddGroup.mk' (PadicSections.B.Prin Om F) D := fun _ => rfl
  have hcl : DivisorClass₂ ((-1 : ℤ) • ∑ i, (Finsupp.single (P i) 1 - Finsupp.single (R i) 1) +
      ∑ j, n j • (Finsupp.single (A j) 1 - Finsupp.single (Bq j) 1)) = 0 := by
    rw [hK, map_add, map_zsmul, ← hK, ← hK, ← hPa, neg_one_zsmul, neg_add_cancel]
  have hu : IsUnit (((-1 : ℤ) : O)) := by
    rw [Int.cast_neg, Int.cast_one]
    exact isUnit_one.neg
  have := hLZ Om O fO g F Fb C Cb hG R hRG P e (-1) hu m n A Bq d (e is) hne hlt1
    (fun i => (hPe i).1) (fun i => his i (Finset.mem_univ _)) hD
    (fun j => (hnd j).trans_lt hgt) (fun j => (hd2 j).trans_lt hgt) hcl is
  exact lt_irrefl _ this

theorem classNormLeDiscDifferences_of_linear (hEx : S1Exist.{u}) (hLZ : S1LinZ.{u}) : ClassNormLeDiscDifferences.{u} :=
  classNormLeDiscDifferences_of_commonReduction PadicSections.K.discPlacesCommonReduction_holds hEx hLZ

end J
end PadicSections
end
