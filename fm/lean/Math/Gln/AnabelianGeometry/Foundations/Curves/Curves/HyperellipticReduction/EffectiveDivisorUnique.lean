import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.PointOfPlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Smoothness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.CoordinatesOfPlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.OrdersFromValuations

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem S1UniqP_unifEx {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {f : K[X]} {g : ℕ} (C : KCurve K F f) (hs : KSmooth f g) :
    ∀ V : PadicSections.B.HPlace K F, ∃ t, PadicSections.B.IsUnif V t := by
  intro V
  have hU := hyperellipticUniformizers_holds K F f g C hs V
  rcases placeAtSomeChartPoint_holds K F f g C hs V with ⟨a, b, h⟩ | ⟨w, h⟩
  · by_cases hb : b = 0
    · subst hb; exact ⟨_, hU.2.1 a h⟩
    · exact ⟨_, hU.1 a b h hb⟩
  · by_cases hw : w = 0
    · subst hw; exact ⟨_, hU.2.2.2 h⟩
    · exact ⟨_, hU.2.2.1 w h hw⟩

theorem S1UniqP_fin {α : Type*} {g : ℕ} (P P' : Fin g → α)
    (hD : ∑ i, Finsupp.single (P i) (1 : ℤ) = ∑ i, Finsupp.single (P' i) (1 : ℤ))
    (hsep : ∀ i j, P i = P' j → i = j) : P = P' := by
  classical
  funext i
  have h1 : (∑ j, Finsupp.single (P' j) (1 : ℤ)) (P i) ≠ 0 := by
    rw [← hD, Finsupp.finsetSum_apply]
    have : (1 : ℤ) ≤ ∑ j, Finsupp.single (P j) (1 : ℤ) (P i) := by
      calc (1 : ℤ) = Finsupp.single (P i) 1 (P i) := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun j => Finsupp.single (P j) (1 : ℤ) (P i))
          (fun j _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num) (Finset.mem_univ i)
    omega
  rw [Finsupp.finsetSum_apply] at h1
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have hPj : P' j = P i := by
    by_contra H
    rw [Finsupp.single_apply, if_neg H] at hj
    exact hj rfl
  have hij := hsep i j hPj.symm
  subst hij
  exact hPj.symm

variable {Om : Type u} [Field Om] {O : ValuationSubring Om} {fO : O[X]} {g : ℕ} {F : Type u}
  [Field F] [Algebra Om F]

theorem S1UniqP_ch1 (C : KCurve Om F (fO.map (algebraMap O Om))) (A R : PadicSections.B.HPlace Om F) (d : Om)
    (a0 b0 : O) (hR : C.IsFirstChartPoint R a0 b0) (h : IsCoordinateDifference O C g A R d) :
    ∃ a b : O, C.IsFirstChartPoint A a b ∧ IsLocalRing.residue O a = IsLocalRing.residue O a0 ∧
      IsLocalRing.residue O b = IsLocalRing.residue O b0 := by
  rcases h with ⟨a, b, a1, b1, hA, hR1, ea, eb, -⟩ | ⟨s, w, s1, w1, hA, hR1, -, es1, -, -⟩
  · have e1 : a1 = a0 := Subtype.ext (const_eq_of_valuation_sub_lt_one₃ R hR1.1 hR.1)
    have e2 : b1 = b0 := Subtype.ext (const_eq_of_valuation_sub_lt_one₃ R hR1.2 hR.2)
    exact ⟨a, b, hA, e1 ▸ ea, e2 ▸ eb⟩
  · exfalso
    have hm := mul_eq_one_of_congr_of_inv_congr R (PlaceChartPoint.x_ne C) hR.1 hR1.1
    have hm' : a0 * s1 = 1 := Subtype.ext hm
    have := congrArg (IsLocalRing.residue O) hm'
    rw [map_mul, es1, mul_zero, map_one] at this
    exact zero_ne_one this

theorem S1Uniq_of (hFOne : ConstantOfOneSimplePole.{u}) (hFGen : ConstantOfGenericSimplePoles.{u}) : S1Uniq.{u} := by
  intro Om _ _ _ O fO g F _ _ Fb _ _ C Cb red hgood _ R hR P P' e e' hP hP' hcl
  classical
  have hsG := smooth_generic_fibre_of_good_reduction (Om := Om) hgood
  have hU := S1UniqP_unifEx C hsG
  unfold DivisorClass₂ at hcl
  obtain ⟨h, hh0, hE⟩ := (QuotientAddGroup.eq).1 hcl
  have hInL : PadicSections.B.InL (∑ i, Finsupp.single (P i) 1) h := by
    intro V t ht
    apply valuation_le_zpow_of_le_divisor_apply hE ht
    rw [Finsupp.add_apply, Finsupp.neg_apply]
    have : 0 ≤ (∑ i, Finsupp.single (P' i) (1 : ℤ)) V := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_nonneg (fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num)
    linarith
  have key : h ∈ Set.range (algebraMap Om F) ∧ ∀ i j, P i = P' j → i = j := by
    rcases hR with hg1 | ⟨a0, b0, hRa, hb0, hinj⟩
    · subst hg1
      refine ⟨hFOne Om F _ 1 C hsG (P 0) h ?_, fun i j _ => Subsingleton.elim i j⟩
      simpa [Fin.sum_univ_one] using hInL
    · choose a b hA ea eb using
        fun i => S1UniqP_ch1 C (P i) (R i) (e i) (a0 i) (b0 i) (hRa i) (hP i)
      choose a' b' hA' ea' eb' using
        fun i => S1UniqP_ch1 C (P' i) (R i) (e' i) (a0 i) (b0 i) (hRa i) (hP' i)
      refine ⟨hFGen Om F _ g C hsG (fun i => (a i : Om)) (fun i => (b i : Om)) P hA ?_ ?_ h hInL, ?_⟩
      · intro i hbi
        apply hb0 i
        have : b i = 0 := Subtype.ext hbi
        rw [← eb i, this, map_zero]
      · intro i j hij
        apply hinj
        show IsLocalRing.residue O (a0 i) = IsLocalRing.residue O (a0 j)
        rw [← ea i, ← ea j, Subtype.ext hij]
      · intro i j hij
        apply hinj
        show IsLocalRing.residue O (a0 i) = IsLocalRing.residue O (a0 j)
        have : a i = a' j :=
          Subtype.ext (const_eq_of_valuation_sub_lt_one₃ (P i) (hA i).1 (by rw [hij]; exact (hA' j).1))
        rw [← ea i, ← ea' j, this]
  obtain ⟨⟨c, rfl⟩, hsep⟩ := key
  have hc : c ≠ 0 := by rintro rfl; exact hh0 (map_zero _)
  have hE0 := divisor_const_eq_zero hc hE hU
  exact S1UniqP_fin P P' (neg_add_eq_zero.1 hE0) hsep

end K
end PadicSections

end
