import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.SmoothnessStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.PlaceReductionStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.PointOfPlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Smoothness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ResidueFieldAlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.PlaceReductionExists
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.KernelPoints.ValuationCongruences
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.KernelPoints.ClassReduction
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.KernelPoints.Permutation
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.KernelPoints.Statement

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

open PadicSections.K

theorem S1ExistP_unif (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X])
    (g : ℕ) (C : KCurve K F f) (hs : KSmooth f g) (V : PadicSections.B.HPlace K F) : ∃ t, PadicSections.B.IsUnif V t := by
  have hU := hyperellipticUniformizers_holds K F f g C hs V
  rcases placeAtSomeChartPoint_holds K F f g C hs V with ⟨a, b, h⟩ | ⟨w, h⟩
  · by_cases hb : b = 0
    · subst hb; exact ⟨C.y, hU.2.1 a h⟩
    · exact ⟨_, hU.1 a b h hb⟩
  · by_cases hw : w = 0
    · subst hw; exact ⟨_, hU.2.2.2 h⟩
    · exact ⟨_, hU.2.2.1 w h hw⟩

theorem S1Exist_of (hDiv : HyperellipticDivisorExistsUnique.{u}) (hDeg0 : HyperellipticPrincipalDegreeZero.{u}) (hRR : HyperellipticRiemannRochLowerBound.{u}) (hF1 : ConstantOfOneSimplePole.{u})
    (hFG : ConstantOfGenericSimplePoles.{u}) (hSD : S1ExistSDel.{u}) (hSA : S1ExistSAt.{u}) : S1Exist.{u} := by
  intro Om _ _ _ O fO g F _ _ Fb _ _ C Cb red hG hred R hR a ha
  have : IsAlgClosed (IsLocalRing.ResidueField O) := residueFieldIsAlgClosed_holds₂ Om O
  obtain ⟨hs, hsb⟩ := goodReductionSmooth_holds Om O fO g hG
  have hg : 1 ≤ g := hs.1
  have hu := S1ExistP_unif Om F _ g C hs
  have hub := S1ExistP_unif _ Fb _ g Cb hsb
  have hd := hyperellipticPlaceDegreeOne_holds Om F _ g C hs
  have hdb := hyperellipticPlaceDegreeOne_holds _ Fb _ g Cb hsb
  choose Wf hWf using placeReductionExists_holds Om O fO g F Fb C Cb hG
  have hrD : ∀ D, red (DivisorClass₂ D) = DivisorClass₂ (Finsupp.mapDomain Wf D) :=
    reduction_divisorClass_eq_mapDomain Wf red (fun V => hred V (Wf V) (hWf V))
  obtain ⟨A, rfl⟩ := QuotientAddGroup.mk_surjective a
  have hA0 : red (DivisorClass₂ A) = 0 := ha
  have hdegA : PadicSections.B.HDiv.deg A = 0 := by
    have h1 := hrD A
    rw [hA0] at h1
    obtain ⟨hb, hb0, hbD⟩ := (QuotientAddGroup.eq_zero_iff _).1 h1.symm
    rw [← deg_mapDomain_eq_deg hd hdb Wf A]
    exact hDeg0 _ Fb _ g Cb hsb hb _ hb0 hbD
  obtain ⟨SR, hSR⟩ : ∃ SR : PadicSections.B.HDiv Om F, SR = ∑ i, Finsupp.single (R i) 1 := ⟨_, rfl⟩
  have hdegSR : PadicSections.B.HDiv.deg SR = g := by
    have e := map_sum (PadicSections.B.degHom Om F) (fun i => Finsupp.single (R i) (1 : ℤ)) Finset.univ
    change PadicSections.B.HDiv.deg (∑ i, _) = ∑ i, PadicSections.B.HDiv.deg (Finsupp.single (R i) (1 : ℤ)) at e
    rw [hSR, e]
    simp [PadicSections.B.HDiv.deg, Finsupp.sum_single_index, hd]
  have eadd : ∀ D E : PadicSections.B.HDiv Om F, PadicSections.B.HDiv.deg (D + E) = PadicSections.B.HDiv.deg D + PadicSections.B.HDiv.deg E :=
    fun D E => (PadicSections.B.degHom Om F).map_add D E
  obtain ⟨h, hh0, hhL⟩ := hRR Om F _ g C hs (A + SR) (by rw [eadd, hdegA, hdegSR]; simp)
  obtain ⟨⟨Dh, hDh⟩, -⟩ := hDiv Om F _ g C hs h hh0
  have hE := nonneg_div_add_of_inL hu hDh hhL
  have hdegDh := hDeg0 Om F _ g C hs h Dh hh0 hDh
  have hEs : (Dh + (A + SR)).sum (fun _ n => n) = (g : ℤ) := by
    rw [← divisor_deg_eq_sum_of_deg_one hd, eadd, eadd, hdegDh, hdegA, hdegSR]; simp
  obtain ⟨P, hP⟩ := exists_eq_sum_single_of_nonneg g _ hE hEs
  have hDhP : Dh ∈ PadicSections.B.Prin Om F := ⟨h, hh0, hDh⟩
  have hcl : DivisorClass₂ A = DivisorClass₂ (∑ i, Finsupp.single (P i) 1 - SR) := by
    rw [← hP]
    unfold DivisorClass₂
    rw [QuotientAddGroup.eq]
    convert hDhP using 1
    abel
  have hred2 : DivisorClass₂ (Finsupp.mapDomain Wf (∑ i, Finsupp.single (P i) 1 - SR)) = 0 := by
    rw [← hrD, ← hcl]; exact hA0
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_finsetSum, hSR, Finsupp.mapDomain_finsetSum] at hred2
  simp only [Finsupp.mapDomain_single] at hred2
  obtain ⟨hb, hb0, hbD⟩ := (QuotientAddGroup.eq_zero_iff _).1 hred2
  have hbL := inL_of_isDivOf_sub_of_nonneg hbD (Finset.sum_nonneg (fun i _ => Finsupp.single_nonneg.2 zero_le_one))
  have hconst : hb ∈ Set.range (algebraMap (IsLocalRing.ResidueField O) Fb) := by
    rcases hR with hg1 | ⟨ra, rb, hrat, hrb, hrinj⟩
    · subst hg1
      rw [Fin.sum_univ_one] at hbL
      exact hF1 _ Fb _ 1 Cb hsb (Wf (R 0)) hb hbL
    · exact hFG _ Fb _ g Cb hsb (fun i => IsLocalRing.residue O (ra i))
        (fun i => IsLocalRing.residue O (rb i)) (fun i => Wf (R i))
        (fun i => hSA Om O fO g F Fb C Cb (R i) (Wf (R i)) (ra i) (rb i) (hrat i) (hWf (R i)))
        hrb hrinj hb hbL
  obtain ⟨c, rfl⟩ := hconst
  have hc : c ≠ 0 := by rintro rfl; exact hb0 (map_zero _)
  have heq := sub_eq_zero.1 (isDivOf_algebraMap_eq_zero hub hc hbD)
  have hRinj : Function.Injective (fun i => Wf (R i)) := by
    rcases hR with hg1 | ⟨ra, rb, hrat, hrb, hrinj⟩
    · subst hg1; intro i j _; exact Subsingleton.elim i j
    · intro i j e
      apply hrinj
      have h1 := hSA Om O fO g F Fb C Cb (R i) (Wf (R i)) (ra i) (rb i) (hrat i) (hWf _)
      have h2 := hSA Om O fO g F Fb C Cb (R j) (Wf (R j)) (ra j) (rb j) (hrat j) (hWf _)
      simp only at e
      rw [← e] at h2
      exact const_eq_of_valuation_sub_lt_one₂ _ h1.1 h2.1
  obtain ⟨σ, hσ⟩ := exists_perm_of_sum_single_eq (fun i => Wf (P i)) (fun i => Wf (R i)) hRinj heq
  have hex : ∀ i, ∃ d : Om, IsCoordinateDifference O C g (P (σ i)) (R i) d ∧ O.valuation d < 1 := fun i =>
    hSD Om O fO g F Fb C Cb (P (σ i)) (R i) (Wf (R i)) (by rw [← hσ i]; exact hWf _) (hWf (R i))
  choose e he using hex
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i => O.valuation (e i)),
    (Finset.sup'_lt_iff _).2 (fun i _ => (he i).2), fun i => P (σ i), e, ?_,
    fun i => ⟨(he i).1, Finset.le_sup' (fun i => O.valuation (e i)) (Finset.mem_univ i)⟩⟩
  show DivisorClass₂ A = _
  rw [hcl, Finset.sum_sub_distrib, hSR, Equiv.sum_comp σ (fun i => Finsupp.single (P i) (1 : ℤ))]

end J
end PadicSections

end
