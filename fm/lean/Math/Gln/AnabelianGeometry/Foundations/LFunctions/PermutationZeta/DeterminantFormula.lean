import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.Algebra.LambdaOperations.NewtonIdentity
import Gln.AnabelianGeometry.Foundations.Algebra.LambdaOperations.ElementarySymmetric

namespace PadicSections
namespace G

open HR
open Classical

theorem zetaEqWeightZeta_holds : ZetaEqWeightZeta := by
  intro k F _ _ _ _ hF s ph hph S H
  have hdeg : ∀ V : B.HPlace k F, V.deg = 1 := PadicSections.V.CPDeg1_main k F hF
  set w : B.HPlace k F → k := fun P => if S P = 0 then grdVal P H else 0 with hw
  ext m
  simp only [grdZeta, weightedOrbitZeta, PowerSeries.coeff_mk]
  change (∑ᶠ E ∈ grdEff s S m, E.prod fun P n => grdVal P H ^ n.toNat) =
    ∑ᶠ E ∈ {E : B.HPlace k F →₀ ℕ | (∀ x, E (ph x) = E x) ∧ (E.sum fun _ a => a) = m},
      E.prod fun x a => w x ^ a
  symm
  rw [finsum_mem_inter_support_eq' _ _
    {E : B.HPlace k F →₀ ℕ | ((∀ x, E (ph x) = E x) ∧ (E.sum fun _ a => a) = m) ∧
      ∀ P, S P ≠ 0 → E P = 0}]
  swap
  · intro E hE
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨h, fun P hP => ?_⟩, fun h => h.1⟩
    by_contra hne
    apply hE
    apply Finset.prod_eq_zero (i := P) (Finsupp.mem_support_iff.2 hne)
    simp [hw, hP, zero_pow hne]
  refine finsum_mem_eq_of_bijOn (fun E => Finsupp.mapRange (fun n : ℕ => (n : ℤ)) (by simp) E)
    ⟨?_, ?_, ?_⟩ ?_
  · rintro E ⟨⟨hfix, hsum⟩, hoff⟩
    refine ⟨fun P => by simp, fun P => by rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, ← hph, hfix], fun P hP => by simp [hoff P hP], ?_⟩
    unfold B.HDiv.deg
    rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _)]
    rw [← hsum]
    simp only [hdeg, Nat.cast_one, mul_one]
    unfold Finsupp.sum
    push_cast
    rfl
  · intro E1 _ E2 _ h
    ext P
    have := congrArg (fun D => D P) h
    simpa using this
  · rintro E ⟨hnn, hfix, hoff, hd⟩
    refine ⟨Finsupp.mapRange Int.toNat (by simp) E, ⟨⟨fun P => ?_, ?_⟩, fun P hP => ?_⟩, ?_⟩
    · rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, hph, hfix]
    · apply Nat.cast_injective (R := ℤ)
      rw [Finsupp.sum_mapRange_index (fun _ => rfl), ← hd]
      unfold B.HDiv.deg Finsupp.sum
      push_cast
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [hdeg, Int.toNat_of_nonneg (hnn P)]
      simp
    · simp [hoff P hP]
    · ext P
      simp [Int.toNat_of_nonneg (hnn P)]
  · intro E hE
    rw [Finsupp.prod_mapRange_index (fun _ => by simp)]
    refine Finset.prod_congr rfl fun P hP => ?_
    have hS : S P = 0 := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hP (hE.2 P h)
    simp [hw, hS]

namespace TopLambdaCoeffProduct

theorem laI_card_sum_single_eq_single_prod (A : Multiset Qbˣ) :
    groupRingLambdaCoeff (Multiset.card A) ((A.map fun a => MonoidAlgebra.single a (1 : ℤ)).sum) =
      MonoidAlgebra.single A.prod (1 : ℤ) := by
  have h1 : (A.map fun a => MonoidAlgebra.single a (1 : ℤ)).sum =
      ∑ i : Fin A.toList.length, MonoidAlgebra.single (A.toList[i.1]) (1 : ℤ) := by
    conv_lhs => rw [← Multiset.coe_toList A]
    rw [Multiset.map_coe, Multiset.sum_coe]
    exact (Fin.sum_univ_fun_getElem _ _).symm
  have h2 : A.prod = ∏ i : Fin A.toList.length, A.toList[i.1] := by
    conv_lhs => rw [← Multiset.coe_toList A]
    rw [Multiset.prod_coe, Fin.prod_univ_getElem]
  have h3 : Multiset.card A = (Finset.univ : Finset (Fin A.toList.length)).card := by simp
  rw [h1, h2, h3]
  have := LambdaOperationSums.groupRingLambdaCoeff_sum_single (Finset.univ : Finset (Fin A.toList.length)) (fun i => A.toList[i.1])
    (Finset.univ : Finset (Fin A.toList.length)).card
  rw [Finset.powersetCard_self, Finset.sum_singleton] at this
  exact this

end TopLambdaCoeffProduct

theorem multisetProductDeterminant_holds : MultisetProductDeterminant := by
  intro X UU hUU A A' rh m α hm hA he he'
  have h1 : (fun x => MonoidAlgebra.single (A x).prod (1 : ℤ)) ∈ UU := by
    have := hUU _ he rh
    convert this using 1
    funext x
    rw [← (hA x).1, TopLambdaCoeffProduct.laI_card_sum_single_eq_single_prod]
  have h1' : (fun x => MonoidAlgebra.single (A' x).prod (1 : ℤ)) ∈ UU := by
    have := hUU _ he' rh
    convert this using 1
    funext x
    rw [← (hA x).2.1, TopLambdaCoeffProduct.laI_card_sum_single_eq_single_prod]
  have h2 : (fun x => MonoidAlgebra.single ((A' x).prod)⁻¹ (1 : ℤ)) ∈ UU := by
    have := (lambdaClosedAdamsClosed_holds X UU hUU).2 m (fun x => (A' x).prod) (fun _ => True) hm
      (fun x => (hA x).2.2.1) (by simpa using h1')
    simpa using this
  have h3 := UU.mul_mem h1 h2
  convert h3 using 1
  funext x
  rw [Pi.mul_apply, MonoidAlgebra.single_mul_single, one_mul, (hA x).2.2.2, mul_inv_cancel_right]

end G
end PadicSections
