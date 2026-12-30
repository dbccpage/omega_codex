import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FibreStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.WittVectorIntegrality

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerDifferenceDivides

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p

theorem prod_eq (om : TeichmullerMapData k p) [CharP k p] {Q : ℕ} (hQ : 1 < Q) (hpQ : p ∣ Q) :
    ∏ t ∈ (Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q).image om.om, (X - C t) = (X ^ (Q - 1) - 1 : 𝕂[X]) := by
  have hinj : Set.InjOn om.om (Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q : Set _) :=
    fun x _ y _ h => Hzk.TeichmullerPowerSums.teichmullerMap_inj om h
  have hcard : ((Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q).image om.om).card = Q - 1 := by
    rw [Finset.card_image_of_injOn hinj, Hzk.TeichmullerPowerSums.card_Fs hQ hpQ]
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq ((Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q).image om.om)
  · rw [hcard]
    have hm1 : (∏ t ∈ (Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q).image om.om, (X - C t)).Monic :=
      monic_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)
    have hd1 : (∏ t ∈ (Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q).image om.om, (X - C t)).natDegree = Q - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)]
      simp [hcard]
    have hm2 : (X ^ (Q - 1) - 1 : 𝕂[X]).Monic := by
      have := monic_X_pow_sub_C (1 : 𝕂) (show Q - 1 ≠ 0 by omega)
      simpa using this
    have hd2 : (X ^ (Q - 1) - 1 : 𝕂[X]).natDegree = Q - 1 := by
      have := natDegree_X_pow_sub_C (n := Q - 1) (r := (1 : 𝕂))
      simpa using this
    have h := degree_sub_lt (p := ∏ t ∈ (Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q).image om.om, (X - C t)) (q := (X ^ (Q - 1) - 1 : 𝕂[X])) (by rw [degree_eq_natDegree hm1.ne_zero, degree_eq_natDegree hm2.ne_zero, hd1, hd2])
      hm1.ne_zero (by rw [hm1.leadingCoeff, hm2.leadingCoeff])
    rwa [degree_eq_natDegree hm1.ne_zero, hd1] at h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [eval_prod, Finset.prod_eq_zero hx (by simp)]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    rw [← Hzk.TeichmullerPowerSums.teichmuller_pow, Hzk.TeichmullerPowerSums.pow_sub_one_eq_one_of_mem_frobeniusFixedRoots hQ hy, Hzk.TeichmullerPowerSums.teichmuller_one₂, sub_self]

theorem teichmullerMap_mem_WF (om : TeichmullerMapData k p) {Q : ℕ} (hQ : 1 < Q) {x : AlgebraicClosure k}
    (hx : x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q) : om.om x ∈ TeichmullerWittSubring k om Q :=
  Subring.subset_closure (Or.inr ⟨x, ((Hzk.TeichmullerPowerSums.mem_Fs hQ).mp hx).2, rfl⟩)

theorem coe_tQ_eq_teichmullerMap (om : TeichmullerMapData k p) {Q : ℕ} (hQ : 1 < Q) {x : AlgebraicClosure k}
    (hx : x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q) : ((tQ om Q x : ConstructionWittRing om Q) : 𝕂) = om.om x := by
  unfold tQ; rw [dif_pos (teichmullerMap_mem_WF om hQ hx)]

theorem dvd_N (om : TeichmullerMapData k p) [CharP k p] {Q : ℕ} (hQ : 1 < Q) (hpQ : p ∣ Q)
    {x y : AlgebraicClosure k} (hx : x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q) (hy : y ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q)
    (hxy : x ≠ y) :
    ∃ c ∈ TeichmullerWittSubring k om Q, (om.om x - om.om y) * c = ((Q - 1 : ℕ) : 𝕂) * om.om x ^ (Q - 1 - 1) := by
  set T := (Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q).image om.om with hT
  have hxT : om.om x ∈ T.val := Finset.mem_val.mpr (Finset.mem_image_of_mem _ hx)
  have hyT : om.om y ∈ T.val.erase (om.om x) :=
    (Multiset.mem_erase_of_ne (fun h => hxy (Hzk.TeichmullerPowerSums.teichmullerMap_inj om h).symm)).mpr
      (Finset.mem_val.mpr (Finset.mem_image_of_mem _ hy))
  have hd := eval_multiset_prod_X_sub_C_derivative hxT
  have hP : (Multiset.map (fun a => X - C a) T.val).prod = (X ^ (Q - 1) - 1 : 𝕂[X]) := by
    rw [← prod_eq om hQ hpQ]; rfl
  rw [hP] at hd
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C,
    eval_pow, eval_X] at hd
  refine ⟨(((T.val.erase (om.om x)).erase (om.om y)).map (fun a => om.om x - a)).prod, ?_, ?_⟩
  · apply Subring.multiset_prod_mem
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
    have ha' : a ∈ T := Finset.mem_val.mp (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ha))
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha'
    exact sub_mem (teichmullerMap_mem_WF om hQ hx) (teichmullerMap_mem_WF om hQ hb)
  · rw [Multiset.prod_map_erase hyT, hd]

end TeichmullerDifferenceDivides
end G
end PadicSections
