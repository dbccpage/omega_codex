import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.PlaceReductionStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.CongruencesAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.KernelOfReduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Smoothness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.PlaceAtPointExists
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.PointOfPlace

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem residue_inv_eq_zero_of_notMem {Om : Type u} [Field Om] (O : ValuationSubring Om) (a : Om) (ha : a ∉ O)
    (hu : a⁻¹ ∈ O) : IsLocalRing.residue O ⟨a⁻¹, hu⟩ = 0 := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ O.zero_mem)
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨v, hv⟩
  apply ha
  have h1 : ((v⁻¹ : Oˣ) : O) * (v : O) = 1 := v.inv_mul
  rw [hv] at h1
  have h2 : (((v⁻¹ : Oˣ) : O) : Om) * a⁻¹ = 1 := congrArg (fun z : O => (z : Om)) h1
  have h3 : (((v⁻¹ : Oˣ) : O) : Om) = a := by
    calc (((v⁻¹ : Oˣ) : O) : Om) = (((v⁻¹ : Oˣ) : O) : Om) * a⁻¹ * a :=
          (inv_mul_cancel_right₀ ha0 _).symm
      _ = a := by rw [h2, one_mul]
  rw [← h3]; exact ((v⁻¹ : Oˣ) : O).2

theorem placeReductionExists_holds : PlaceReductionExists.{u} := by
  intro Om _ _ O fO g F Fb _ _ _ _ C Cb hG V
  have := isAlgClosed_residueField_valuationSubring₇ O
  have hS := smooth_generic_fibre_of_good_reduction hG
  have hSb := reduced_curve_smooth hG
  have hEb := curvePointHasPlace_holds _ Fb _ g Cb hSb
  have hd := hG.2.2.1
  have key2 : ∀ u w : O, C.IsSecondChartPoint g V u w → IsLocalRing.residue O u = 0 →
      ∃ W, KRedPt C Cb g V W := by
    intro u w h hu
    obtain ⟨W, hW⟩ := hEb.2 _ (S4Nrm4_inf hd C V u w h hu)
    exact ⟨W, Or.inr ⟨u, w, h, by rwa [hu]⟩⟩
  rcases placeAtSomeChartPoint_holds Om F _ g C hS V with ⟨a, b, hab⟩ | ⟨w, hw⟩
  · by_cases ha : a ∈ O
    · have hon := S4Nrm2_on C V a b hab
      have hb : b ∈ O := by
        apply valuationSubring_mem_of_sq_mem O b
        have e : (fO.map (algebraMap O Om)).eval (algebraMap O Om ⟨a, ha⟩) =
            algebraMap O Om (fO.eval ⟨a, ha⟩) := by
          rw [eval_map, eval₂_at_apply]
        have e2 : b ^ 2 = algebraMap O Om (fO.eval ⟨a, ha⟩) := by rw [← e]; exact hon
        rw [e2]; exact (fO.eval ⟨a, ha⟩).2
      have hab' : C.IsFirstChartPoint V (⟨a, ha⟩ : O) (⟨b, hb⟩ : O) := hab
      have hon' := congrArg (IsLocalRing.residue O) (S4Nrm4_on C V _ _ hab')
      rw [map_pow, ← eval₂_at_apply, ← eval_map] at hon'
      obtain ⟨W, hW⟩ := hEb.1 _ _ hon'
      exact ⟨W, Or.inl ⟨_, _, hab', hW⟩⟩
    · have ha0 : a ≠ 0 := fun h => ha (h ▸ O.zero_mem)
      have h2 := secondChart_of_firstChart C g V a b hab ha0
      have hu : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left ha
      have hw2 := secondChart_point_on_curve C g (natDegree_map_le.trans hd) V _ _ h2
      have hwO : b / a ^ (g + 1) ∈ O := by
        apply valuationSubring_mem_of_sq_mem
        rw [hw2]
        refine sum_mem fun i _ => ?_
        rw [coeff_map]
        exact O.mul_mem _ _ (fO.coeff i).2 (O.pow_mem hu _)
      exact key2 ⟨_, hu⟩ ⟨_, hwO⟩ h2 (residue_inv_eq_zero_of_notMem O a ha hu)
  · have hw2 := (placePointOnCurve_holds Om F _ g C hS V).2 w hw
    have hwO : w ∈ O := by
      apply valuationSubring_mem_of_sq_mem
      rw [hw2, coeff_map]
      exact (fO.coeff _).2
    exact key2 0 ⟨w, hwO⟩ (by simpa using hw) (map_zero _)

end K
end PadicSections

end
