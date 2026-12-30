import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.CoefficientRing
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.ProjectorsGaloisStep
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift LocalLiftingRing

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8)

include d9 in
theorem s_notin_k (hC : ArtinGalois.AutomorphyLiftingGlobalData.Claims2) (hD : DataExist) : ArtinGalois.Data.sq (d2.l1 : ℚ) ∉ d2.k := by
  intro hs
  obtain ⟨h9c, -⟩ := data_facts d9 hC hD
  obtain ⟨σ4, hσ4, -, hω⟩ := d6.onto 0 (-1) (Or.inr rfl)
  obtain ⟨g, hg, -, hk, -, h4⟩ := h9c.2.1 1 (one_mem _) 1 1 (one_mem _) σ4 hσ4
  have e1 : g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = σ4 (ArtinGalois.Data.sq (d2.l1 : ℚ)) := h4 _ (sqrt_mem_overfield_admissible (d6 := d6))
  have e2 : g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) := by
    have := hk _ hs
    simpa using this
  unfold I2.ω quad at hω
  rw [if_pos (e1.symm.trans e2)] at hω
  norm_num at hω

include d9 in
theorem sqrt_not_mem_realSubfield_sup_normalClosure (hC : ArtinGalois.AutomorphyLiftingGlobalData.Claims2) (hD : DataExist) :
    ArtinGalois.Data.sq (d2.l1 : ℚ) ∉ d2.kp ⊔ IntermediateField.normalClosure ℚ d1.L Qb := by
  intro hs
  have hLD : LinDisj (IntermediateField.normalClosure ℚ d1.L Qb) d2.k' := (hC.2.2.2.1 d1 d2).2.1
  haveI := d1.fdL
  have hsk : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ d2.k ⊔ IntermediateField.normalClosure ℚ d1.L Qb :=
    sup_le_sup_right realSubfield_le_cmField _ hs
  have hk'le : d2.k' ≤ d2.k ⊔ IntermediateField.normalClosure ℚ d1.L Qb :=
    sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 hsk)
  have h1 : Module.finrank ℚ ↥(IntermediateField.normalClosure ℚ d1.L Qb ⊔ d2.k') ≤
      Module.finrank ℚ ↥(IntermediateField.normalClosure ℚ d1.L Qb ⊔ d2.k) :=
    IntermediateField.finrank_le_of_le_right (sup_le le_sup_left (hk'le.trans (le_of_eq (sup_comm _ _))))
  have h2 := IntermediateField.finrank_sup_le (IntermediateField.normalClosure ℚ d1.L Qb) d2.k
  unfold LinDisj at hLD
  rw [hLD] at h1
  have hle : d2.k ≤ d2.k' := le_sup_left
  have hne : Module.finrank ℚ d2.k ≠ Module.finrank ℚ d2.k' := fun e => by
    have hm : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ d2.k' := (le_sup_right : sqrtF (d2.l1 : ℚ) ≤ d2.k') (sq_mem _)
    rw [← IntermediateField.eq_of_le_of_finrank_eq hle e] at hm
    exact s_notin_k d9 hC hD hm
  have hlt := lt_of_le_of_ne (IntermediateField.finrank_le_of_le_right hle) hne
  have hpos : 0 < Module.finrank ℚ (IntermediateField.normalClosure ℚ d1.L Qb) := Module.finrank_pos
  nlinarith

include d9 in
theorem admissible_realSubfield_sup_normalClosure (hC : ArtinGalois.AutomorphyLiftingGlobalData.Claims2) (hD : DataExist) :
    Ok (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) (d2.kp ⊔ IntermediateField.normalClosure ℚ d1.Q' Qb) := by
  haveI := d1.fdQ
  refine ⟨ArtinGaloisProofs.ImageUnderFieldExtension.totallyReal_of_totReal inferInstance (ArtinGaloisProofs.PolarizedExtensionReduction.real_sup
      (fun c hc x hx => CharactersWithLocalConditions.mem_Gal.1 (ArtinGaloisProofs.InducedHodgeTateWeightStep.complexConjugation_mem_gal_plusField (d2 := d2) hc) x hx)
      (totReal_normalClosure d1.real)),
    ⟨d2.q1, Nat.cast_pos.2 d2.prime.1.pos, by rw [sq_spec]; simp⟩,
    ⟨d2.l1, Nat.cast_pos.2 d2.prime.2.2.1.pos, by rw [sq_spec]; simp⟩, fun hs => ?_⟩
  exact sqrt_not_mem_realSubfield_sup_normalClosure d9 hC hD (sup_le_sup_left (IntermediateField.normalClosure_mono d1.Q' d1.L d1.le) _ hs)

theorem admissible_of_le (h9 : d9.Claims) {B : Fld} (hB : B ≤ d9.F) :
    Ok (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) B := by
  obtain ⟨hr, hfd⟩ := ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9
  have : FiniteDimensional ℚ B := FiniteDimensional.of_injective (IntermediateField.inclusion hB).toLinearMap
    (IntermediateField.inclusion hB).injective
  exact ⟨ArtinGaloisProofs.ImageUnderFieldExtension.totallyReal_of_totReal this (fun c hc x hx => hr c hc x (hB hx)),
    ⟨d2.q1, Nat.cast_pos.2 d2.prime.1.pos, by rw [sq_spec]; simp⟩,
    ⟨d2.l1, Nat.cast_pos.2 d2.prime.2.2.1.pos, by rw [sq_spec]; simp⟩, fun hs => s_notin_F d9 h9 (hB hs)⟩

theorem t_le_F : ∀ i ≤ d9.m, d9.t i ≤ d9.F := by
  have key : ∀ j i, i + j = d9.m → d9.t i ≤ d9.t d9.m := by
    intro j
    induction j with
    | zero => intro i h; rw [Nat.add_zero] at h; rw [h]
    | succ j ih => intro i h; exact ((d9.tower.2 i (by omega)).1.1).trans (ih (i + 1) (by omega))
  intro i hi
  exact key (d9.m - i) i (by omega)

theorem t0_le_t : ∀ i ≤ d9.m, d9.t 0 ≤ d9.t i := by
  intro i hi
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (ih (Nat.le_of_succ_le hi)).trans (d9.tower.2 i hi).1.1

end data
end ArtinGaloisProofs.B3pre1
