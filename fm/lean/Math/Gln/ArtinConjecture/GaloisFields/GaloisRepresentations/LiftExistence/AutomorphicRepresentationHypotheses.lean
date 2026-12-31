import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.InducedRepresentationHypotheses
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8)

omit [Fact p.Prime] in
theorem k'F_le : compositumField (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d2.kp ≤ d2.k' := by
  have hk : d2.k ≤ d2.k' := le_sup_left
  refine sup_le (realSubfield_le_cmField.trans hk) ?_
  rw [IntermediateField.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hk ((le_sup_left.trans le_sup_left : d2.E ≤ d2.k) (sq_mem _)), (le_sup_right : sqrtF _ ≤ d2.k') (sq_mem _)⟩

include d9 in
theorem pi_inputs (hC : ArtinGalois.AutomorphyLiftingGlobalData.Claims2) (hD : DataExist) (hP : ArtinGalois.AutomorphyLiftingGlobalData.PiLoc) (h : p = d4.f.n) :
    IsRep (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d2.kp) (ArtinGalois.BMid.castRepDimension h d4.r) ∧
    AutomorphyLiftingStatement.Irr (Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d2.kp)) (ArtinGalois.BMid.castRepDimension h d4.r) ∧
    IsConjugateSelfDual₄ (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d2.kp (ArtinGalois.BMid.castRepDimension h d4.r) ∧
    RedBar (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d2.kp (ArtinGalois.BMid.castRepDimension h d4.r) ∧
    ∃ D : Subgroup AbsGaloisRat, D ≤ Gal (compositumField (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d2.kp) ∧
      D ≤ Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d2.kp) ∧ AutomorphyLiftingStatement.Irr D (ArtinGalois.BMid.castRepDimension h d4.r) ∧
      ∃ S : Finset (Matrix (Fin p) (Fin p) (Ql p)), ∀ g ∈ D, ∃ s ∈ S, ∃ c : Ql p, (ArtinGalois.BMid.castRepDimension h d4.r g).val = c • s := by
  obtain ⟨hrep, hcsd, -, -, -, P, -, -, hPk', hPirr, S, hS⟩ := hP p d1 d2 d3 d4
  have hG := (gal_quadraticExtension_realSubfield (d2 := d2)).le
  have hG' := (gal_quadraticExtension_realSubfield (d2 := d2)).ge
  have hrep' := castRank_of_pred h d4.r (fun m r => IsRep d2.k r) hrep
  have hcsd' := castRank_of_pred h d4.r (fun m r => IsConjugateSelfDual₃ d2.k r) hcsd
  have hirr' := castRank_of_pred h d4.r (fun m r => AutomorphyLiftingStatement.Irr (AutomorphyLiftingStatement.loc d2.k P) r) hPirr
  have hred' := castRank_of_pred h d4.r (fun m r => RedIs d2.k r d3.residualCharpoly) (by letI := d4.cm; exact d4.linked.red)
  have hS' := castRank_of_pred h d4.r (fun m r => ∃ S : Finset (Matrix (Fin m) (Fin m) (Ql p)),
    ∀ g ∈ AutomorphyLiftingStatement.loc d2.k P, ∃ s ∈ S, ∃ c : Ql p, (r g).val = c • s) ⟨S, hS⟩
  obtain ⟨c', hc'⟩ := cc_exists d9 hC hD
  obtain ⟨-, hc'δ, hcc⟩ := ArtinGaloisProofs.PolarizedExtensionReduction.cc_facts d9 hc'
  have hDk : AutomorphyLiftingStatement.loc d2.k P ≤ Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d2.kp) := inf_le_right.trans hG'
  refine ⟨isRep_mono hrep' hG, irr_mono hirr' hDk,
    conjugateSelfDual_restrict hrep' hcsd' hG hc' (ArtinGaloisProofs.InducedHodgeTateWeightStep.complexConjugation_mem_gal_plusField (d2 := d2) hc') hc'δ hcc ⟨_, sq_spec _⟩,
    redBar_of hred' hG, AutomorphyLiftingStatement.loc d2.k P, hPk'.trans (CharactersWithLocalConditions.Gal_anti k'F_le), hDk, hirr', hS'⟩

end data
end ArtinGaloisProofs.B3pre1
