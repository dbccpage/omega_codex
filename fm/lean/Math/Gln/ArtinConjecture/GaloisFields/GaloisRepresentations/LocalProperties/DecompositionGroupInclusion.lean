import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
set_option autoImplicit false
open scoped NumberField Classical
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
noncomputable section
namespace ArtinGaloisProofs.FormLocalProperties

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2}

theorem isRep (d4 : I4 d3) : IsRep d2.k d4.r := by
  haveI := d4.cm
  exact d4.linked.bel.2.1

theorem stepHodgeTateWeights_global (hSH : ArtinGalois.AutomorphyLiftingGlobalData.StepHodgeTateWeights) (d4 : I4 d3) : HasStepHodgeTateWeights d2.k d3.b d4.κ d4.r := by
  haveI := d4.cm
  exact hSH p d3.b d4.κ d2.k d3.ι d4.f d4.r d4.linked.rank d4.linked.pol d4.linked.step d4.linked.bel

theorem loc_le {k k' : Fld} {P : Ideal Zb} (h : ∀ g ∈ DecompositionGroupAt P ⊓ Gal k, ∀ x ∈ k', g x = x) :
    AutomorphyLiftingStatement.loc k P ≤ Gal k' := by
  intro g hg
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => h g hg x hx

end ArtinGaloisProofs.FormLocalProperties
