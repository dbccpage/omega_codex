import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.SignedFundamentalDomain
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology MeasureTheory
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

theorem headSteps12Of_holds : ArtinAllFieldsProofs.Z.X.HeadSteps12Of := by
  unfold ArtinAllFieldsProofs.Z.X.HeadSteps12Of
  intro hD h1 h2
  unfold ArtinAllFieldsProofs.Z.X.HeadSteps12
  intro p _ ι E _ _ ιE hstd K _ _ _ n u htop hu hfree
  obtain ⟨ε, hε⟩ := hD p ι E ιE hstd K n u htop hu hfree
  refine ⟨ε, fun k hk h hS hsupp hinv => ?_⟩
  have H : StepHyp ι E ιE K u k h := ⟨htop, hu, hfree, hk, hS, hsupp, hinv⟩
  exact ⟨h1 p ι E ιE hstd K n u k h H, h2 p ι E ιE hstd K n u ε hε k h H⟩

end ArtinAllFieldsProofs.Z.X
