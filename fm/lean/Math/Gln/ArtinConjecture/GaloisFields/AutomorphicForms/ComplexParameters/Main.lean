import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.Induction
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.Fam

theorem uniqueComplexParameter_holds : ArtinGalois.Fam.UniqueComplexParameter₂ := by
  unfold ArtinGalois.Fam.UniqueComplexParameter₂ ArtinGalois.Fam.ForAllSphericalCuspForms
  intro K _ n φ hn hc w hw
  obtain ⟨π, -, hP, -⟩ := ArtinGaloisProofs.F8B_inf.core hn φ hc.1 hc.2
  exact ⟨_, (hP w hw _).2 rfl, fun P h => (hP w hw P).1 h⟩

theorem baseChangeAtInfinityOfMultOne_holds₂ : ArtinGalois.Fam.BaseChangeAtInfinityOfMultOne := by
  unfold ArtinGalois.Fam.BaseChangeAtInfinityOfMultOne ArtinGalois.Fam.BaseChangeExactAtInfinity ArtinGalois.Fam.AllStep
  intro _ _ hL K K' _ _ _ h l σ η hl hc _ _ _ n
  exact ⟨fun φ φ' hbc e' P => ArtinGaloisProofs.F8B_inf.part1 h hl hc hL φ φ' hbc e' P,
    fun m φ' φ hc' hcφ hai e P hP => ArtinGaloisProofs.F8B_inf.part2 h hl hc hL φ' φ hc' hcφ hai e P hP⟩

end ArtinGalois.Fam
