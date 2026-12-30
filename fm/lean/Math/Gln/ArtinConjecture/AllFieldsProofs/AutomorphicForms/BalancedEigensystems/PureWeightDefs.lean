import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.WeightedDefs
set_option autoImplicit false
open Filter
open scoped Classical
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def IsPureOfWeight₃ {E : CharactersWithLocalConditions.Fld} {N : ℕ} (a : (E →+* ℂ) → Fin N → ℤ) (w : ℝ) : Prop :=
  ∀ (τ : E →+* ℂ) (i : Fin N),
    ((a τ i + a (NumberField.ComplexEmbedding.conjugate τ) i.rev : ℤ) : ℝ) + ((N : ℝ) - 1) = w

def stp (N : ℕ) (σ : Finset ℕ) : ℕ := (σ.filter fun j => 0 < j ∧ j < N).card

def BalancedEigensystemUpperBound (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ) (σ : Finset ℕ) : Prop :=
  ∀ (S : Finset (AdelicSymplecticBasics.Pl E)) (m : AdelicSymplecticBasics.Pl E → ℕ) (a : (AutomorphicCohomology.principalLevel₂ N m).Act (AutomorphicCohomology.TS S N)) (l : ArtinGalois.RCt.WeightWithModels E N)
    (W : ArithmeticGroupCohomology.GLq E N →* Matrix l.δ l.δ ℂ) (θ : AutomorphicCohomology.TS S N →ₐ[ℂ] ℂ) (k : ℕ) (w : ℝ),
    (∀ v ∉ S, m v = 0) → AutomorphicCohomology.IsSph a →
    (∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) →
    IsBalancedOfWeight w N (AutomorphicCohomology.heckeEigensystemOfHom θ) →
    ¬ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ)
      (AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep (W.comp (AutomorphicCohomology.standardParabolic E N σ).subtype)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E N).comp (AutomorphicCohomology.standardParabolic E N σ).subtype) k) →
    IsPureOfWeight₃ l.a w ∧ k + stp N σ ≤ AutomorphicCohomology.cohomologyBottomDegree E N + AutomorphicCohomology.lz E N

end ArtinAllFieldsProofs.P3_11
