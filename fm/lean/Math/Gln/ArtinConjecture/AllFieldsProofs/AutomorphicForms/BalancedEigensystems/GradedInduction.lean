import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.PureWeightDefs
set_option autoImplicit false
open Filter
open scoped Classical
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def BalancedInductionStep : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ),
    (∀ N' < N, 0 < N' → ∀ σ : Finset ℕ, BalancedEigensystemUpperBound E N' σ) →
    ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → BalancedEigensystemUpperBound E N σ

def TopAtW (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ) : Prop :=
  ∀ (wt : (E →+* ℂ) → Fin N → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq E N) V) (L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)) (S : Finset (AdelicSymplecticBasics.Pl E)) (T : Type)
    [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (s : AdelicSymplecticBasics.Pl E → ℕ → T) (k : ℕ) (w : ℝ),
    ArtinGalois.RCt.IsWt wt ρ → ArtinGalois.RCt.IsLevelOutsideGL L S →
    (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j)) →
    ¬ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (AutomorphicCohomology.coefficientCohomology a ρ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) k) →
    IsBalancedOfWeight w N (fun v j => θ (s v j)) → AutomorphicCohomology.cohomologyBottomDegree E N + AutomorphicCohomology.lz E N ≤ k →
    k = AutomorphicCohomology.cohomologyBottomDegree E N + AutomorphicCohomology.lz E N ∧ ∃ Pi : AutomorphicRepresentationsGL.Cusp E (Fin N), Pi.Wt wt ∧ ArtinGalois.RCt.LocEig a θ Pi

def BalancedTopDegree : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ), 0 < N →
    (∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → BalancedEigensystemUpperBound E N σ) →
    (∀ σ : Finset ℕ, (¬∃ j ∈ σ, 0 < j ∧ j < N) → BalancedEigensystemUpperBound E N σ) ∧ TopAtW E N

end ArtinAllFieldsProofs.P3_11
