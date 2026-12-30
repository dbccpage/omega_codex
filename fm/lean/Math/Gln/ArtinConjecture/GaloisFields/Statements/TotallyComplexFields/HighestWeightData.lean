import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.RCt
open AutomorphicCohomology (cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology TS principalLevel₂ heckeEigensystemOfHom IsSph)
def HighestWeightDataExist : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ),
  (∀ (δ : Type) [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ), IsAlgebraicRepresentationGL W →
    ∃ (r : ℕ) (l : Fin r → WeightWithModels E N) (p : ∀ j, Matrix (l j).δ δ ℂ) (s : ∀ j, Matrix δ (l j).δ ℂ), ∑ j, s j * p j = 1 ∧ ∀ j γ,
      p j * W γ = Matrix.of ((l j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) * p j ∧
      W γ * s j = s j * Matrix.of ((l j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) ∧
  ∀ l : WeightWithModels E N, (∃ W : GLq E N →* Matrix l.δ l.δ ℂ, IsAlgebraicRepresentationGL W ∧
      ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) ∧
    ∃ (l' : WeightWithModels E N) (P : Matrix l'.δ l.δ ℂ) (P' : Matrix l.δ l'.δ ℂ), l'.a = l.a ∧ P * P' = 1 ∧ P' * P = 1 ∧
      (∀ x, P * Matrix.of (l.ent x) = Matrix.of (l'.ent x) * P) ∧
      ∀ i, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), (l'.ξ i k)ᴴ * l'.ξ i k = 1 ∧ (l'.ξ' i k)ᴴ * l'.ξ' i k = 1
def TopN (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ) : Prop := ∀ (wt : (E →+* ℂ) → Fin N → ℤ) (V : Type)
  [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq E N) V) (L : Level ℂ (GLa E N)) (S : Finset (Pl E)) (T : Type)
  [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T) (k : ℕ), IsWt wt ρ → IsLevelOutsideGL L S →
  (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, IsSphericalHeckeOperatorGL a v j (s v j)) → ¬ LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a ρ (rationalToAdelicGL₅ E N) k) →
  ¬ IsIsobaricSystem N 2 S (fun v j => θ (s v j)) → (cohomologyBottomDegree E N ≤ k ∧ k ≤ cohomologyBottomDegree E N + lz E N) ∧ ∃ Pi : Cusp E (Fin N), Pi.Wt wt ∧ LocEig a θ Pi
def TopOf : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ), 0 < N →
  (∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → ParabolicCohomologyVanishing₂ E N 2 σ) → TopN E N
def Step : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ),
  (∀ N' < N, 0 < N' → ∀ σ, ParabolicCohomologyVanishing₂ E N' 1 σ) → ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → ParabolicCohomologyVanishing₂ E N 2 σ
def ParDOf : Prop := HighestWeightDataExist → Step → TopOf → ParDAll
end ArtinGalois.RCt
