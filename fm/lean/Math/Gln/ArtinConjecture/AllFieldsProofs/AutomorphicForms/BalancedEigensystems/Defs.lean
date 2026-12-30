import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def Bal {E : CharactersWithLocalConditions.Fld} [NumberField E] (N : ℕ) (c : AdelicSymplecticBasics.Pl E → ℕ → ℂ) : Prop :=
  ∀ (π π' : AutomorphicTensorProduct.CF E) (x x' : ℝ),
    (π.f.twAbs (((N : ℂ) - π.rk) / 2)).IsRegularAlgebraic → (π'.f.twAbs (((N : ℂ) - π'.rk) / 2)).IsRegularAlgebraic →
    (π.f.twAbs x).Unitary → (π'.f.twAbs x').Unitary →
    (∀ᶠ v in cofinite, (π.f.loc v).Sph ∧ ∃ A : Multiset ℂ, A.card = N ∧
        (∀ k ∈ Finset.Icc 1 N, c v k = UnitaryTraceFormula.ev v N k A) ∧ AutomorphicTensorProduct.sat (π.f.loc v) ≤ A) →
    (∀ᶠ v in cofinite, (π'.f.loc v).Sph ∧ ∃ A : Multiset ℂ, A.card = N ∧
        (∀ k ∈ Finset.Icc 1 N, c v k = UnitaryTraceFormula.ev v N k A) ∧ AutomorphicTensorProduct.sat (π'.f.loc v) ≤ A) →
    x = x'

def BalancedTopDegreeCuspidal : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ), 0 < N →
  ∀ (wt : (E →+* ℂ) → Fin N → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq E N) V) (L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)) (S : Finset (AdelicSymplecticBasics.Pl E)) (T : Type)
    [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (s : AdelicSymplecticBasics.Pl E → ℕ → T) (k : ℕ),
    ArtinGalois.RCt.IsWt wt ρ → ArtinGalois.RCt.IsLevelOutsideGL L S →
    (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j)) →
    ¬ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (AutomorphicCohomology.coefficientCohomology a ρ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) k) →
    Bal N (fun v j => θ (s v j)) → AutomorphicCohomology.cohomologyBottomDegree E N + AutomorphicCohomology.lz E N ≤ k →
    k = AutomorphicCohomology.cohomologyBottomDegree E N + AutomorphicCohomology.lz E N ∧ ∃ Pi : AutomorphicRepresentationsGL.Cusp E (Fin N), Pi.Wt wt ∧ ArtinGalois.RCt.LocEig a θ Pi

end ArtinAllFieldsProofs.P3_11
