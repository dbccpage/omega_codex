import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.BorelWeil.Statement
set_option autoImplicit false
open scoped Pointwise Topology
open NumberField
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def IntegralWeightHeckeData.BorelWeilMatchWeights {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {O : Type} [CommRing O] (ι : O →+* ℂ)
    {T₁ : Subgroup (ArithmeticGroupCohomology.GLa E N)} (lam : T₁ →* Oˣ) (k : (E →+* ℂ) → Fin N → ℤ)
    (ext : (E →+* ℂ) → Σ w : AdelicSymplecticBasics.Pl E, (AdelicSymplecticBasics.Fv E w →+* ℂ)) : Prop :=
  ∀ t : T₁, ι ((lam t : Oˣ) : O) =
    ∏ τ, ∏ j : Fin N, ((ext τ).2 ((ArithmeticGroupCohomology.localComponentGL (ext τ).1 (t : ArithmeticGroupCohomology.GLa E N)).val (Fin.rev j) (Fin.rev j))) ^ (-(j : ℤ) - k τ j)

def IntegralWeightHeckeData.rhoShiftedWeight {E : CharactersWithLocalConditions.Fld} {N : ℕ} (k : (E →+* ℂ) → Fin N → ℤ) : (E →+* ℂ) → Fin N → ℤ :=
  fun τ j => k τ j - ((N : ℤ) - 1 - (j : ℤ))

def ExistsHighestWeightLatticeDatum : Prop := BorelWeil →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ), 0 < N →
  ∀ (p : ℕ) [Fact p.Prime] (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))), ArithmeticGroupCohomology.IsLev Kt →
  ∀ (O : Type) [CommRing O] [IsDomain O] [Algebra ℤ_[p] O] (ι : O →+* ℂ), Function.Injective ι →
  ∀ (k : (E →+* ℂ) → Fin N → ℤ), (∀ τ, StrictAnti (k τ)) →
  ∀ (ext : (E →+* ℂ) → Σ w : AdelicSymplecticBasics.Pl E, (AdelicSymplecticBasics.Fv E w →+* ℂ)),
    (∀ τ, (p : 𝓞 E) ∈ (ext τ).1.asIdeal) → (∀ τ x, (ext τ).2 (algebraMap E (AdelicSymplecticBasics.Fv E (ext τ).1) x) = τ x) →
    (∀ τ, ∀ y ∈ (ext τ).1.adicCompletionIntegers E, ∃ o : O, ι o = (ext τ).2 y) →
  ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (Np T₁ J Jm : Subgroup (ArithmeticGroupCohomology.GLa E N)) (hT : T₁ ≤ J) (hJm : Jm ≤ J),
    (∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) → (∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) → (∀ g, g ∈ J ↔ GLIwahoriLevelData.IsInCongruenceLevel p b Kt g) →
    (∀ g, g ∈ Jm ↔ GLIwahoriLevelData.IsLowerUnipotentCongruence p b g) →
    ∀ lam : T₁ →* Oˣ, IntegralWeightHeckeData.BorelWeilMatchWeights ι lam k ext →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module O V) (σ : Representation O J V) (v : V) (ell : V →ₗ[O] O),
      Module.Free O V ∧ Module.Finite O V ∧ SchwartzLifting.IwahoriModuleHypotheses p Np J Jm T₁ σ hJm hT lam v ell

end ArtinAllFieldsProofs.P3_11
