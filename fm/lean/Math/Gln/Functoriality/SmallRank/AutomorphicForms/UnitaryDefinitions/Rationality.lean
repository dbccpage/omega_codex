import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
open NumberField Polynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions UnitaryBaseChange
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
def DefiniteFormHeckeRationality : Prop := AllK fun k _ _ => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) Y, UnitaryLift.Unr k → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
  ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ (w : Pl k) ρ, cP w ≠ w → IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph → ∀ j,
    (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat ρ)).coeff j ∈ M
def RationalityDefiniteReduction : Prop := SpectralInputs → ConjugatePlaceComponent → DefiniteFormHeckeRationality
def CuspFormHeckeRationality : Prop := AllK fun k _ _ => ∀ (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)), 0 < N → P.IsRegularAlgebraicConjSelfDual →
  ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ w : Pl k, (P.loc w).Sph → ∀ j, (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w))).coeff j ∈ M
def RationalityWeakReduction : Prop := SpectralInputs → Down → DefiniteFormHeckeRationality → WeakGaloisRepresentationsOfCuspForms → CuspFormHeckeRationality
end UnitaryTraceFormula
