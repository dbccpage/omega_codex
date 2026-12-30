import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace ArtinGalois.Loc
def PotentialDiagonalisability₂ : Prop := ∀ (p n : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (U : Rep n (Ql p)), IsPadicPlace p k P → IsPotentiallyCrystallineAt k P U →
  ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ ∃ χ : Fin n → G → (Ql p)ˣ,
    RepAt k' P (TensorProductLifting.dg χ) ∧ CrysAt k' P (TensorProductLifting.dg χ) ∧ Approx k' P U (TensorProductLifting.dg χ)
end ArtinGalois.Loc
