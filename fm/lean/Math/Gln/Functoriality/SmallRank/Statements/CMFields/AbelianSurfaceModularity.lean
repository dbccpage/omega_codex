import Gln.Functoriality.SmallRank.Statements.AbelianSurfaces.RealEndomorphisms
open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj
noncomputable section
namespace ModularityOverCMFields
def HasPotentialRealMultiplication (A : Over (Spec (.of ℚ))) [GrpObj A] : Prop := ∃ (u : A ⨯ AbelianSurfaceModularity.pt AbelianSurfaceModularity.Qbar ⟶ A) (b : ℕ), 0 < b ∧
  prod.lift 1 (𝟙 _) ≫ u = 1 ∧ prod.lift u prod.snd ≫ u = prod.fst ^ b ∧ ∀ n : ℤ, u ≠ prod.fst ^ n
def PotentialRMSurfaceModularity : Prop := ∀ (A : Over (Spec (.of ℚ))) [GrpObj A], AbelianSurfaceModularity.IsProperSurface A → HasPotentialRealMultiplication A → AbelianSurfaceModularity.Modular A
end ModularityOverCMFields
