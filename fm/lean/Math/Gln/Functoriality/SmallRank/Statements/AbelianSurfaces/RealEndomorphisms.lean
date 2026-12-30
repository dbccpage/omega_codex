import Gln.Functoriality.SmallRank.Statements.AbelianSurfaces.Modularity
open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj
noncomputable section
namespace AbelianSurfaceModularity
structure IsProperSurface (A : Over (Spec (.of ℚ))) [GrpObj A] : Prop where
  smooth : SmoothOfRelativeDimension 2 A.hom
  proper : IsProper A.hom
  connected : GeometricallyConnected A.hom
def EndRealNeInt (A : Over (Spec (.of ℚ))) [GrpObj A] : Prop :=
  ∃ u : A ⨯ pt ℝ ⟶ A, prod.lift 1 (𝟙 _) ≫ u = 1 ∧ ∀ n : ℤ, u ≠ prod.fst ^ n
def Main : Prop := ∀ (A : Over (Spec (.of ℚ))) [GrpObj A], IsProperSurface A →
  PotentiallyAbelian A ∨ EndRealNeInt A → Modular A
end AbelianSurfaceModularity
