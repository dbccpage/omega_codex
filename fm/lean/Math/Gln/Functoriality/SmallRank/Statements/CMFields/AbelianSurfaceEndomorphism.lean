import Gln.Functoriality.SmallRank.Statements.AbelianSurfaces.RealEndomorphisms
open CategoryTheory Limits AlgebraicGeometry AbelianSurfaceModularity
open scoped MonObj
noncomputable section
namespace AbelianSurfaceModularityStatement
variable (A : Over (Spec (.of ℚ))) [GrpObj A]
variable {A} in
def IsHom (u : A ⨯ pt Qbar ⟶ A) : Prop := ∀ (T : Over (Spec (.of ℚ))) (t : T ⟶ pt Qbar) (x y : T ⟶ A),
  prod.lift (x * y) t ≫ u = (prod.lift x t ≫ u) * (prod.lift y t ≫ u)
def HasEnd : Prop := ∃ (u : A ⨯ pt Qbar ⟶ A) (b : ℕ), IsHom u ∧ (∀ n : ℤ, u ≠ prod.fst ^ n) ∧ 0 < b ∧
  prod.lift u prod.snd ≫ u = prod.fst ^ b
def Main : Prop := ∀ (A : Over (Spec (.of ℚ))) [GrpObj A], IsProperSurface A → HasEnd A → Modular A
end AbelianSurfaceModularityStatement
