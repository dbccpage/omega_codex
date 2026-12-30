import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.LocallyFreeOfRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.RankOneIffInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.Tilde
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isInvertible_tilde_of_projective_rankOne
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

theorem solution {R : CommRingCat.{u}} (P : ModuleCat.{u} R) [Module.Finite R P] [Module.Projective R P]
    (hrk : ∀ (K : Type u) [Field K] [Algebra R K], Module.finrank K (K ⊗[R] P) = 1) :
    Scheme.Modules.IsInvertible (tilde P) :=
  (AlgebraicGeometry.Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible (tilde P)).mp
    (AlgebraicGeometry.Scheme.Modules.isLocallyFreeOfRank_tilde P 1 hrk)
end S_AlgebraicGeometry_Scheme_Modules_isInvertible_tilde_of_projective_rankOne
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.Scheme.Modules.isInvertible_tilde_of_projective_rankOne
    {R : CommRingCat.{u}} (P : ModuleCat.{u} R) [Module.Finite R P] [Module.Projective R P]
    (hrk : ∀ (K : Type u) [Field K] [Algebra R K], Module.finrank K (K ⊗[R] P) = 1) :
    Scheme.Modules.IsInvertible (tilde P) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isInvertible_tilde_of_projective_rankOne.solution
end
