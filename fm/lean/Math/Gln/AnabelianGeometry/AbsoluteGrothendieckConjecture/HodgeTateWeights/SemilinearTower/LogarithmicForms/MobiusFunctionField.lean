import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.MobiusCoordinate

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section

open Polynomial
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]

def invertedCoordField (F : Type) {k : Type} (_α : k) : Type := F

variable (α : k)
instance : Field (invertedCoordField F α) := inferInstanceAs (Field F)
instance : Algebra k (invertedCoordField F α) := inferInstanceAs (Algebra k F)
instance invertedCoordField_algebra_ratFunc : Algebra (RatFunc k) (invertedCoordField F α) :=
  ((algebraMap (RatFunc k) F).comp (mobiusSubst₂ α).toRingHom).toAlgebra

theorem algebraMap_invertedCoordField_eq (r : RatFunc k) :
    (algebraMap (RatFunc k) (invertedCoordField F α) r : F) = algebraMap (RatFunc k) F (mobiusSubst₂ α r) := rfl

instance : IsScalarTower k (RatFunc k) (invertedCoordField F α) := IsScalarTower.of_algebraMap_eq fun c => by
  show algebraMap k F c = algebraMap (RatFunc k) F (mobiusSubst₂ α (algebraMap k (RatFunc k) c))
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

instance [FiniteDimensional (RatFunc k) F] : FiniteDimensional (RatFunc k) (invertedCoordField F α) := by
  let b := Module.finBasis (RatFunc k) F
  let v : Fin (Module.finrank (RatFunc k) F) → invertedCoordField F α := fun i => (b i : F)
  refine Module.Finite.of_surjective (Fintype.linearCombination (RatFunc k) v) fun z => ?_
  refine ⟨fun i => mobiusSubstInv α (b.repr z i), ?_⟩
  rw [Fintype.linearCombination_apply]
  have : ∀ i, (mobiusSubstInv α (b.repr z i) • v i : invertedCoordField F α) = (b.repr z i • b i : F) := by
    intro i
    rw [Algebra.smul_def, Algebra.smul_def]
    show algebraMap (RatFunc k) F (mobiusSubst₂ α (mobiusSubstInv α _)) * _ = _
    rw [mobiusSubst_mobiusSubstInv]
  simp only [this]
  exact b.sum_repr z

theorem algebraMap_invertedCoordField_X₂ : (algebraMap (RatFunc k) (invertedCoordField F α) RatFunc.X : F) =
    (algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α)⁻¹ := by
  rw [algebraMap_invertedCoordField_eq, mobiusSubst_X, map_inv₀, map_sub, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
