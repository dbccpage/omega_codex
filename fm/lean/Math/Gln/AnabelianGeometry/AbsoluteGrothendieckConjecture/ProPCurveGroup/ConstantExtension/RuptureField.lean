import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.CoefficientLifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.ConstantExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionResidues

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas Polynomial
noncomputable section

theorem powerBasis_ringHom_ext {K M L : Type} [Field K] [Field M] [Algebra K M] [CommRing L] (pb : PowerBasis K M)
    (f g : M →+* L) (h1 : ∀ r : K, f (algebraMap K M r) = g (algebraMap K M r))
    (h2 : f pb.gen = g pb.gen) : f = g := by
  letI : Algebra K L := (f.comp (algebraMap K M)).toAlgebra
  let f' : M →ₐ[K] L := { f with commutes' := fun _ => rfl }
  let g' : M →ₐ[K] L := { g with commutes' := fun r => (h1 r).symm }
  have h : f' = g' := pb.algHom_ext h2
  ext x
  exact congrArg (fun q : M →ₐ[K] L => q x) h

section
variable (k k' : Type) [Field k] [Field k'] [CharZero k] [CharZero k'] [IsAlgClosed k] [Algebra k k']
  (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M]
  [IsScalarTower k (RatFunc k) M]

def functionFieldPowerBasis : PowerBasis (RatFunc k) M := Field.powerBasisOfFiniteOfSeparable (RatFunc k) M

def constExtMinpoly : (RatFunc k')[X] := (minpoly (RatFunc k) (functionFieldPowerBasis k M).gen).map (constExt k k')

theorem irreducible_constExtMinpoly : Irreducible (constExtMinpoly k k' M) := by
  have hint : IsIntegral (RatFunc k) (functionFieldPowerBasis k M).gen := IsIntegral.of_finite _ _
  exact irreducible_map_constExt _ (minpoly.monic hint) (minpoly.irreducible hint)

instance instFactIrreducibleConstExtMinpoly : Fact (Irreducible (constExtMinpoly k k' M)) := ⟨irreducible_constExtMinpoly k k' M⟩

theorem eval_root_minpoly_constExt_eq_zero : eval₂ ((AdjoinRoot.of (constExtMinpoly k k' M)).comp (constExt k k')) (AdjoinRoot.root (constExtMinpoly k k' M))
    (minpoly (RatFunc k) (functionFieldPowerBasis k M).gen) = 0 := by
  rw [← eval₂_map]
  exact AdjoinRoot.eval₂_root _

def toConstantExtension₂ : M →+* AdjoinRoot (constExtMinpoly k k' M) := by
  letI : Algebra (RatFunc k) (AdjoinRoot (constExtMinpoly k k' M)) :=
    ((AdjoinRoot.of (constExtMinpoly k k' M)).comp (constExt k k')).toAlgebra
  exact ((functionFieldPowerBasis k M).lift (AdjoinRoot.root (constExtMinpoly k k' M)) (by rw [aeval_def]; exact eval_root_minpoly_constExt_eq_zero k k' M)).toRingHom

theorem ruptureEmbedding_algebraMap (g : RatFunc k) :
    toConstantExtension₂ k k' M (algebraMap (RatFunc k) M g) = AdjoinRoot.of (constExtMinpoly k k' M) (constExt k k' g) := by
  letI : Algebra (RatFunc k) (AdjoinRoot (constExtMinpoly k k' M)) :=
    ((AdjoinRoot.of (constExtMinpoly k k' M)).comp (constExt k k')).toAlgebra
  exact ((functionFieldPowerBasis k M).lift (AdjoinRoot.root (constExtMinpoly k k' M)) (by rw [aeval_def]; exact eval_root_minpoly_constExt_eq_zero k k' M)).commutes g

theorem ruptureEmbedding_gen : toConstantExtension₂ k k' M (functionFieldPowerBasis k M).gen = AdjoinRoot.root (constExtMinpoly k k' M) := by
  letI : Algebra (RatFunc k) (AdjoinRoot (constExtMinpoly k k' M)) :=
    ((AdjoinRoot.of (constExtMinpoly k k' M)).comp (constExt k k')).toAlgebra
  exact (functionFieldPowerBasis k M).lift_gen _ _

instance instFiniteDimAdjoinRootConstExt : FiniteDimensional (RatFunc k') (AdjoinRoot (constExtMinpoly k k' M)) :=
  (AdjoinRoot.powerBasis (irreducible_constExtMinpoly k k' M).ne_zero).finite

theorem algebraMap_adjoinRoot_constExtMinpoly (c : k') : algebraMap k' (AdjoinRoot (constExtMinpoly k k' M)) c =
    AdjoinRoot.of (constExtMinpoly k k' M) (algebraMap k' (RatFunc k') c) := rfl

theorem isConstExt_ruptureEmbedding : IsConstExt k k' (toConstantExtension₂ k k' M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    exact ruptureEmbedding_algebraMap k k' M g
  · intro c
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) M c, ruptureEmbedding_algebraMap, ext_constExt_C]
    rfl
  · rw [(AdjoinRoot.powerBasis (irreducible_constExtMinpoly k k' M).ne_zero).finrank, AdjoinRoot.powerBasis_dim, constExtMinpoly,
      natDegree_map_eq_of_injective (constExt k k').injective, (functionFieldPowerBasis k M).finrank,
      (functionFieldPowerBasis k M).natDegree_minpoly]

end
end
end AbsoluteGrothendieck.CurveSurfaceGroup
