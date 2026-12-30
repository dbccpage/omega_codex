import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverTower.TranscendentalCoordinate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.FieldActions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.CurveTower.CuspPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Isomorphism

namespace AbsoluteGrothendieck.LocalLinesDensityOne.T1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Mf : Type} [Field Mf] [Algebra (Qb p) Mf] {F1 : Type} [Group F1]

def CoverFieldWithCoordinate (_π1 : GaM Mf →* F1) (_t : Mf) : Type := KernelFixedField₃ _π1

section
variable (π1 : GaM Mf →* F1) (t : Mf) [Fact (Transcendental (Qb p) t)]
instance : Field (CoverFieldWithCoordinate π1 t) := inferInstanceAs (Field (KernelFixedField₃ π1))
instance : Algebra (Qb p) (CoverFieldWithCoordinate π1 t) := inferInstanceAs (Algebra (Qb p) (KernelFixedField₃ π1))
instance : Algebra (FieldWithCoordinate t) (CoverFieldWithCoordinate π1 t) := inferInstanceAs (Algebra Mf (KernelFixedField₃ π1))
instance : IsScalarTower (Qb p) (FieldWithCoordinate t) (CoverFieldWithCoordinate π1 t) := inferInstanceAs (IsScalarTower (Qb p) Mf (KernelFixedField₃ π1))
instance : Algebra (RatFunc (Qb p)) (CoverFieldWithCoordinate π1 t) :=
  ((algebraMap (FieldWithCoordinate t) (CoverFieldWithCoordinate π1 t)).comp (algebraMap (RatFunc (Qb p)) (FieldWithCoordinate t))).toAlgebra
instance : IsScalarTower (RatFunc (Qb p)) (FieldWithCoordinate t) (CoverFieldWithCoordinate π1 t) := IsScalarTower.of_algebraMap_eq fun _ => rfl
instance : IsScalarTower (Qb p) (RatFunc (Qb p)) (CoverFieldWithCoordinate π1 t) := IsScalarTower.of_algebraMap_eq fun s => by
  rw [IsScalarTower.algebraMap_apply (RatFunc (Qb p)) (FieldWithCoordinate t) (CoverFieldWithCoordinate π1 t),
    ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) (FieldWithCoordinate t), ← IsScalarTower.algebraMap_apply]

theorem algebraMap_X_coverFieldWithCoordinate : algebraMap (RatFunc (Qb p)) (CoverFieldWithCoordinate π1 t) RatFunc.X = algebraMap Mf (KernelFixedField₃ π1) t :=
  congrArg (algebraMap (FieldWithCoordinate t) (CoverFieldWithCoordinate π1 t)) (algebraMap_X_fieldWithCoordinate t)
end

end
end AbsoluteGrothendieck.LocalLinesDensityOne.T1
