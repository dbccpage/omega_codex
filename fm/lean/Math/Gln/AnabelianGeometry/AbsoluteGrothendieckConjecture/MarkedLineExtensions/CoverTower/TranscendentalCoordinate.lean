import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.LocalLinesDensityOne.T1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ClassGroupPTorsion Polynomial
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Mf : Type} [Field Mf] [Algebra (Qb p) Mf]

def co (t : Mf) [h : Fact (Transcendental (Qb p) t)] : RatFunc (Qb p) →ₐ[Qb p] Mf :=
  RatFunc.liftAlgHom (aeval t)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.1 h.out))

theorem co_X (t : Mf) [Fact (Transcendental (Qb p) t)] : co (p := p) t RatFunc.X = t := by
  rw [co, RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X, aeval_X, map_one, div_one]

def FieldWithCoordinate (_t : Mf) : Type := Mf

section
variable (t : Mf) [Fact (Transcendental (Qb p) t)]
instance : Field (FieldWithCoordinate t) := inferInstanceAs (Field Mf)
instance : Algebra (Qb p) (FieldWithCoordinate t) := inferInstanceAs (Algebra (Qb p) Mf)
instance : Algebra Mf (FieldWithCoordinate t) := inferInstanceAs (Algebra Mf Mf)
instance : Algebra (RatFunc (Qb p)) (FieldWithCoordinate t) := (co t).toRingHom.toAlgebra
instance : IsScalarTower (Qb p) Mf (FieldWithCoordinate t) := inferInstanceAs (IsScalarTower (Qb p) Mf Mf)
instance : FiniteDimensional Mf (FieldWithCoordinate t) := inferInstanceAs (FiniteDimensional Mf Mf)
instance : IsScalarTower (Qb p) (RatFunc (Qb p)) (FieldWithCoordinate t) :=
  IsScalarTower.of_algebraMap_eq fun s => ((co t).commutes s).symm

theorem algebraMap_X_fieldWithCoordinate : algebraMap (RatFunc (Qb p)) (FieldWithCoordinate t) RatFunc.X = algebraMap Mf (FieldWithCoordinate t) t := co_X t

variable [Algebra (RatFunc (Qb p)) Mf] [FiniteDimensional (RatFunc (Qb p)) Mf]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) Mf]

instance instFiniteDimFieldWithCoordinate : FiniteDimensional (RatFunc (Qb p)) (FieldWithCoordinate t) := by
  have h1 := ((FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds (Qb p) Mf) t (Fact.out)).1
  obtain ⟨B, hB⟩ := h1.fg_top
  have hle : (Qb p)⟮t⟯ ≤ (co t).fieldRange :=
    IntermediateField.adjoin_simple_le_iff.2 ⟨RatFunc.X, co_X t⟩
  let B' : Finset (FieldWithCoordinate t) := B
  refine ⟨⟨B', eq_top_iff.2 fun z _ => ?_⟩⟩
  have key : ∀ y : Mf, y ∈ Submodule.span (Qb p)⟮t⟯ (B : Set Mf) →
      (show FieldWithCoordinate t from y) ∈ Submodule.span (RatFunc (Qb p)) (B' : Set (FieldWithCoordinate t)) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      obtain ⟨r, hr⟩ := hle c.2
      have e : (show FieldWithCoordinate t from c • x) = r • (show FieldWithCoordinate t from x) := by
        rw [Algebra.smul_def r]
        exact (congrArg (· * x) hr).symm
      rw [e]
      exact Submodule.smul_mem _ r hx
  exact key z (by rw [hB]; trivial)

theorem genus_fieldWithCoordinate : FunctionFieldAdelesRiemannRoch.gen (Qb p) (FieldWithCoordinate t) = FunctionFieldAdelesRiemannRoch.gen (Qb p) Mf := by
  refine le_antisymm ?_ ((FunctionFieldAdelesRiemannRoch.curveUniqueness_holds₂ (Qb p) Mf) (FieldWithCoordinate t)).1
  let _ : Algebra (FieldWithCoordinate t) Mf := inferInstanceAs (Algebra Mf Mf)
  have : FiniteDimensional (FieldWithCoordinate t) Mf := inferInstanceAs (FiniteDimensional Mf Mf)
  have : IsScalarTower (Qb p) (FieldWithCoordinate t) Mf := inferInstanceAs (IsScalarTower (Qb p) Mf Mf)
  exact ((FunctionFieldAdelesRiemannRoch.curveUniqueness_holds₂ (Qb p) (FieldWithCoordinate t)) Mf).1
end

end
end AbsoluteGrothendieck.LocalLinesDensityOne.T1
