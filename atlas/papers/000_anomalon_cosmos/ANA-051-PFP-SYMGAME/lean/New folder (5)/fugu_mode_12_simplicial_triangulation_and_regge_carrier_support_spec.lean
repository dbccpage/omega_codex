import Mathlib

inductive CarrierType where
  | continuousManifold
  | discreteLattice
  | finiteSimplicialComplex
  deriving DecidableEq, Repr

inductive AdmissibleOperator where
  | continuousIntegration
  | discreteSummation
  | cochainCoboundary
  deriving DecidableEq, Repr

def admissibleOperator : CarrierType → AdmissibleOperator
  | CarrierType.continuousManifold => AdmissibleOperator.continuousIntegration
  | CarrierType.discreteLattice => AdmissibleOperator.discreteSummation
  | CarrierType.finiteSimplicialComplex => AdmissibleOperator.cochainCoboundary

theorem carrierType_disjoint :
    CarrierType.continuousManifold ≠ CarrierType.discreteLattice ∧
    CarrierType.continuousManifold ≠ CarrierType.finiteSimplicialComplex ∧
    CarrierType.discreteLattice ≠ CarrierType.finiteSimplicialComplex := by
  decide

theorem carrierType_exhaustive (t : CarrierType) :
    t = CarrierType.continuousManifold ∨
    t = CarrierType.discreteLattice ∨
    t = CarrierType.finiteSimplicialComplex := by
  cases t with
  | continuousManifold => exact Or.inl rfl
  | discreteLattice => exact Or.inr (Or.inl rfl)
  | finiteSimplicialComplex => exact Or.inr (Or.inr rfl)

inductive ProtoSupportObligation where
  | has_support
  | has_addressability
  | has_distinguishability
  | has_orientation
  | has_boundary_capacity
  | has_witnessability
  | has_markability
  deriving DecidableEq, Repr

def protoSupportObligations : List ProtoSupportObligation :=
  [ ProtoSupportObligation.has_support
  , ProtoSupportObligation.has_addressability
  , ProtoSupportObligation.has_distinguishability
  , ProtoSupportObligation.has_orientation
  , ProtoSupportObligation.has_boundary_capacity
  , ProtoSupportObligation.has_witnessability
  , ProtoSupportObligation.has_markability
  ]

theorem protoSupportObligations_length : protoSupportObligations.length = 7 := rfl

structure ProtoSupport (C : Type) where
  has_support : Nonempty C
  has_addressability : C → C → Prop
  has_distinguishability : ∀ u v : C, u ≠ v → has_addressability u v
  has_orientation : C → C → Prop
  has_boundary_capacity : C → Prop
  has_witnessability : C → Type
  has_markability : C → C → Type

structure PreCarrier where
  Space : Type
  proto : ProtoSupport Space

structure TypeableCarrier where
  carrier : PreCarrier
  kind : CarrierType

inductive StructureUse where
  | carrierStructure
  | differenceStructure
  deriving DecidableEq, Repr

theorem structureUse_distinct :
    StructureUse.carrierStructure ≠ StructureUse.differenceStructure := by
  decide

structure TypedBoundary where
  inside : Type
  outside : Type
  separates : inside → outside → Prop

inductive CarrierTrilemmaBranch where
  | differenceNotPrimitive
  | carrierIsRepresentedDifference
  | typedBoundaryCutsLoop

def CarrierTrilemma : Prop := Nonempty CarrierTrilemmaBranch

theorem carrier_trilemma : CarrierTrilemma :=
  ⟨CarrierTrilemmaBranch.differenceNotPrimitive⟩

structure DifferenceCarrier where
  V : Type
  E : Type
  src : E → V
  tgt : E → V
  orientation : ∀ e : E, src e ≠ tgt e

def difference (C : DifferenceCarrier) (f : C.V → ℚ) (e : C.E) : ℚ :=
  f (C.tgt e) - f (C.src e)

theorem difference_formula (C : DifferenceCarrier) (f : C.V → ℚ) (e : C.E) :
    difference C f e = f (C.tgt e) - f (C.src e) := rfl

structure FiniteSimplicialComplex where
  V : Type
  E : Type
  F : Type
  src : E → V
  tgt : E → V
  orientation : ∀ e : E, src e ≠ tgt e
  fintypeV : Fintype V
  fintypeE : Fintype E
  fintypeF : Fintype F
  boundary : F → List (E × Bool)
  cellWeight : F → ℚ

def FiniteSimplicialComplex.toDifference (K : FiniteSimplicialComplex) : DifferenceCarrier where
  V := K.V
  E := K.E
  src := K.src
  tgt := K.tgt
  orientation := K.orientation

abbrev Cochain0 (K : FiniteSimplicialComplex) : Type := K.V → ℚ
abbrev Cochain1 (K : FiniteSimplicialComplex) : Type := K.E → ℚ
abbrev Cochain2 (K : FiniteSimplicialComplex) : Type := K.F → ℚ

def d0 (K : FiniteSimplicialComplex) (f : Cochain0 K) : Cochain1 K :=
  fun e => f (K.tgt e) - f (K.src e)

theorem d0_formula (K : FiniteSimplicialComplex) (f : Cochain0 K) (e : K.E) :
    d0 K f e = f (K.tgt e) - f (K.src e) := rfl

theorem d0_eq_difference (K : FiniteSimplicialComplex) (f : Cochain0 K) (e : K.E) :
    d0 K f e = difference (FiniteSimplicialComplex.toDifference K) f e := rfl

def signedEvaluation (K : FiniteSimplicialComplex) (α : Cochain1 K) (eb : K.E × Bool) : ℚ :=
  if eb.2 then α eb.1 else -(α eb.1)

def d1 (K : FiniteSimplicialComplex) (α : Cochain1 K) : Cochain2 K :=
  fun f => List.sum ((K.boundary f).map (signedEvaluation K α))

theorem d1_formula (K : FiniteSimplicialComplex) (α : Cochain1 K) (f : K.F) :
    d1 K α f = List.sum ((K.boundary f).map (signedEvaluation K α)) := rfl

structure ContinuousManifoldCarrier where
  a : ℝ
  b : ℝ
  h : a ≤ b

namespace ContinuousManifoldCarrier

def space (C : ContinuousManifoldCarrier) : Type :=
  {x : ℝ // C.a ≤ x ∧ x ≤ C.b}

structure LebesgueMeasure (C : ContinuousManifoldCarrier) where
  measure : (C.space → Prop) → ℝ

structure DifferentialOneForm (C : ContinuousManifoldCarrier) where
  toFun : C.space → ℝ

structure ContinuousIntegrationOperator (C : ContinuousManifoldCarrier) where
  integrate : (C.space → ℝ) → ℝ

end ContinuousManifoldCarrier

structure DiscreteLatticeCarrier where
  a : ℤ
  b : ℤ
  h : a ≤ b

namespace DiscreteLatticeCarrier

def space (C : DiscreteLatticeCarrier) : Type :=
  {x : ℤ // C.a ≤ x ∧ x ≤ C.b}

structure CountingMeasure (C : DiscreteLatticeCarrier) where
  measure : (C.space → Prop) → ℤ

structure Step (C : DiscreteLatticeCarrier) where
  step : ℤ

structure DiscreteSummationOperator (C : DiscreteLatticeCarrier) where
  sum : (C.space → ℚ) → ℚ

end DiscreteLatticeCarrier

def carrierKindContinuous (C : ContinuousManifoldCarrier) : CarrierType :=
  CarrierType.continuousManifold

def carrierKindDiscrete (C : DiscreteLatticeCarrier) : CarrierType :=
  CarrierType.discreteLattice

def carrierKindSimplicial (K : FiniteSimplicialComplex) : CarrierType :=
  CarrierType.finiteSimplicialComplex

theorem admissibleOperator_continuous (C : ContinuousManifoldCarrier) :
    admissibleOperator (carrierKindContinuous C) = AdmissibleOperator.continuousIntegration := rfl

theorem admissibleOperator_discrete (C : DiscreteLatticeCarrier) :
    admissibleOperator (carrierKindDiscrete C) = AdmissibleOperator.discreteSummation := rfl

theorem admissibleOperator_simplicial (K : FiniteSimplicialComplex) :
    admissibleOperator (carrierKindSimplicial K) = AdmissibleOperator.cochainCoboundary := rfl
