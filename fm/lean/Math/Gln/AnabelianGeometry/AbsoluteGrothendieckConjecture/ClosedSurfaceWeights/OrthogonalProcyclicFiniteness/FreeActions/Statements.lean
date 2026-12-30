import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev zmodMeasure (X : Type) [TopologicalSpace X] : Type :=
  LocallyConstant X (ZMod p) →ₗ[ZMod p] ZMod p

def zmodMeasureAction {F X : Type} [Group F] [TopologicalSpace X] [MulAction F X] [ContinuousConstSMul F X]
    (g : F) (μ : zmodMeasure p X) : zmodMeasure p X :=
  μ ∘ₗ LocallyConstant.comapₗ (ZMod p) ⟨fun x => g • x, continuous_const_smul g⟩

def isZModMeasureCrossedMap {F X : Type} [Group F] [TopologicalSpace F] [TopologicalSpace X] [MulAction F X]
    [ContinuousConstSMul F X] (u : F → zmodMeasure p X) : Prop :=
  (∀ g h : F, u (g * h) = u g + zmodMeasureAction p g (u h)) ∧ ∀ f, IsLocallyConstant (fun g => u g f)

def isMeasureCoboundary {F X : Type} [Group F] [TopologicalSpace X] [MulAction F X] [ContinuousConstSMul F X]
    (u : F → zmodMeasure p X) : Prop :=
  ∃ μ : zmodMeasure p X, ∀ g : F, u g = μ - zmodMeasureAction p g μ

def regularCrossedMapsCoboundary (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] : Prop :=
  ∀ u : F → zmodMeasure p F, isZModMeasureCrossedMap p u → isMeasureCoboundary p u

def surfaceRegularCrossedMapsCoboundary : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b → regularCrossedMapsCoboundary p F

def existsEquivariantMapOfFree : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [MulAction F X] [ContinuousSMul F X],
    (∀ (g : F) (x : X), g • x = x → g = 1) →
      ∃ π : X → F, Continuous π ∧ ∀ (g : F) (x : X), π (g • x) = g * π x

def locallyConstantProdEqSum : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    (f : LocallyConstant (X × Y) (ZMod p)), ∃ (n : ℕ) (a : Fin n → LocallyConstant X (ZMod p))
      (b : Fin n → LocallyConstant Y (ZMod p)), ∀ x y, f (x, y) = ∑ i, a i x * b i y

def crossedMapsCoboundaryOfFree : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], regularCrossedMapsCoboundary p F →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
      [MulAction F X] [ContinuousSMul F X], (∀ (g : F) (x : X), g • x = x → g = 1) →
      ∀ u : F → zmodMeasure p X, isZModMeasureCrossedMap p u → isMeasureCoboundary p u

def crossedMapsCoboundarySurfaceGroup : Prop :=
  surfaceRegularCrossedMapsCoboundary p →
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
      [MulAction F X] [ContinuousSMul F X], (∀ (g : F) (x : X), g • x = x → g = 1) →
      ∀ u : F → zmodMeasure p X, isZModMeasureCrossedMap p u → isMeasureCoboundary p u

def transferFromSmallNormalVanishes : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b → ∀ U : Subgroup F, IsOpen (U : Set F) → U.Normal →
      ∃ U' : Subgroup F, IsOpen (U' : Set F) ∧ U'.Normal ∧ U' ≤ U ∧
        ∀ [(U'.subgroupOf U).FiniteIndex] (ϕ : U'.subgroupOf U →* Multiplicative (ZMod p)),
          IsLocallyConstant (fun x : U'.subgroupOf U => ϕ x) → ∀ h : U, ϕ.transfer h = 1

def invariantMeasureEqZeroOfFree : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → Infinite F →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
      [MulAction F X] [ContinuousSMul F X], (∀ (g : F) (x : X), g • x = x → g = 1) →
      ∀ μ : zmodMeasure p X, (∀ g : F, zmodMeasureAction p g μ = μ) → μ = 0

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
