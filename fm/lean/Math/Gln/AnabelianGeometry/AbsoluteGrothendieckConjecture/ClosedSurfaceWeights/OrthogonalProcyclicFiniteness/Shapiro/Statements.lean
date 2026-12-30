import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev locallyConstantDual (X : Type) [TopologicalSpace X] : Type :=
  LocallyConstant X (ZMod p) →ₗ[ZMod p] ZMod p

def isInvariantFunctional {F X : Type} [Group F] [MulAction F X] [TopologicalSpace X] (c : F)
    (μ : locallyConstantDual p X) : Prop :=
  ∀ f f' : LocallyConstant X (ZMod p), (∀ x, f' x = f (c • x)) → μ f' = μ f

section
variable {F : Type} [Group F] [TopologicalSpace F]
def isCosetCrossedMap (U : Subgroup F) (u : F → F ⧸ U → ZMod p) : Prop :=
  (∀ q, IsLocallyConstant fun g => u g q) ∧ ∀ g h, u (g * h) = u g + fun q => u h (g⁻¹ • q)
def isCosetCoboundary (U : Subgroup F) (u : F → F ⧸ U → ZMod p) : Prop :=
  ∃ φ : F ⧸ U → ZMod p, ∀ g, u g = (fun q => φ (g⁻¹ • q)) - φ
def isLocallyConstantHomOn (U : Subgroup F) (l : F → ZMod p) : Prop :=
  IsLocallyConstant (fun x : U => l x) ∧ ∀ x ∈ U, ∀ y ∈ U, l (x * y) = l x + l y
def cosetPushforward {U' U : Subgroup F} (h : U' ≤ U) (u : F → F ⧸ U' → ZMod p) : F → F ⧸ U → ZMod p :=
  fun g q => ∑ᶠ (q' : F ⧸ U') (_ : Subgroup.quotientMapOfLE h q' = q), u g q'
end

def invariantFunctionalLemma : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
      [MulAction F X] [ContinuousSMul F X] (c : F) (X₀ : Set X),
      (∀ x, x ∉ X₀ → ∀ n : ℕ, 0 < n → c ^ n • x ≠ x) →
      ∀ μ : locallyConstantDual p X, isInvariantFunctional p c μ →
        ∀ f : LocallyConstant X (ZMod p), (∀ x ∈ X₀, f x = 0) → μ f = 0

def invariantFunctionalProcyclicLemma : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
      [MulAction F X] [ContinuousSMul F X] (c : F), (∀ n : ℕ, 0 < n → c ^ n ≠ 1) → ∀ (X₀ : Set X),
      (∀ x, x ∉ X₀ → ∀ h ∈ Cyc c, h • x = x → h = 1) →
      ∀ μ : locallyConstantDual p X, isInvariantFunctional p c μ →
        ∀ f : LocallyConstant X (ZMod p), (∀ x ∈ X₀, f x = 0) → μ f = 0

def shapiroLemmaModP : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (U : Subgroup F), IsOpen (U : Set F) →
    (∀ u, isCosetCrossedMap p U u → isLocallyConstantHomOn p U fun h => u h ((1 : F) : F ⧸ U)) ∧
    (∀ u, isCosetCrossedMap p U u → (isCosetCoboundary p U u ↔ ∀ h ∈ U, u h ((1 : F) : F ⧸ U) = 0)) ∧
    (∀ l, isLocallyConstantHomOn p U l → ∃ u, isCosetCrossedMap p U u ∧ ∀ h ∈ U, u h ((1 : F) : F ⧸ U) = l h)

def pushforwardEqTransfer : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (U' U : Subgroup F) (hle : U' ≤ U), IsOpen (U' : Set F) →
    ∀ u, isCosetCrossedMap p U' u → isCosetCrossedMap p U (cosetPushforward p hle u) ∧
      ∀ [(U'.subgroupOf U).FiniteIndex] (ϕ : U'.subgroupOf U →* Multiplicative (ZMod p)),
        (∀ x : U'.subgroupOf U, Multiplicative.toAdd (ϕ x) = u ((x : U) : F) ((1 : F) : F ⧸ U')) →
        ∀ h : U, cosetPushforward p hle u h ((1 : F) : F ⧸ U) = Multiplicative.toAdd (ϕ.transfer h)

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
