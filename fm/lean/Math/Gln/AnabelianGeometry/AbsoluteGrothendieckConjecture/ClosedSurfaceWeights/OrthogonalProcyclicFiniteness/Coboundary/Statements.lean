import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.PairwiseCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def surfaceSystemFormModP {F : Type} [Group F] {V : Subgroup F} {g : ℕ} (a b : Fin g → V) (l l' : F → ZMod p) :
    ZMod p :=
  ∑ i, (l (a i) * l' (b i) - l (b i) * l' (a i))

def crossedMapKillingInvariantsLemma : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (C : Subgroup F) (u : F → measureModP p (F ⧸ C)), isCrossedMeasureMap p u → ∀ c : F,
    (∀ f : locallyConstantModP p (F ⧸ C), (∀ q : F ⧸ C, f (c • q) = f q) → u c f = 0) →
    ∃ m : measureModP p (F ⧸ C), ∀ x ∈ Cyc c, u x = measureCoboundary p m x

open scoped Classical in
def coboundaryOrbitLemma : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (C : Subgroup F) (u : F → measureModP p (F ⧸ C)), isCrossedMeasureMap p u → ∀ c : F,
    (∀ V : Subgroup F, IsOpen (V : Set F) → C ≤ V → ∀ f : locallyConstantModP p (F ⧸ C),
      (∀ x : F, f (x : F ⧸ C) = if x ∈ V then 1 else 0) →
      ∀ (t : F) (N : ℕ), t⁻¹ * c ^ N * t ∈ V → u (t⁻¹ * c ^ N * t) f = 0) →
    ∀ f : locallyConstantModP p (F ⧸ C), (∀ q : F ⧸ C, f (c • q) = f q) → u c f = 0

open scoped Classical in
def existsCosetSpaceIndicator : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (C V : Subgroup F),
    IsOpen (V : Set F) → C ≤ V → ∃ f : locallyConstantModP p (F ⧸ C), ∀ x : F, f (x : F ⧸ C) = if x ∈ V then 1 else 0

open scoped Classical in
def coboundaryShapiroLemma : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (C : Subgroup F) (u : F → measureModP p (F ⧸ C)), isCrossedMeasureMap p u →
    ∀ (V V' : Subgroup F), V' ≤ V → IsOpen (V' : Set F) → C ≤ V' → ∀ f f' : locallyConstantModP p (F ⧸ C),
      (∀ x : F, f (x : F ⧸ C) = if x ∈ V then 1 else 0) →
      (∀ x : F, f' (x : F ⧸ C) = if x ∈ V' then 1 else 0) →
      isLocallyConstantHomOn p V (fun h => u h f) ∧
      ∀ [(V'.subgroupOf V).FiniteIndex] (ϕ : V'.subgroupOf V →* Multiplicative (ZMod p)),
        (∀ x : V'.subgroupOf V, Multiplicative.toAdd (ϕ x) = u ((x : V) : F) f') →
        ∀ h : V, u h f = Multiplicative.toAdd (ϕ.transfer h)

def coboundaryModPLemma : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → ∀ (U U' : Subgroup F), U' ≤ U → IsOpen (U' : Set F) →
    ∀ (g g' : ℕ) (a b : Fin g → U) (a' b' : Fin g' → U'), SurfSys p U g a b → SurfSys p U' g' a' b' →
    ∀ (ℓ : F → ℤ_[p]) (z : U), IsHom p U ℓ → (∀ L, IsHom p U L → om p a b ℓ L = L z) →
    (∀ x ∈ U', PadicInt.toZMod (ℓ x) = 0) → ∀ l' : F → ZMod p, isLocallyConstantHomOn p U' l' →
    ∀ [(U'.subgroupOf U).FiniteIndex] (ϕ : U'.subgroupOf U →* Multiplicative (ZMod p)),
      (∀ x : U'.subgroupOf U, Multiplicative.toAdd (ϕ x) = l' ((x : U) : F)) →
      Multiplicative.toAdd (ϕ.transfer z) = 0

def coboundaryPadicIntLemma : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ (i j : Fin k) (V : Subgroup F), IsOpen (V : Set F) → Cyc (c i) ≤ V →
    ∀ (g' : ℕ) (a' b' : Fin g' → V), SurfSys p V g' a' b' → ∀ (t : F) (N : ℕ),
      t⁻¹ * c j ^ N * t ∈ V → ∀ ℓ, IsHom p V ℓ →
      (∀ L, IsHom p V L → om p a' b' ℓ L = L (t⁻¹ * c j ^ N * t)) → ∀ x ∈ Cyc (c i), ℓ x = 0

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
