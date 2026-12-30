import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.MarkedGroupStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements

namespace AbsoluteGrothendieck.UniformWeightSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.T0 Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def Hyp (ρ : H0 →* MulAut F) (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ) : Prop :=
  GalHypS p H0 F ρ ∧ SurfSys p ⊤ g a b ∧ InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b ∧ SenWeightsSurfaceGroups.Unif p ρ s
def ResTo (ρ : H0 →* MulAut F) (V : Subgroup F) {H1 : Subgroup (padicInertiaSubgroup p)} (ρ1 : H1 →* MulAut V) : Prop :=
  ∃ h : H1 ≤ H0, ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h σ.2⟩ v

structure SurfaceTowerFloor (ρ : H0 →* MulAut F) (W : Subgroup F) where
  g : ℕ
  s : ProPSurfaceGroupDuality.Gen g 0 → W
  sys : SurfSys p W g (fun i => s (ProPSurfaceGroupDuality.ga i)) (fun i => s (ProPSurfaceGroupDuality.gb i))
  h : ℕ
  ab : F → Fin h → ℤ_[p]
  hom : ∀ i, IsHom p W fun y => ab y i
  onto : ∀ a : Fin h → ℤ_[p], ∃ v ∈ W, ab v = a
  ker : ∀ v : W, ab v = 0 ↔ ∀ φ ∈ HomsOfWeight₂ p ρ W 1, φ v = 0
  ψ : W →* (padicIntMvPowerSeries p h)ˣ
  ψ_eq : ∀ v : W, (ψ v : padicIntMvPowerSeries p h) = th p (ab v)
end

def neg (s : ℤ → ℕ) : ℕ := ∑ᶠ k : ℤ, if k < 0 then s k else 0
def inv (h : ℕ) (f : padicIntMvPowerSeries p h) : padicIntMvPowerSeries p h := DeterminantFactorization.push p (fun i : Fin h => -(Pi.single i 1 : Fin h → ℤ_[p])) f

variable {p}
namespace SurfaceTowerFloor
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W : Subgroup F} (L : SurfaceTowerFloor p ρ W)
abbrev P : Type := ProPSurfaceGroupDuality.Gen L.g 0 → padicIntMvPowerSeries p L.h
def u : ProPSurfaceGroupDuality.Gen L.g 0 → (padicIntMvPowerSeries p L.h)ˣ := L.ψ ∘ L.s
def rel : L.P := ProPSurfaceGroupDuality.rho L.u
def d (z : L.P) : padicIntMvPowerSeries p L.h := ProPSurfaceGroupDuality.bd L.u ⬝ᵥ z
def b (z w : L.P) : padicIntMvPowerSeries p L.h := ProPSurfaceGroupDuality.bf L.u z fun j => inv p L.h (w j)
def IsCrossedHomChain (y : W) (k : L.P) : Prop := ∀ φ : W → padicIntMvPowerSeries p L.h, ProPSurfaceGroupDuality.IsCoc L.ψ φ → φ y = (φ ∘ L.s) ⬝ᵥ k
def ChainSpan (N : Subgroup F) : Submodule (padicIntMvPowerSeries p L.h) L.P :=
  Submodule.span (padicIntMvPowerSeries p L.h) {k | ∃ y : W, (y : F) ∈ N ∧ L.IsCrossedHomChain y k}
def Nil (z : L.P) : Prop := ∃ c : padicIntMvPowerSeries p L.h, z = c • L.rel
def Spl (N : Subgroup F) (r : ℕ) : Prop :=
  4 ≤ L.h ∧ Module.finrank (padicIntMvPowerSeries p L.h) (L.ChainSpan N) = r + 1 ∧
  (∀ z ∈ L.ChainSpan N, (∀ w ∈ L.ChainSpan N, L.b z w = 0) → L.Nil z) ∧
  ∃ (c : ℕ) (E : L.P →ₗ[padicIntMvPowerSeries p L.h] L.P), (∀ y, L.d (E y) = 0) ∧ E L.rel = 0 ∧
    (∀ y, E (E y) = (p : padicIntMvPowerSeries p L.h) ^ c • E y) ∧ (∀ y z, L.b (E y) z = L.b y (E z)) ∧
    (∀ y, ∃ a : padicIntMvPowerSeries p L.h, a ≠ 0 ∧ a • E y ∈ L.ChainSpan N) ∧
    (∀ z ∈ L.ChainSpan N, L.Nil (E z - (p : padicIntMvPowerSeries p L.h) ^ c • z)) ∧
    ∀ z, L.d z = 0 → (∀ w ∈ L.ChainSpan N, L.b z w = 0) → E z = 0
def Kept (V : Subgroup F) (M : Submodule (padicIntMvPowerSeries p L.h) L.P) : Prop :=
  ∀ v ∈ V, ∀ (y y' : W) (k k' : L.P), (y' : F) = v * y * v⁻¹ → L.ab y = 0 → L.IsCrossedHomChain y k → L.IsCrossedHomChain y' k' → k ∈ M → k' ∈ M
end SurfaceTowerFloor
variable (p)

def SubAuxiliaryStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ g a b s → ∀ V : Subgroup F, IsOpen (V : Set F) →
    (∃ (g' : ℕ) (a' b' : Fin g' → V), SurfSys p V g' a' b') ∧
    (∃ (H1 : Subgroup (padicInertiaSubgroup p)) (ρ1 : H1 →* MulAut V), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ ResTo p ρ V ρ1) ∧
    ∀ (H1 : Subgroup (padicInertiaSubgroup p)) (ρ1 : H1 →* MulAut V), IsOpen (H1 : Set (padicInertiaSubgroup p)) → ResTo p ρ V ρ1 →
      (∀ (g' : ℕ) (a' b' : Fin g' → V), SurfSys p V g' a' b' → g' - 1 = V.index * (g - 1) ∧
        Hyp p ρ1 g' (fun i => ⟨a' i, Subgroup.mem_top _⟩) (fun i => ⟨b' i, Subgroup.mem_top _⟩)
          fun k => V.index * s k) ∧
      (NoNeg p ρ → NoNeg p ρ1) ∧
      (∀ (U : Subgroup V) (k : ℤ) (φ : F → ℂ_[p]), IsOpen (U : Set V) →
        ((fun u : U => φ ((u : V) : F)) ∈ HomsOfWeight₂ p ρ1 U k ↔
          (fun u : U.map V.subtype => φ (u : F)) ∈ HomsOfWeight₂ p ρ (U.map V.subtype) k)) ∧
      ∀ U : Subgroup V, IsOpen (U : Set V) → (∀ i, (tow p ρ1 U i).map V.subtype = tow p ρ (U.map V.subtype) i) ∧
        (TowerIntersection p ρ1 U).map V.subtype = TowerIntersection p ρ (U.map V.subtype)

def SymAuxiliaryStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ g a b s →
    {k | s k ≠ 0}.Finite ∧ (∀ k, s k = s (1 - k)) ∧ (∑ᶠ k, s k) + 2 = 2 * g ∧ 1 ≤ s 0 ∧ s 0 + neg s + 1 = g

def TowerProperty : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ g a b s → ∀ V : Subgroup F, IsOpen (V : Set F) →
    (∀ i, IsOpen (tow p ρ V i : Set F) ∧ tow p ρ V (i + 1) < tow p ρ V i ∧
      (∀ v : F, (∀ y, v * y * v⁻¹ ∈ V ↔ y ∈ V) → ∀ y ∈ tow p ρ V i, v * y * v⁻¹ ∈ tow p ρ V i) ∧
      Nonempty (SurfaceTowerFloor p ρ (tow p ρ V i)) ∧
      ∀ L : SurfaceTowerFloor p ρ (tow p ρ V i), 1 + (tow p ρ V i).index * s 1 ≤ L.h ∧
        (∀ y, y ∈ tow p ρ V (i + 1) ↔ y ∈ tow p ρ V i ∧ ∀ j, (p : ℤ_[p]) ∣ L.ab y j) ∧
        (∀ y ∈ TowerIntersection p ρ V, L.ab y = 0) ∧
        (∀ v ∈ V, ∀ y ∈ tow p ρ V i, L.ab y = 0 → L.ab (v * y * v⁻¹) = 0) ∧
        ∀ L' : SurfaceTowerFloor p ρ (tow p ρ V (i + 1)), ∀ y ∈ tow p ρ V (i + 1), L'.ab y = 0 → L.ab y = 0) ∧
    IsClosed (TowerIntersection p ρ V : Set F) ∧
    (∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H (TowerIntersection p ρ V)) ∧
    ∀ U : Subgroup F, IsOpen (U : Set F) → TowerIntersection p ρ V ≤ U →
      (∃ i, tow p ρ V i ≤ U) ∧ TowerIntersection p ρ V ≤ TowerIntersection p ρ U ∧ (U ≤ V → TowerIntersection p ρ U = TowerIntersection p ρ V) ∧
      ∀ φ ∈ HomsOfWeight₂ p ρ U 1, ∀ y : U, (y : F) ∈ TowerIntersection p ρ V → φ y = 0

def InvariantRankDivisibleByIndex : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ g a b s → ∀ V : Subgroup F, IsOpen (V : Set F) →
    ∀ (i : ℕ) (L : SurfaceTowerFloor p ρ (tow p ρ V i)) (M : Submodule (padicIntMvPowerSeries p L.h) L.P), 4 ≤ L.h → L.rel ∈ M →
      (∀ z ∈ M, L.d z = 0) → L.Kept V M →
      ∃ t : ℕ, Module.finrank (padicIntMvPowerSeries p L.h) M = t * (tow p ρ V i).relIndex V + 1

def SplAt {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) (s : ℤ → ℕ) (V : Subgroup F) : Prop :=
  ∃ i0 : ℕ, ∀ i, i0 ≤ i → ∃ L : SurfaceTowerFloor p ρ (tow p ρ V i), L.Spl (TowerIntersection p ρ V) (2 * neg s * (tow p ρ V i).index)
def SplittingProperty : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ g a b s → NoNeg p ρ → 1 ≤ neg s →
    ∀ V : Subgroup F, IsOpen (V : Set F) → SplAt p ρ s V

end
end AbsoluteGrothendieck.UniformWeightSurfaceGroups
