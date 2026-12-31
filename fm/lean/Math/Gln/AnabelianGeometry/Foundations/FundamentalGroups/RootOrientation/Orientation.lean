import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RootOrientation.Main

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FamCut

variable {p l : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* HE.GK K}

def LiesOverMarkingsUpToConj (C : CurveFamilyAnyGenus p l 0 K π) {s s' : ValuationSubring (HE.Cl K)} {x : HPlace (kF (K := K) p) (C.L s)}
    {x' : HPlace (kF (K := K) p) (C.L s')} (alp : puncturedTowerGaloisGroup C s ![x] ≃ₜ* puncturedTowerGaloisGroup C s' ![x']) (f : π.ker) : Prop :=
  ∀ (sp : puncturedTowerGaloisGroup C s ![x]) (si : towerGaloisGroup₂ (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)))
    (si' : towerGaloisGroup₂ (kF (K := K) p) (C.L s') (C.A s') l (Set.range (C.S s'))),
    FrattiniFrame.IsRes l sp si → FrattiniFrame.IsRes l (alp sp) si' → C.al s' si' = f * C.al s si * f⁻¹

def pointCommutatorPowClosure (C : CurveFamilyAnyGenus p l 0 K π) (s : ValuationSubring (HE.Cl K)) (x : HPlace (kF (K := K) p) (C.L s)) (b : ℕ) :
    Subgroup (puncturedTowerGaloisGroup C s ![x]) :=
  (Subgroup.closure ({y | ∃ a h, FrattiniFrame.IsRes l a (1 : towerGaloisGroup₂ (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s))) ∧
      y = h * a * h⁻¹ * a⁻¹} ∪
    {y | ∃ a, FrattiniFrame.IsRes l a (1 : towerGaloisGroup₂ (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s))) ∧ y = a ^ (l ^ b)})).topologicalClosure

def IsOrientationBaseData (C : CurveFamilyAnyGenus p l 0 K π) (PL : Set (ValuationSubring (HE.Cl K))) (s₀ : ValuationSubring (HE.Cl K))
    (x₀ : HPlace (kF (K := K) p) (C.L s₀)) (W₀ : towerPlace (kF (K := K) p) (C.L s₀) (C.A s₀) l (FrattiniFrame.labelledPlaces (C.S s₀) ![x₀]))
    (z : ℕ → kF (K := K) p) (de₀ : puncturedTowerGaloisGroup C s₀ ![x₀]) : Prop :=
  s₀ ∈ PL ∧ twOverSet _ (C.L s₀) {x₀} _ W₀.1 ∧ twRoots (kF (K := K) p) l z ∧ twCan z W₀ de₀

def isOrientedRoot (C : CurveFamilyAnyGenus p l 0 K π) (s₀ : ValuationSubring (HE.Cl K)) (x₀ : HPlace (kF (K := K) p) (C.L s₀))
    (de₀ : puncturedTowerGaloisGroup C s₀ ![x₀]) (b : ℕ) (s : ValuationSubring (HE.Cl K)) (ζ : kF (K := K) p) : Prop :=
  IsPrimitiveRoot ζ (l ^ b) ∧ ∀ (x : HPlace (kF (K := K) p) (C.L s))
    (W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (FrattiniFrame.labelledPlaces (C.S s) ![x])), twOverSet _ (C.L s) {x} _ W.1 →
    ∀ sp, FrattiniFrame.IsCanonicalGeneratorAtLevel l b ζ W sp → ∀ (alp : puncturedTowerGaloisGroup C s ![x] ≃ₜ* puncturedTowerGaloisGroup C s₀ ![x₀]) (f : π.ker), LiesOverMarkingsUpToConj C alp f →
      alp sp * de₀⁻¹ ∈ pointCommutatorPowClosure C s₀ x₀ b

def OrientationBaseDataExists : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∃ (s₀ : ValuationSubring (HE.Cl K)) (x₀ : HPlace (kF (K := K) p) (C.L s₀))
      (W₀ : towerPlace (kF (K := K) p) (C.L s₀) (C.A s₀) l (FrattiniFrame.labelledPlaces (C.S s₀) ![x₀])) (z : ℕ → kF (K := K) p)
      (de₀ : puncturedTowerGaloisGroup C s₀ ![x₀]), IsOrientationBaseData C PL s₀ x₀ W₀ z de₀

def OrientedRootExistsAtEachLevel : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∀ (s₀ : ValuationSubring (HE.Cl K)) (x₀ : HPlace (kF (K := K) p) (C.L s₀))
      (W₀ : towerPlace (kF (K := K) p) (C.L s₀) (C.A s₀) l (FrattiniFrame.labelledPlaces (C.S s₀) ![x₀])) (z : ℕ → kF (K := K) p)
      (de₀ : puncturedTowerGaloisGroup C s₀ ![x₀]), IsOrientationBaseData C PL s₀ x₀ W₀ z de₀ →
    ∀ b s, 1 ≤ b → s ∈ PL → ∃! ζ, isOrientedRoot C s₀ x₀ de₀ b s ζ

def OrientedRootPowCompatible : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∀ (s₀ : ValuationSubring (HE.Cl K)) (x₀ : HPlace (kF (K := K) p) (C.L s₀))
      (W₀ : towerPlace (kF (K := K) p) (C.L s₀) (C.A s₀) l (FrattiniFrame.labelledPlaces (C.S s₀) ![x₀])) (z : ℕ → kF (K := K) p)
      (de₀ : puncturedTowerGaloisGroup C s₀ ![x₀]), IsOrientationBaseData C PL s₀ x₀ W₀ z de₀ →
    ∀ b s ζ, 1 ≤ b → s ∈ PL → isOrientedRoot C s₀ x₀ de₀ (b + 1) s ζ → isOrientedRoot C s₀ x₀ de₀ b s (ζ ^ l)

def OrientedRootsCompatiblePair : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∀ (s₀ : ValuationSubring (HE.Cl K)) (x₀ : HPlace (kF (K := K) p) (C.L s₀))
      (W₀ : towerPlace (kF (K := K) p) (C.L s₀) (C.A s₀) l (FrattiniFrame.labelledPlaces (C.S s₀) ![x₀])) (z : ℕ → kF (K := K) p)
      (de₀ : puncturedTowerGaloisGroup C s₀ ![x₀]), IsOrientationBaseData C PL s₀ x₀ W₀ z de₀ →
    ∀ b s s' ζ ζ', 1 ≤ b → s ∈ PL → s' ∈ PL → isOrientedRoot C s₀ x₀ de₀ b s ζ → isOrientedRoot C s₀ x₀ de₀ b s' ζ' →
      CompatibleRootPair C b s s' ζ ζ'

def OrientationGaloisInvariant : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∀ (s₀ : ValuationSubring (HE.Cl K)) (x₀ : HPlace (kF (K := K) p) (C.L s₀))
      (W₀ : towerPlace (kF (K := K) p) (C.L s₀) (C.A s₀) l (FrattiniFrame.labelledPlaces (C.S s₀) ![x₀])) (z : ℕ → kF (K := K) p)
      (de₀ : puncturedTowerGaloisGroup C s₀ ![x₀]), IsOrientationBaseData C PL s₀ x₀ W₀ z de₀ →
    ∀ b s ζ, 1 ≤ b → s ∈ PL → isOrientedRoot C s₀ x₀ de₀ b s ζ → ∀ g : HE.GK K, isOrientedRoot C s₀ x₀ de₀ b (HE.act g s) ζ

theorem rootOrientationExists_of_compatible (hB : OrientationBaseDataExists) (h1 : OrientedRootExistsAtEachLevel) (h2 : OrientedRootPowCompatible) (h3 : OrientedRootsCompatiblePair) (h4 : OrientationGaloisInvariant) :
    RootOrientationExists := by
  intro p l g ka K _ _ _ _ _ E _ _ _ _ _ _ π c S₀ PL hy C hg hOK
  obtain ⟨s₀, x₀, W₀, z, de₀, hb⟩ := hB p l g ka K E π c S₀ PL hy C hg hOK
  refine ⟨isOrientedRoot C s₀ x₀ de₀, fun b s hb1 hs => ?_, fun b s ζ ζ' hb1 hs h h' => ?_,
    fun b s ζ _ _ h => h.1, fun b s ζ hb1 hs h => h2 p l g ka K E π c S₀ PL hy C hg hOK s₀ x₀ W₀ z de₀ hb b s ζ hb1 hs h,
    fun b s ζ hb1 hs h gg => h4 p l g ka K E π c S₀ PL hy C hg hOK s₀ x₀ W₀ z de₀ hb b s ζ hb1 hs h gg,
    fun b s s' ζ ζ' hb1 hs hs' h h' => h3 p l g ka K E π c S₀ PL hy C hg hOK s₀ x₀ W₀ z de₀ hb b s s' ζ ζ' hb1 hs hs' h h'⟩
  · exact (h1 p l g ka K E π c S₀ PL hy C hg hOK s₀ x₀ W₀ z de₀ hb b s hb1 hs).exists
  · exact (h1 p l g ka K E π c S₀ PL hy C hg hOK s₀ x₀ W₀ z de₀ hb b s hb1 hs).unique h h'

theorem leaf_of_or (hB : OrientationBaseDataExists) (h1 : OrientedRootExistsAtEachLevel) (h2 : OrientedRootPowCompatible) (h3 : OrientedRootsCompatiblePair) (h4 : OrientationGaloisInvariant) :
    UnpuncturedFamilyRoots :=
  unpuncturedFamilyRoots_of_orientation (rootOrientationExists_of_compatible hB h1 h2 h3 h4)

end HR
end G
end PadicSections
