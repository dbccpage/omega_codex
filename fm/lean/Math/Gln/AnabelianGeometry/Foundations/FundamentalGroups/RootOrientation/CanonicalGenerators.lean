import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RootOrientation.Orientation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.ActionOnConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Automorphisms

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FamCut CompatibleAutomorphismTransport

def CanonicalGeneratorsAtLevel : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∀ s ∈ PL, ∀ (x : HPlace (kF (K := K) p) (C.L s)) (W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (FrattiniFrame.labelledPlaces (C.S s) ![x])),
      twOverSet _ (C.L s) {x} _ W.1 → ∀ z : ℕ → kF (K := K) p, twRoots (kF (K := K) p) l z → ∀ de, twCan z W de →
      ∀ b v, 1 ≤ b → ∀ sp, FrattiniFrame.IsCanonicalGeneratorAtLevel l b (z b ^ v) W sp ↔
        ∃ w ∈ (Subgroup.zpowers (de ^ (l ^ b))).topologicalClosure, sp = de ^ v * w

def TwoPointGroupComparison : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∀ s ∈ PL, ∀ (x x' : HPlace (kF (K := K) p) (C.L s)) (W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (FrattiniFrame.labelledPlaces (C.S s) ![x]))
      (W' : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (FrattiniFrame.labelledPlaces (C.S s) ![x'])),
      twOverSet _ (C.L s) {x} _ W.1 → twOverSet _ (C.L s) {x'} _ W'.1 →
      ∀ z : ℕ → kF (K := K) p, twRoots (kF (K := K) p) l z → ∀ de de', twCan z W de → twCan z W' de' → ∀ b, 1 ≤ b →
      ∀ (U' : Subgroup (puncturedTowerGaloisGroup C s ![x'])) (hU : U'.Normal), IsOpen (U' : Set (puncturedTowerGaloisGroup C s ![x'])) →
      pointCommutatorPowClosure C s x' b ≤ U' → (∀ u : ℤ, de' ^ u ∈ U' → ((l ^ b : ℕ) : ℤ) ∣ u) →
      letI := hU
      ∃ f : puncturedTowerGaloisGroup C s ![x] →* puncturedTowerGaloisGroup C s ![x'] ⧸ U', IsOpen (f.ker : Set (puncturedTowerGaloisGroup C s ![x])) ∧
        f de = QuotientGroup.mk de' ∧
        ∀ (g : puncturedTowerGaloisGroup C s ![x]) (g' : puncturedTowerGaloisGroup C s ![x']) (si : towerGaloisGroup₂ (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s))),
          FrattiniFrame.IsRes l g si → FrattiniFrame.IsRes l g' si →
          ∃ j, FrattiniFrame.IsRes l j (1 : towerGaloisGroup₂ (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s))) ∧
            f g = QuotientGroup.mk (g' * j)

def TransportCanonicalGenerators : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∀ [Fact p.Prime] [CharP (HE.Cl K) p] (gg : HE.GK K) s s' (h : HE.act gg s = s'), s ∈ PL → ∀ (x : HPlace (kF (K := K) p) (C.L s))
      (x' : HPlace (kF (K := K) p) (C.L s')), x'.1 = x.1.comap (C.tr gg s s' h).symm.toRingHom →
      ∃ tE : puncturedTowerField C s ![x] ≃+* puncturedTowerField C s' ![x'], Compat (C.tr gg s s' h) tE ∧
        (∀ y : puncturedTowerField C s ![x], (y : C.A s) ∈ twT (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)) ↔
          (tE y : C.A s') ∈ twT (kF (K := K) p) (C.L s') (C.A s') l (Set.range (C.S s'))) ∧
        ∀ b (ζ : kF (K := K) p) (W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (FrattiniFrame.labelledPlaces (C.S s) ![x])) sp,
          twOverSet _ (C.L s) {x} _ W.1 → FrattiniFrame.IsCanonicalGeneratorAtLevel l b ζ W sp →
          ∃ W' : towerPlace (kF (K := K) p) (C.L s') (C.A s') l (FrattiniFrame.labelledPlaces (C.S s') ![x']),
            twOverSet _ (C.L s') {x'} _ W'.1 ∧ (∀ y, y ∈ W.1 ↔ tE y ∈ W'.1) ∧
            ∀ sp' : puncturedTowerGaloisGroup C s' ![x'], (∀ y, sp' (tE y) = tE (sp y)) → FrattiniFrame.IsCanonicalGeneratorAtLevel l b (KummerActionOnConstants.constantsRingEquiv₃ p gg ζ) W' sp'

end HR
end G
end PadicSections
