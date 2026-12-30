import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RootOrientation.CanonicalGenerators
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RootOrientation.GroupLemmas

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FamCut

def OnePointDatumExists : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∀ s ∈ PL, ∀ (x : HPlace (kF (K := K) p) (C.L s)) (W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (FrattiniFrame.labelledPlaces (C.S s) ![x])),
      twOverSet _ (C.L s) {x} _ W.1 → ∀ z : ℕ → kF (K := K) p, twRoots (kF (K := K) p) l z →
      ∃ (D : SdDatum l) (e : D.E ≃ₜ* puncturedTowerGaloisGroup C s ![x])
        (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s))),
        IsPrimeDatumWithZeroParameter D ∧ Infinite (DatumQuotientGroup D) ∧ twCan z W (e D.de) ∧
        twStab W = (Subgroup.zpowers (e D.de)).topologicalClosure ∧
        (∀ g : D.E, FrattiniFrame.IsRes l (e g) (eb (QuotientGroup.mk g))) ∧
        (∀ a : D.E, FrattiniFrame.IsRes l (e a) (1 : towerGaloisGroup₂ (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s))) ↔ a ∈ sdJ D) ∧
        ∀ b, (commutatorPowClosure D b).map e.toMulEquiv.toMonoidHom = pointCommutatorPowClosure C s x b

def PointGroupIsoOverKernelAut : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∀ s s', s ∈ PL → s' ∈ PL → ∀ (x : HPlace (kF (K := K) p) (C.L s)) (x' : HPlace (kF (K := K) p) (C.L s'))
      (be : π.ker ≃ₜ* π.ker), ∃ alp : puncturedTowerGaloisGroup C s ![x] ≃ₜ* puncturedTowerGaloisGroup C s' ![x'],
      ∀ (sp : puncturedTowerGaloisGroup C s ![x]) (si : towerGaloisGroup₂ (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)))
        (si' : towerGaloisGroup₂ (kF (K := K) p) (C.L s') (C.A s') l (Set.range (C.S s'))),
        FrattiniFrame.IsRes l sp si → FrattiniFrame.IsRes l (alp sp) si' → C.al s' si' = be (C.al s si)

end HR
end G
end PadicSections
