import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.FourPuncturedLineExample
import Gln.AnabelianGeometry.Foundations.Statements.Sections.BirationalForm
import Gln.AnabelianGeometry.Foundations.Statements.Sections.AllHyperbolicCurves

noncomputable section

namespace PadicSections
namespace G
namespace InstM4

open B HR SecGH RationalSubfieldSection HR.RatFuncPlaceTransport

def FourCuspLineMovingCusp : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  (∃ x : K, algebraMap K (HE.Cl K) x ∉ kF (K := K) p) ∧
  ∀ x : K, algebraMap K (HE.Cl K) x ∉ kF (K := K) p →
  ∃ (S : Fin 4 → HPlace (HE.Cl K) (Lr K))
    (s : HE.GK K → (twT (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range S) ≃+*
      twT (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range S)))
    (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))),
    (∀ i, OverPt (a4 (algebraMap K (HE.Cl K) x) i) (S i)) ∧
    SecGHyps l S p 0 ka SecGcInstI0.P.coefficientGaloisAction s S₀ PL ∧
    (∃ W : towerPlace (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range S), IsNoncuspidalTowerPlace l S W ∧ ∀ g₁, FixesTowerPlace (s g₁) W) ∧
    (∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K) (c : Fin 4 → π.ker)
      (sec : HE.GK K →* E) (al : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range S) ≃ₜ* π.ker),
      SecAHyps p l 4 0 ka π c sec S₀ PL S al SecGcInstI0.P.coefficientGaloisAction s) ∧
    SecGc.SecTHyps p l 0 ka S (twT (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range S)) s
      {u : ValuationSubring (HE.Cl K) | u ≠ ⊤} ∧
    SecAll.AllHyps p l 0 ka S SecGcInstI0.P.coefficientGaloisAction s {u : ValuationSubring (HE.Cl K) | u ≠ ⊤}

end InstM4
end G
end PadicSections
