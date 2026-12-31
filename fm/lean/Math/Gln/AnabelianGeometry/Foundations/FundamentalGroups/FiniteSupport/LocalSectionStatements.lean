import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.SheafStatement

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots HR

def FsPs {K : Type} [Field K] (p l : ℕ)
    (ps : HE.GK K → (MarkedLineTower l (a0 (kF (K := K) p)) ≃+* MarkedLineTower l (a0 (kF (K := K) p)))) : Prop :=
  (∀ g₁ g₂ x, ps (g₁ * g₂) x = ps g₁ (ps g₂ x)) ∧
  (∀ g, FixesLineCoordinate l (a0 (kF (K := K) p)) (ps g)) ∧
  (∀ g (c c' : kF (K := K) p), (c' : HE.Cl K) = g c →
    ps g (cM l (a0 (kF (K := K) p)) c) = cM l (a0 (kF (K := K) p)) c') ∧
  (∀ x, IsOpen {g : HE.GK K | ps g x = x})

def FsLoc {K : Type} [Field K] (p l : ℕ)
    (ps : HE.GK K → (MarkedLineTower l (a0 (kF (K := K) p)) ≃+* MarkedLineTower l (a0 (kF (K := K) p))))
    (S : Set (ValuationSubring K)) (x : ValuationSubring (HE.Cl K) → Option (kF (K := K) p))
    (V : ValuationSubring (HE.Cl K) → towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p))
      (AlgebraicClosure (RatFunc (kF (K := K) p))) l (ptS (a0 (kF (K := K) p)))) : Prop :=
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
    twOverSet (kF (K := K) p) (RatFunc (kF (K := K) p)) {W | OverPt (x u) W} _ (V u).1 ∧
    ∀ g, (HE.InertAt g u ∨ ∃ d, HE.Fr p g u d) → ∀ y, ps g y ∈ (V u).1 ↔ y ∈ (V u).1

def IsCuspPt {k' : Type} [Field k'] (x : Option k') : Prop :=
  x = some 0 ∨ x = some 1 ∨ x = none

def FiniteCuspPlacesOrAllExceptional : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ v : Valuation (EllAdicAlgClosure l) NNReal, v (p : EllAdicAlgClosure l) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (D : ℕ) (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (rh : (MarkedLineTower l (a0 (kF (K := K) p)) ≃+* MarkedLineTower l (a0 (kF (K := K) p))) →
      Matrix.GeneralLinearGroup (Fin 2) E),
    1 ≤ D → IsIntegralTowerRepresentation l p (p ^ D) v j rh →
  ∀ ps, FsPs p l ps → ∀ S : Set (ValuationSubring K), S.Finite → ∀ x V, FsLoc p l ps S x V →
  ∃ Z : Set (kF (K := K) p), Z.Finite ∧
    ({w : ValuationSubring K | ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u = w ∧
        HE.below u ∉ S ∧ IsCuspPt (x u)}.Finite ∨
     ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
       IsCuspPt (x u) ∨ ∃ z ∈ Z, x u = some z)

def CuspFixedOrSectionGeometricallyTrivial : Prop :=
  ∀ (l p : ℕ), p.Prime → l.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ ps, FsPs (K := K) p l ps → ∀ S : Set (ValuationSubring K), S.Finite → ∀ x V, FsLoc p l ps S x V →
  ∀ Z : Set (kF (K := K) p), Z.Finite →
  (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
       IsCuspPt (x u) ∨ ∃ z ∈ Z, x u = some z) →
  (∃ W : towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p))
      (AlgebraicClosure (RatFunc (kF (K := K) p))) l (ptS (a0 (kF (K := K) p))),
    twOverSet (kF (K := K) p) (RatFunc (kF (K := K) p)) (ptS (a0 (kF (K := K) p))) _ W.1 ∧
    ∀ g y, ps g y ∈ W.1 ↔ y ∈ W.1) ∨
  ∀ g ∈ HE.barPart (K := K) p ⊤, ps g = 1

end FiniteSupportSections
end G
end PadicSections
