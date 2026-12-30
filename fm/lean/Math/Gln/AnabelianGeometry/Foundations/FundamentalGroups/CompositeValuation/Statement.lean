import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Polynomial

def gaussPolyReduction {k : Type} [Field k] (O : ValuationSubring k) (f : Polynomial O) :
    Polynomial (IsLocalRing.ResidueField O) := f.map (IsLocalRing.residue O)

def gaussPolyEmbedding {k : Type} [Field k] (O : ValuationSubring k) (f : Polynomial O) : RatFunc k :=
  algebraMap (Polynomial k) (RatFunc k) (f.map (algebraMap O k))

def projLinePointRing {F : Type} [Field F] : Option F → Set (RatFunc F)
  | some a => {r | ∃ p q : Polynomial F, q.eval a ≠ 0 ∧
      r = algebraMap (Polynomial F) (RatFunc F) p / algebraMap (Polynomial F) (RatFunc F) q}
  | none => {r | r = 0 ∨ r.intDegree ≤ 0}

def gaussCompositeValuationSet {k : Type} [Field k] (O : ValuationSubring k) (x : Option (IsLocalRing.ResidueField O)) :
    Set (RatFunc k) :=
  {h | ∃ f g : Polynomial O, gaussPolyReduction O g ≠ 0 ∧ h = gaussPolyEmbedding O f / gaussPolyEmbedding O g ∧
    algebraMap (Polynomial _) (RatFunc _) (gaussPolyReduction O f) / algebraMap (Polynomial _) (RatFunc _) (gaussPolyReduction O g) ∈
      projLinePointRing x}

def CompositeValuationInertia : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (D : HE.Datum K) (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
      (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
      (pi : RR →+* HE.Cl K), D.PL = PL → HE.DensityEvaluationRootConditions p l D → LinkB p l n π c PL D aU t i0 al → IsEquivariantLocalSpecialization D RR pi →
    ∀ O pt, IsSpecializationPlace D RR pi O pt → ∀ (x : Option (IsLocalRing.ResidueField O))
      (w : ValuationSubring (MarkedLineTower l (aStar n t))),
      (∀ h : RatFunc (AlgebraicClosure D.Om), algebraMap _ (MarkedLineTower l (aStar n t)) h ∈ w ↔ h ∈ gaussCompositeValuationSet O x) →
      ∀ ga : MarkedLineGaloisGroup l (aStar n t), (∀ y, ga y ∈ w ↔ y ∈ w) →
        ∃ W : towerPlace (AlgebraicClosure D.Om) (RatFunc (AlgebraicClosure D.Om))
            (AlgebraicClosure (RatFunc (AlgebraicClosure D.Om))) l (ptS (aStar n t)),
          twOverSet _ _ (ptS (aStar n t)) _ W.1 ∧ ga ∈ twStab W

end HR
end G
end PadicSections
