import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.DensityOffFiniteSet

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneLevelSubgroup

open HR B

def Law1Cof : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → InertiaInnerOutside π S₀ →
  (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀, ∃ d : ℕ, HE.DegIs p u d ∧
    ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L A)
      (S : Fin n → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A 1 S ∧
    ∃ al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker, IsInertiaMarking π.ker c l S al ∧
    ∃ ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S),
      twFrob (p ^ d) ph ∧ KeepsS l S ph ∧ ∃ e : E, HE.Fr p (π e) u d ∧ MarkingIntertwinesConj π.ker l S ph al e) →
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin n → HPlace (HE.Cl K) L), IsHyperbolicCurveData (HE.Cl K) L A 1 S ∧
  ∃ al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker, IsInertiaMarking π.ker c l S al ∧
  ∃ mA : HE.GK K → L ≃+* L,
    (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
    (∀ g₁ (x : HE.Cl K), mA g₁ (algebraMap _ L x) = algebraMap _ L (g₁ x)) ∧
    (∀ x : L, IsOpen {g₁ : HE.GK K | mA g₁ x = x}) ∧
    (∀ g₁ i, (S i).1.comap (mA g₁).symm.toRingHom = (S i).1) ∧
    ∀ (g₁ : HE.GK K) (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ e : E, π e = g₁ ∧ MarkingIntertwinesConj π.ker l S gh al e

theorem law1Cof_of_core (h : LawGCore) : Law1Cof := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S₀ hS hInn hu
  exact h p l n 1 hp hl hpl hn ka K hK E π hπ hπs c S₀ hS hInn (GenusZeroPrimeToP.closurePlacesOffSet S₀) (fun u hu => hu.2)
    (GenusZeroPrimeToP.nrDenOff p hp ka K hK S₀ hS) hu

end GenusOneLevelSubgroup
end G
end PadicSections
