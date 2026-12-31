import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.AllPlaces

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def Con (p l : ℕ) (ka : Type) [Field ka] [Finite ka] : Prop :=
  (∃ b f : ℕ, Nat.card ka = p ^ f ∧ f ∣ orderOf (p : ZMod (l ^ b))) ∧
    ∃ b : ℕ, ∀ i : ℕ, (p : ZMod (l ^ b)) ^ i ≠ -1

def PuncturedLineAllPlacesRestricted : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  Con p l ka →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S : Set (ValuationSubring K)), S.Finite → HR.InertiaInnerOutside π S →
  (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ a : Fin n → Option (HR.kF (K := K) p), HR.PtNorm a ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (a i) = a i) ∧
    ∃ al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker, HR.Mark π.ker c l a al ∧
    ∃ ph : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a ph ∧ HR.ActsAsPowOnConstants l a (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ HR.Rel π.ker l a ph al e) →
  ∃ a : Fin n → Option (HE.Cl K), HR.PtNorm a ∧ (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) ∧
    ∃ al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker, HR.Mark π.ker c l a al ∧
      ∀ (g : HE.GK K) (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a), HR.FixesLineCoordinate l a gh →
        (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) →
        ∃ e : E, π e = g ∧ HR.Rel π.ker l a gh al e

theorem puncturedLineAllPlacesRestricted_of_allPlaces (h : PuncturedLineAllPlaces) : PuncturedLineAllPlacesRestricted := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK _ E _ _ _ _ _ _ π hπ hπs c S hS hInn hu
  exact h p l n hp hl hpl hn ka K hK E π hπ hπs c S hS hInn hu

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
