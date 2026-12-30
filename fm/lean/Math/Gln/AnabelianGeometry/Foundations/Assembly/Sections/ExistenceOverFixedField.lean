import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Sections.Gluing
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.AllPlaces

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def SecLawFr (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K))) :
    Prop :=
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ a : Fin n → Option (kF (K := K) p), PtNorm a ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (a i) = a i) ∧
    ∃ al : MarkedLineGaloisGroup l a ≃ₜ* π.ker, Mark π.ker c l a al ∧
    ∃ ph : MarkedLineTower l a ≃+* MarkedLineTower l a, FixesLineCoordinate l a ph ∧ ActsAsPowOnConstants l a (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ Rel π.ker l a ph al e)

def SecLawOut (l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) : Prop :=
  (∃ a : Fin n → Option (HE.Cl K), PtNorm a ∧ (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) ∧
    ∃ al : MarkedLineGaloisGroup l a ≃ₜ* π.ker, Mark π.ker c l a al ∧
      ∀ (g : HE.GK K) (gh : MarkedLineTower l a ≃+* MarkedLineTower l a), FixesLineCoordinate l a gh →
        (∀ x : HE.Cl K, gh (cM l a x) = cM l a (g x)) →
        ∃ e : E, π e = g ∧ Rel π.ker l a gh al e)

def SecLawWith (Q : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) → Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S : Set (ValuationSubring K)), S.Finite → InertiaInnerOutside π S →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), Q p K S PL → SecLawFr p l n π c PL → SecLawOut l n π c

def SecQCor : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) → Set (ValuationSubring (HE.Cl K)) → Prop :=
  fun p _ _ S PL => (∀ u ∈ PL, HE.below u ∉ S) ∧ IsDensePlaceSet p PL

def SecQOff : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) → Set (ValuationSubring (HE.Cl K)) → Prop :=
  fun _ _ _ S PL => PL = GenusZeroPrimeToP.closurePlacesOffSet S

theorem secLaw_cor (h : Law0Core) : SecLawWith SecQCor := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn PL hQ hFr
  exact h p l n hp hl hpl hn ka K hK E π hπ hπs c S hS hInn PL hQ.1 hQ.2 hFr

theorem secLaw_off (h : PuncturedLineFrobeniusOrbits.PuncturedLineAllPlaces) : SecLawWith SecQOff := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn PL hQ hFr
  subst hQ
  exact h p l n hp hl hpl hn ka K hK E π hπ hπs c S hS hInn hFr

def SecTowBack (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) (Q : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) → Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL,
    SecHyp P p l n ka K a s S₀ PL →
    ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧ H.Normal ∧
    ∃ (ka' K' : Type) (_ : Field ka') (_ : Finite ka') (_ : CharP ka' p) (_ : Field K') (_ : Algebra ka' K'),
      B.IsFunField ka' K' ∧
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K'),
      Continuous π ∧ Function.Surjective π ∧
    ∃ (c : Fin (n + 1) → π.ker) (S : Set (ValuationSubring K')), S.Finite ∧ InertiaInnerOutside π S ∧
    ∃ PL' : Set (ValuationSubring (HE.Cl K')), Q p K' S PL' ∧ SecLawFr p l (n + 1) π c PL' ∧
      (SecLawOut l (n + 1) π c → ∃ W, SecFixBy s H W)

theorem secExH_of (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) (Q : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) → Set (ValuationSubring (HE.Cl K)) → Prop) (hL : SecLawWith Q) (hT : SecTowBack P Q) : SecExH P := by
  intro p l n ka K _ _ _ _ _ a s S₀ PL hH
  have hH0 := hH
  obtain ⟨hp, hl, hpl, hn, -⟩ := hH0
  obtain ⟨H, hHo, hHn, ka', K', _, _, _, _, _, hK', E, _, _, _, _, _, _, π, hπ, hπs, c, S, hS, hInn, PL', hQ,
    hFr, hB⟩ := hT p l n ka K a s S₀ PL hH
  exact ⟨H, hHo, hHn, hB (hL p l (n + 1) hp hl hpl (by omega) ka' K' hK' E π hπ hπs c S hS hInn PL' hQ hFr)⟩

theorem secCor_of (h : Law0Core) (hT : SecTowBack (fun p K _ S₀ PL => (∀ u ∈ PL, HE.below u ∉ S₀) ∧ IsDensePlaceSet p PL) SecQCor)
    (hU : SectionAtMostOneFixedPlace (fun p K _ S₀ PL => (∀ u ∈ PL, HE.below u ∉ S₀) ∧ IsDensePlaceSet p PL)) (hK : SecKeep) : SectionCorollaryDensePlaces :=
  secWith_of _ (secExH_of _ _ (secLaw_cor h) hT) hU hK

theorem secOff_of (h : PuncturedLineFrobeniusOrbits.PuncturedLineAllPlaces) (hT : SecTowBack (fun _ K _ S₀ PL => PL = GenusZeroPrimeToP.closurePlacesOffSet S₀) SecQOff)
    (hU : SectionAtMostOneFixedPlace (fun _ K _ S₀ PL => PL = GenusZeroPrimeToP.closurePlacesOffSet S₀)) (hK : SecKeep) : SectionCorollaryAllPlacesOff :=
  secWith_of _ (secExH_of _ _ (secLaw_off h) hT) hU hK

end HR
end G
end PadicSections
