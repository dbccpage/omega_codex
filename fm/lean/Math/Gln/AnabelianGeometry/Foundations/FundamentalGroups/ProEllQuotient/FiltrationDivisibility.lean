import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.Statement

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def MatchedOfPowerMatched : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be →
      (∀ e : E, FixesConstants₂ p (π e) → NrLRelAt π l a be e) →
        ∀ (e0 : E) (d m : ℕ), 1 ≤ d → 1 ≤ m → (∀ z ∈ HE.kSet (K := K) p, π e0 z = z ^ (p ^ d)) →
          NrLRelAt π l a be (e0 ^ m) → NrLRelAt π l a be e0

def MatchedOfGeometricAndFrobenius : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        (∀ e : E, FixesConstants₂ p (π e) → NrLRelAt π l a be e) →
        (∀ (e0 : E) (d m : ℕ), 1 ≤ d → 1 ≤ m → (∀ z ∈ HE.kSet (K := K) p, π e0 z = z ^ (p ^ d)) →
          NrLRelAt π l a be (e0 ^ m) → NrLRelAt π l a be e0) →
        ∀ e : E, NrLRelAt π l a be e

def LawOfMatchedLiftOverEach : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be →
      (∀ e : E, NrLRelAt π l a be e) → NrLRest π l a be

theorem nrLEnd_of (hD : MatchedOfPowerMatched) (hA : MatchedOfGeometricAndFrobenius) (hO : LawOfMatchedLiftOverEach) : AllMatchedOfGeometricAndFrobenius := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD0 ka hk hkg
    a ha hx l hl hlp be hbe hnr h0 hg
  have hd := hD p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD0 ka hk hkg a ha hx l hl hlp
    be hbe hnr hg
  have hall := hA p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD0 ka hk hkg a ha hx l hl hlp
    be hbe hnr h0 hg hd
  exact hO p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD0 ka hk hkg a ha hx l hl hlp
    be hbe hnr hall

end GenusZeroPrimeToP
end G
end PadicSections
