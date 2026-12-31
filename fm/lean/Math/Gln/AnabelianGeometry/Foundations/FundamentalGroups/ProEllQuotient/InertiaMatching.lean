import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.LowerCentralMatching

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def NrLMatchC {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (π : E →* HE.GK K) (c : Fin n → π.ker) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (be : π.ker →* HR.MarkedLineGaloisGroup l a) (j : ℕ) (e : E) : Prop :=
  ∃ gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a gh ∧
    (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (π e x)) ∧
    ∀ i : Fin n, ∃ (s f : HR.MarkedLineGaloisGroup l a), twIsConj gh (be (c i)) s ∧ f ∈ nrLGam l a (j - 1) ∧
      be ⟨e * (c i).1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem (c i).1 (c i).2 e⟩ = f * s * f⁻¹

def InertiaMatchingLevelOne : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, NrLMatchC π c l a be 1 e

def InertiaMatchingLevelTwo : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, FixesConstants₂ p (π e) → NrLMatchC π c l a be 1 e → NrLMatchC π c l a be 2 e

def InertiaMatchingLevelSucc : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ j : ℕ, 2 ≤ j → (∀ e : E, FixesConstants₂ p (π e) → NrLMatchC π c l a be j e) →
          ∀ e : E, FixesConstants₂ p (π e) → NrLMatchC π c l a be (j + 1) e

def InertiaMatchingLimit : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, (∀ j : ℕ, NrLMatchC π c l a be j e) → NrLRelAt π l a be e

theorem geometricElementsMatched_of_inertiaMatchingLimit (h1 : InertiaMatchingLevelOne) (h2 : InertiaMatchingLevelTwo) (hj : InertiaMatchingLevelSucc) (hL : InertiaMatchingLimit) :
    GeometricElementsMatched := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg
    a ha hx l hl hlp be hbe hN h0 e he
  have h1' := h1 p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0
  have h2' := h2 p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0
  have hj' := hj p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0
  refine hL p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0 e ?_
  have hge : ∀ j, 2 ≤ j → ∀ e' : E, FixesConstants₂ p (π e') → NrLMatchC π c l a be j e' := by
    intro j hj2
    induction j with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge m 2 with hm | hm
      · have : m = 1 := by omega
        subst this
        intro e' he'
        exact h2' e' he' (h1' e')
      · exact hj' m hm (ih hm)
  intro j
  rcases j with _ | _ | j
  · obtain ⟨gh, g1, g2, g3⟩ := h1' e
    exact ⟨gh, g1, g2, g3⟩
  · exact h1' e
  · exact hge (j + 2) (by omega) e he

end GenusZeroPrimeToP
end G
end PadicSections
