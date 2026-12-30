import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.Statement

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def nrLGam (l : ℕ) {K : Type} [Field K] {n : ℕ} (a : Fin n → Option (HE.Cl K)) (j : ℕ) :
    Subgroup (HR.MarkedLineGaloisGroup l a) :=
  (Subgroup.lowerCentralSeries (⊤ : Subgroup (HR.MarkedLineGaloisGroup l a)) j).topologicalClosure

def NrLMatchMod {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (π : E →* HE.GK K) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (be : π.ker →* HR.MarkedLineGaloisGroup l a) (j : ℕ) (e : E) : Prop :=
  ∃ gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a gh ∧
    (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (π e x)) ∧
    ∀ f : π.ker, ∃ s : HR.MarkedLineGaloisGroup l a, twIsConj gh (be f) s ∧
      s⁻¹ * be ⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩ ∈ nrLGam l a j

def GeometricMatchedModCommutator : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, FixesConstants₂ p (π e) →
          NrLMatchMod π l a be 1 e

def GeometricMatchingKummerStep : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, FixesConstants₂ p (π e) →
          NrLMatchMod π l a be 1 e → NrLMatchMod π l a be 2 e

def GeometricMatchingWeightStep : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, FixesConstants₂ p (π e) →
          ∀ j : ℕ, 2 ≤ j → NrLMatchMod π l a be j e → NrLMatchMod π l a be (j + 1) e

def GeometricMatchingLimit : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, FixesConstants₂ p (π e) →
          (∀ j : ℕ, NrLMatchMod π l a be j e) → NrLRelAt π l a be e


theorem nrLMatchMod_zero {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {n : ℕ} (π : E →* HE.GK K) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (be : π.ker →* HR.MarkedLineGaloisGroup l a) (e : E) (h : NrLMatchMod π l a be 1 e) :
    NrLMatchMod π l a be 0 e := by
  obtain ⟨gh, h1, h2, h3⟩ := h
  refine ⟨gh, h1, h2, fun f => ?_⟩
  obtain ⟨s, hs, _⟩ := h3 f
  refine ⟨s, hs, ?_⟩
  apply Subgroup.le_topologicalClosure
  show _ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (HR.MarkedLineGaloisGroup l a)) 0
  exact Subgroup.mem_top _

theorem geometricElementsMatched_of_geometricMatchingLimit (hA : GeometricMatchedModCommutator) (h1 : GeometricMatchingKummerStep) (hW : GeometricMatchingWeightStep)
    (hL : GeometricMatchingLimit) : GeometricElementsMatched := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg
    a ha hx l hl hlp be hbe hN h0 e he
  have hA' := hA p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0 e he
  have h1' := h1 p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0 e he
  have hW' := hW p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0 e he
  refine hL p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl
    hlp be hbe hN h0 e he ?_
  have hge : ∀ j, 2 ≤ j → NrLMatchMod π l a be j e := by
    intro j hj
    induction j with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge m 2 with hm | hm
      · have : m = 1 := by omega
        subst this; exact h1' hA'
      · exact hW' m hm (ih hm)
  intro j
  rcases j with _ | _ | j
  · exact nrLMatchMod_zero π l a be e hA'
  · exact hA'
  · exact hge (j + 2) (by omega)

end GenusZeroPrimeToP
end G
end PadicSections
