import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.CrossedMaps

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def IsProLQuotientMatchingInertia {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (π : E →* HE.GK K) (c : Fin n → π.ker) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (be : π.ker →* HR.MarkedLineGaloisGroup l a) : Prop :=
  Continuous be ∧ Function.Surjective be ∧
    be.ker = ⨅ (N : Subgroup π.ker) (_ : IsOpen (N : Set π.ker)) (_ : N.Normal)
      (_ : ∃ m : ℕ, N.index = l ^ m), N ∧
    ∀ i, ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a i) V} _ W.1 ∧
      (Subgroup.zpowers (c i)).topologicalClosure.map be = twStab W

def NrLRelAt {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (π : E →* HE.GK K) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (be : π.ker →* HR.MarkedLineGaloisGroup l a) (e : E) : Prop :=
  ∃ gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a gh ∧
    (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (π e x)) ∧
    ∀ f : π.ker, twIsConj gh (be f) (be ⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩)

def NrLRest {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (π : E →* HE.GK K) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (be : π.ker →* HR.MarkedLineGaloisGroup l a) : Prop :=
  ∀ (g : HE.GK K) (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a), HR.FixesLineCoordinate l a gh →
    (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) →
    ∃ e : E, π e = g ∧ ∀ f : π.ker,
      twIsConj gh (be f) (be ⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩)

def NrLNrm {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (be : π.ker →* HR.MarkedLineGaloisGroup l a) : Prop :=
  ∀ x ∈ finiteCuspTriples n, ∀ (cc : ℕ) (y : HR.MarkedLineTower l a), y ^ (l ^ cc) = HR.tM l a - HR.cM l a ((a x.1).getD 0) →
    ∀ g : HE.GK K, FixesConstants₂ p g → ∀ e e' : E, π e = g → π e' = g → NormalizesCuspSubgroup π c x.2.1 e →
    NormalizesCuspSubgroup π c x.2.2 e' → ∀ f : π.ker, (f : E) = e * e'⁻¹ → ∀ ze : HE.Cl K,
    (be f) y = HR.cM l a ze * y → ∀ r : HE.Cl K, r ^ (l ^ cc) = xOf a x → g r = ze * r

def ProLSpecialization : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∃ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be ∧ NrLNrm p π c l a be ∧ (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1)

def GeometricElementsMatched : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        ∀ e : E, FixesConstants₂ p (π e) → NrLRelAt π l a be e

def AllMatchedOfGeometricAndFrobenius : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        (∀ e : E, FixesConstants₂ p (π e) → NrLRelAt π l a be e) → NrLRest π l a be

theorem proEllQuotientConclusion_of_crossedMapKummerForm (hSp : ProLSpecialization) (hG : GeometricElementsMatched) (hE : AllMatchedOfGeometricAndFrobenius) :
    CofWith fun p K _ E _ _ _ π n c S =>
      ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p → ProEllQuotientConclusion π c l a := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg
    a ha hx l hl hlp
  obtain ⟨be, hbe, hn0, h0⟩ :=
    hSp p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl hlp
  have hg := hG p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl hlp
    be hbe hn0 h0
  have hr := hE p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hkg a ha hx l hl hlp
    be hbe hn0 h0 hg
  obtain ⟨h1, h2, h3, h4⟩ := hbe
  exact ⟨be, h1, h2, h3, h4, hr⟩

theorem nrL_proLPartOfCrossedMaps (hSp : ProLSpecialization) (hG : GeometricElementsMatched) (hE : AllMatchedOfGeometricAndFrobenius) : ProLPartOfCrossedMaps :=
  proEllQuotientConclusion_of_crossedMapKummerForm hSp hG hE

end GenusZeroPrimeToP
end G
end PadicSections
