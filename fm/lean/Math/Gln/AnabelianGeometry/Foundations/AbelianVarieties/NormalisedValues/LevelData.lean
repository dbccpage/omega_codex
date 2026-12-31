import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.BoundedElementsStatement

noncomputable section

open Classical

namespace PadicSections.G.SingleLevelData

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.BoundedElementsStatement

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def IsThetaLevelData (p : ℕ) (T : ThetaVarietyData K Ω) (l m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω) : Prop :=
  1 ≤ m ∧ T.Λ ≤ W ∧ IsStableMaximalIsotropic T (l ^ (2 * m)) W ∧ IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f ∧
    ∀ (X : T.M) (q : Ω), IsNormalisingRoot p T (X + β) q → IsSumOfNormalisedThetaValues p T (f X / q ^ (l ^ (2 * m)))

def ScaledTranslationPowerFixes (T : ThetaVarietyData K Ω) (ν e : ℕ) {N : ℕ} (b : Fin N → T.M) (κ : Fin N → Ω) (f : T.M → Ω) : Prop :=
  ∀ j, (fun g : T.M → Ω => κ j • T.Tr (e ^ 2 * ν) (b j) g)^[e ^ 2] (fun Y => f Y ^ (e ^ 2)) =
    fun Y => f Y ^ (e ^ 2)

def ScalingExistence : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ l e : ℕ, l.Prime → l ≠ p → e.Prime → e ≠ p → e ≠ l → ∀ C : Finset T.M,
    (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) →
    ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b →
    ∀ (m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), IsThetaLevelData k p T l m W β f →
      ∃ κ : Fin N → Ω, (∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) ∧ ScaledTranslationPowerFixes T (l ^ (2 * m)) e b κ f

def VIn : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ l e : ℕ, l.Prime → l ≠ p → e.Prime → e ≠ p → e ≠ l → ∀ C : Finset T.M,
    (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) →
    ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b →
    ∀ (m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), IsThetaLevelData k p T l m W β f →
      ∀ κ : Fin N → Ω, (∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) → ∀ c ∈ C, ∀ j, psi T (l ^ (2 * m)) e b κ f j c ∈ k0 K k Ω

def ValueRatioDegreeBound : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ l e : ℕ, l.Prime → l ≠ p → e.Prime → e ≠ p → e ≠ l → ∀ C : Finset T.M,
    (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) →
    ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b →
    ∃ δ : ℕ, ∀ (m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), IsThetaLevelData k p T l m W β f →
      ∀ κ : Fin N → Ω, (∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) → ScaledTranslationPowerFixes T (l ^ (2 * m)) e b κ f →
        ∀ c ∈ C, ∀ j₀, psi T (l ^ (2 * m)) e b κ f j₀ c ≠ 0 → ∀ j,
          (minpoly K (psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c)).natDegree ≤ δ

def ValueRatioValuationBound : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ l e : ℕ, l.Prime → l ≠ p → e.Prime → e ≠ p → e ≠ l → ∀ C : Finset T.M,
    (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) →
    ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b →
    ∃ S : Finset Ω, (↑S : Set Ω) ⊆ k0 K k Ω ∧
      ∀ (m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), IsThetaLevelData k p T l m W β f →
      ∀ κ : Fin N → Ω, (∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) → ScaledTranslationPowerFixes T (l ^ (2 * m)) e b κ f →
        ∀ c ∈ C, ∀ j₀, psi T (l ^ (2 * m)) e b κ f j₀ c ≠ 0 → ∀ j,
          ∃ y₀ ∈ k0 K k Ω, ∃ y₁ ∈ k0 K k Ω, y₀ ≠ 0 ∧ psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c * y₀ = y₁ ∧
            ∀ w : ValuationSubring Ω, (∃ γ ∈ S, w.valuation y₀ ≤ w.valuation γ) ∧
              ∃ γ ∈ S, w.valuation y₁ ≤ w.valuation γ

theorem level_data_of_degree_and_valuation_bounds (hK : ScalingExistence) (hI : VIn) (hD : ValueRatioDegreeBound) (hV : ValueRatioValuationBound) : ScaledValueRatiosBounded := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb
  obtain ⟨δ, hδ⟩ := hD p K k Ω hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb
  obtain ⟨S, hS, hSv⟩ := hV p K k Ω hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb
  refine ⟨δ, S, hS, ?_⟩
  intro m W β f h1 h2 h3 h4 h5
  have hL : IsThetaLevelData k p T l m W β f := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨κ, hκ, hP⟩ := hK p K k Ω hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb m W β f hL
  refine ⟨κ, hκ, fun c hc j₀ hj₀ j => ⟨?_, hδ m W β f hL κ hκ hP c hc j₀ hj₀ j,
    hSv m W β f hL κ hκ hP c hc j₀ hj₀ j⟩⟩
  have hI' := hI p K k Ω hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb m W β f hL κ hκ c hc
  exact div_mem (hI' j) (hI' j₀)

end PadicSections.G.SingleLevelData
