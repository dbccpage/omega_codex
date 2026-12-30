import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.LevelData

noncomputable section

open Classical

namespace PadicSections.G.DegreeBoundStatements

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.BoundedElementsStatement PadicSections.G.SingleLevelData

def RootOfUnityConjugatesDegreeBound : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  ∀ (t : Ω) (U : Subgroup (Ω ≃ₐ[K] Ω)) (r : ℕ), IsSeparable K t → U.index ≠ 0 → 1 ≤ r →
    (∀ σ ∈ U, ∃ z : Ω, z ^ r = 1 ∧ σ t = z * t) → (minpoly K t).natDegree ≤ U.index * r

def ValueRatiosSeparable₂ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ l e : ℕ, l.Prime → l ≠ p → e.Prime → e ≠ p → e ≠ l → ∀ C : Finset T.M,
    (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) →
    ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b →
    ∀ (m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), IsThetaLevelData k p T l m W β f →
      ∀ κ : Fin N → Ω, (∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) → ScaledTranslationPowerFixes T (l ^ (2 * m)) e b κ f →
        ∀ c ∈ C, ∀ j₀, psi T (l ^ (2 * m)) e b κ f j₀ c ≠ 0 → ∀ j, IsSeparable K (psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c)

def RatioMovedByRootOfUnity : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ l e : ℕ, l.Prime → l ≠ p → e.Prime → e ≠ p → e ≠ l → ∀ C : Finset T.M,
    (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) →
    ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b →
    ∃ d r : ℕ, 1 ≤ r ∧ ∀ (m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), IsThetaLevelData k p T l m W β f →
      ∀ κ : Fin N → Ω, (∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) → ScaledTranslationPowerFixes T (l ^ (2 * m)) e b κ f →
      ∃ U : Subgroup (Ω ≃ₐ[K] Ω), U.index ≠ 0 ∧ U.index ≤ d ∧ ∀ σ ∈ U,
        ∀ c ∈ C, ∀ j₀, psi T (l ^ (2 * m)) e b κ f j₀ c ≠ 0 → ∀ j, ∃ z : Ω, z ^ r = 1 ∧
          σ (psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c) = z * (psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c)

theorem valueRatioDegreeBound_of_conjugates_bound (hA : RootOfUnityConjugatesDegreeBound) (hS : ValueRatiosSeparable₂) (hG : RatioMovedByRootOfUnity) : ValueRatioDegreeBound := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb
  obtain ⟨d, r, hr, hd⟩ := hG p K k Ω hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb
  refine ⟨d * r, ?_⟩
  intro m W β f hL κ hκ hP c hc j₀ hj₀ j
  obtain ⟨U, hU0, hUd, hσ⟩ := hd m W β f hL κ hκ hP
  have hs := hS p K k Ω hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb m W β f hL κ hκ hP c hc j₀ hj₀ j
  calc _ ≤ U.index * r := hA p K k Ω hp hU _ U r hs hU0 hr (fun σ hσU => hσ σ hσU c hc j₀ hj₀ j)
    _ ≤ d * r := Nat.mul_le_mul_right r hUd

end PadicSections.G.DegreeBoundStatements
