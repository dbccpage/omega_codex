import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.DegreeBoundStatements

noncomputable section

open Classical

namespace PadicSections.G.GaloisStatements

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.DegreeBoundStatements

def FiniteIndexMovesByLattice : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (e : ℕ) (C : Finset T.M), (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) →
    ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b →
    ∃ V : Subgroup (Ω ≃ₐ[K] Ω), V.index ≠ 0 ∧ ∀ σ ∈ V,
      (∀ c ∈ C, σ • c - c ∈ T.Λ) ∧ ∀ j, σ • b j - b j ∈ T.Λ

def SimilarSectionAutomorphismFixes : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ l e : ℕ, l.Prime → l ≠ p → e.Prime → e ≠ p → e ≠ l → ∀ C : Finset T.M,
    (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) →
    ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b →
    ∀ (m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), IsThetaLevelData k p T l m W β f →
      ∀ κ : Fin N → Ω, (∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) → ScaledTranslationPowerFixes T (l ^ (2 * m)) e b κ f →
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ Q : T.M → Ωˣ, (∀ X, T.ϑ (σ • X) = (Q X : Ω) * σ (T.ϑ X)) → IsQuadraticUnitsFunction Q →
        Sim (T := T) (fun X => (Q X : Ω) ^ (l ^ (2 * m)) * σ (f X)) fun X => f (σ • X)) →
      ∀ c ∈ C, σ • c - c ∈ T.Λ → (∀ j, σ • b j - b j ∈ T.Λ) →
        ∀ j₀, psi T (l ^ (2 * m)) e b κ f j₀ c ≠ 0 → ∀ j,
          σ ((psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c) ^ (e ^ 2)) = (psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c) ^ (e ^ 2)

theorem degree_or_digit_sums_of_parts (hA : FiniteIndexMovesByLattice) (hB : SimilarSectionAutomorphismFixes) (hF2 : F2) : RatioMovedByRootOfUnity := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb
  obtain ⟨V, hV0, hV⟩ := hA p K k Ω hp hU h T hT e C hC N b hb
  refine ⟨4 ^ h * V.index, e ^ 2, Nat.one_le_iff_ne_zero.2 (pow_ne_zero 2 he.ne_zero), ?_⟩
  intro m W β f hL κ hκ hP
  obtain ⟨-, -, U, hU0, hU4, hUσ⟩ := hF2 p K k Ω hp hU h T hT l m W β f hl hlp hL.1 hL.2.2.2.1 hL.2.2.1
  refine ⟨U ⊓ V, Subgroup.index_inf_ne_zero hU0 hV0,
    le_trans Subgroup.index_inf_le (Nat.mul_le_mul_right _ hU4), ?_⟩
  intro σ hσ c hc j₀ hj₀ j
  have key := hB p K k Ω hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb m W β f hL κ hκ hP σ
    (hUσ σ hσ.1) c hc ((hV σ hσ.2).1 c hc) (hV σ hσ.2).2 j₀ hj₀ j
  by_cases ht : psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c = 0
  · exact ⟨1, one_pow _, by rw [ht, map_zero, mul_zero]⟩
  · refine ⟨σ (psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c) / (psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c), ?_, ?_⟩
    · rw [div_pow, ← map_pow, key, div_self (pow_ne_zero _ ht)]
    · rw [div_mul_cancel₀ _ ht]

end PadicSections.G.GaloisStatements
