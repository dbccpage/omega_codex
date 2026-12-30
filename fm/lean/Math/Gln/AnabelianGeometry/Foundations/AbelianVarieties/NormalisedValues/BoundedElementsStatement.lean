import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.ScaledTranslates

noncomputable section

open Classical

namespace PadicSections.G.BoundedElementsStatement

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates

def Bd {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (δ : ℕ)
    (S : Finset Ω) (t : Ω) : Prop :=
  t ∈ L ∧ (minpoly K t).natDegree ≤ δ ∧ ∃ y₀ ∈ L, ∃ y₁ ∈ L, y₀ ≠ 0 ∧ t * y₀ = y₁ ∧
    ∀ w : ValuationSubring Ω, (∃ γ ∈ S, w.valuation y₀ ≤ w.valuation γ) ∧
      ∃ γ ∈ S, w.valuation y₁ ≤ w.valuation γ

def ScaledValueRatiosBounded : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ l e : ℕ, l.Prime → l ≠ p → e.Prime → e ≠ p → e ≠ l → ∀ C : Finset T.M,
    (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) →
    ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b →
    ∃ (δ : ℕ) (S : Finset Ω), (↑S : Set Ω) ⊆ k0 K k Ω ∧
      ∀ (m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), 1 ≤ m → T.Λ ≤ W →
        IsStableMaximalIsotropic T (l ^ (2 * m)) W → IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f →
        (∀ (X : T.M) (q : Ω), IsNormalisingRoot p T (X + β) q → IsSumOfNormalisedThetaValues p T (f X / q ^ (l ^ (2 * m)))) →
        ∃ κ : Fin N → Ω, (∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) ∧ ∀ c ∈ C, ∀ j₀,
          psi T (l ^ (2 * m)) e b κ f j₀ c ≠ 0 → ∀ j,
            Bd (k0 K k Ω) δ S (psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c)

def BoundedElementsFinite : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (δ : ℕ) (S : Finset Ω), (↑S : Set Ω) ⊆ k0 K k Ω → {t : Ω | Bd (k0 K k Ω) δ S t}.Finite

theorem val_of_parts (hA : ScaledValueRatiosBounded) (hB : BoundedElementsFinite) : Val := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hK l e hl hlp he hep hel C hC N b hb
  obtain ⟨δ, S, hS, hlev⟩ := hA p K k Ω hp hU h T hT hK l e hl hlp he hep hel C hC N b hb
  refine ⟨(hB p K k Ω hp hU hK δ S hS).toFinset, ?_⟩
  intro m W β f h1 h2 h3 h4 h5
  obtain ⟨κ, hκ, hc⟩ := hlev m W β f h1 h2 h3 h4 h5
  exact ⟨κ, hκ, fun c hcC j₀ hj₀ j => (Set.Finite.mem_toFinset _).2 (hc c hcC j₀ hj₀ j)⟩

end PadicSections.G.BoundedElementsStatement
