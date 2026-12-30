import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def LevelImagesFinitelyManyEquations : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ l : ℕ, l.Prime → l ≠ p →
    ∃ (N D R N₀ : ℕ) (𝒮 : Set (Fin R → Fin N → Ω)), N₀ ≠ 0 ∧ 𝒮.Finite ∧
      ∀ (m : ℕ) (W : AddSubgroup T.M), T.Λ ≤ W → IsStableMaximalIsotropic T (l ^ (2 * m)) W → 1 ≤ m →
        ∃ (ψ : Fin N → T.M → Ω) (A : T.M), IsBasePointFreeFamily k T (N₀ ^ 2 * l ^ (2 * m)) A ψ ∧
          (∀ X Y : T.M, (∃ a : Ω, ∀ j, ψ j Y = a * ψ j X) ↔ Y - X ∈ W) ∧
          (∀ i : Fin (h + 2) → Fin N, ∃ G : MvPolynomial (Fin (h + 2)) (k0 K k Ω), G ≠ 0 ∧
            G.IsHomogeneous D ∧ ∀ X, MvPolynomial.aeval (fun j => ψ (i j) X) G = 0) ∧
          ∃ Tp ∈ 𝒮, ∀ G : MvPolynomial (Fin N) (k0 K k Ω), G.IsHomogeneous D →
            ((∀ ρ, MvPolynomial.aeval (Tp ρ) G = 0) ↔ ∀ X, MvPolynomial.aeval (fun j => ψ j X) G = 0)

def EquivariantPointedMapAdditive : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  ∀ u : ThetaQuotientGroup T → ThetaQuotientGroup T',
    (∀ (X : T.M) (X' : T'.M), u (cl T X) = cl T' X' →
      (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → u (cl T (σ • X)) = cl T' (σ • X')) ∧
        ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → u (cl T (T.red s X)) = cl T' (T'.red s X')) →
    u 0 = 0 → ∀ x y, u (x + y) = u x + u y

def InfinitelyManyLevelsIsomorphic : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ (l : ℕ) (W : ℕ → AddSubgroup T.M),
    l.Prime → l ≠ p → (∀ m ≥ 1, IsStableMaximalIsotropic T (l ^ (2 * m)) (W m)) →
    ∃ m₀ ≥ 1, ∀ a : ℕ, ∃ m ≥ a, ∃ (ū : T.M ⧸ W m₀ ≃+ T.M ⧸ W m) (u u' : ThetaQuotientGroup T →+ ThetaQuotientGroup T), IsHeightPairingAdjoint k u u' ∧
      ∀ X Y : T.M, ū (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y →
        u (cl T X) = cl T (l ^ (2 * m) • Y) ∧ u' (cl T Y) = cl T (l ^ (2 * m₀) • X)

end PadicSections.G.ZarhinThetaJacobians
