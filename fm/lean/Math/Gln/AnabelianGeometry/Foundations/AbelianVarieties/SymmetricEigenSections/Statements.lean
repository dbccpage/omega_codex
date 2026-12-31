import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

namespace PadicSections.G.Statements₈

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def C1 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), l.Prime → l ≠ p → 1 ≤ m →
    IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f → IsStableMaximalIsotropic T (l ^ (2 * m)) W →
    ∀ t, Sim f (fun X => f (X + t)) ↔ t ∈ W

def C2 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), l.Prime → l ≠ p → 1 ≤ m →
    IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f → IsStableMaximalIsotropic T (l ^ (2 * m)) W →
    ∀ (β' : T.M) (f' : T.M → Ω), IsSymmetricEigenSection k T l (l ^ (2 * m)) W β' f' →
      ∃ t, 2 • t ∈ W ∧ t ∈ T.TorsionPreimageSubgroup (l * l ^ (2 * m)) ∧ Sim (fun X => f (X + t)) f'

def C3 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), l.Prime → l ≠ p → 1 ≤ m →
    IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f → IsStableMaximalIsotropic T (l ^ (2 * m)) W →
    ∃ U : Subgroup (Ω ≃ₐ[K] Ω), U.index ≠ 0 ∧ U.index ≤ 4 ^ h ∧ ∀ σ ∈ U, ∀ Q : T.M → Ωˣ,
        (∀ X, T.ϑ (σ • X) = (Q X : Ω) * σ (T.ϑ X)) → IsQuadraticUnitsFunction Q →
        Sim (T := T) (fun X => (Q X : Ω) ^ (l ^ (2 * m)) * σ (f X)) fun X => f (σ • X)

theorem glue (h1 : C1) (h2 : C2) (h3 : C3) : F2 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l m W β f hl hlp hm hSy hMi
  exact ⟨h1 p K k Ω hp hU h T hT l m W β f hl hlp hm hSy hMi,
    h2 p K k Ω hp hU h T hT l m W β f hl hlp hm hSy hMi,
    h3 p K k Ω hp hU h T hT l m W β f hl hlp hm hSy hMi⟩

end PadicSections.G.Statements₈
