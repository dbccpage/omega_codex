import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.SectionFamilyStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.DivisionPoints
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ScaledTranslates

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def Reps (T : ThetaVarietyData K Ω) (n : ℕ) {N : ℕ} (b : Fin N → T.M) : Prop :=
  (∀ j, b j ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) (b j)) ∧ ∀ A ∈ T.TorsionPreimageSubgroup n, ∃ j, A - b j ∈ T.Λ

def psi (T : ThetaVarietyData K Ω) (ν e : ℕ) {N : ℕ} (b : Fin N → T.M) (κ : Fin N → Ω) (f : T.M → Ω) :
    Fin N → T.M → Ω :=
  fun j X => κ j * T.Tr (e ^ 2 * ν) (b j) (fun Y => f Y ^ (e ^ 2)) X

def Con : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ l e : ℕ, l.Prime → l ≠ p → e.Prime → e ≠ p → e ≠ l →
    ∃ (D : ℕ) (C : Finset T.M), (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) ∧
      ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b →
      ∀ (m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), 1 ≤ m → T.Λ ≤ W →
        IsStableMaximalIsotropic T (l ^ (2 * m)) W → IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f →
      ∀ κ : Fin N → Ω, (∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) →
        IsBasePointFreeFamily k T (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β) (psi T (l ^ (2 * m)) e b κ f) ∧
        (∀ X Y : T.M, (∃ a : Ω, ∀ j, psi T (l ^ (2 * m)) e b κ f j Y = a * psi T (l ^ (2 * m)) e b κ f j X)
          ↔ Y - X ∈ W) ∧
        (∀ i : Fin (h + 2) → Fin N, ∃ G : MvPolynomial (Fin (h + 2)) (k0 K k Ω), G ≠ 0 ∧
          G.IsHomogeneous D ∧ ∀ X, MvPolynomial.aeval (fun j => psi T (l ^ (2 * m)) e b κ f (i j) X) G = 0) ∧
        ∀ G : MvPolynomial (Fin N) (k0 K k Ω), G.IsHomogeneous D →
          (∀ c ∈ C, MvPolynomial.aeval (fun j => psi T (l ^ (2 * m)) e b κ f j c) G = 0) →
            ∀ X, MvPolynomial.aeval (fun j => psi T (l ^ (2 * m)) e b κ f j X) G = 0

def Val : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ l e : ℕ, l.Prime → l ≠ p → e.Prime → e ≠ p → e ≠ l → ∀ C : Finset T.M,
    (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) →
    ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b → ∃ Θ : Finset Ω,
      ∀ (m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), 1 ≤ m → T.Λ ≤ W →
        IsStableMaximalIsotropic T (l ^ (2 * m)) W → IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f →
        (∀ (X : T.M) (q : Ω), IsNormalisingRoot p T (X + β) q → IsSumOfNormalisedThetaValues p T (f X / q ^ (l ^ (2 * m)))) →
        ∃ κ : Fin N → Ω, (∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) ∧ ∀ c ∈ C, ∀ j₀,
          psi T (l ^ (2 * m)) e b κ f j₀ c ≠ 0 →
            ∀ j, psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c ∈ Θ

end PadicSections.G.ScaledTranslates
