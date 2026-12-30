import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def IsNormalisingRoot (p : ℕ) (T : ThetaVarietyData K Ω) (X : T.M) (q : Ω) : Prop :=
  ∃ n : ℕ, ¬ p ∣ n ∧ n • X ∈ T.Λ ∧ q ^ (n ^ 2) = T.cx (n • X)

def IsStableMaximalIsotropic (T : ThetaVarietyData K Ω) (ν : ℕ) (W : AddSubgroup T.M) : Prop :=
  (∀ A, A ∈ W ↔ A ∈ T.TorsionPreimageSubgroup ν ∧ ∀ B ∈ W, T.ee ν A B = 1) ∧ ∀ σ : Ω ≃ₐ[K] Ω, ∀ A ∈ W, σ • A ∈ W

def Sim {T : ThetaVarietyData K Ω} (f f' : T.M → Ω) : Prop :=
  ∃ (a : Ωˣ) (η : T.M →+ Additive Ωˣ), ∀ X, f' X = (a : Ω) * ((Additive.toMul (η X) : Ωˣ) : Ω) * f X

variable (k) in
def IsSymmetricEigenSection (T : ThetaVarietyData K Ω) (l ν : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω) : Prop :=
  T.IsFixedOverSubfield (k0 K k Ω) β ∧ β ∈ T.TorsionPreimageSubgroup (l * ν) ∧ f ∈ T.Sec (k0 K k Ω) ν (ν • β) ∧ f ≠ 0 ∧
    (∀ w ∈ W, ∃ a : Ω, T.Tr ν w f = a • f) ∧ Sim f fun X => f (-X)

def IsSumOfNormalisedThetaValues (p : ℕ) (T : ThetaVarietyData K Ω) (x : Ω) : Prop :=
  ∃ (r : ℕ) (Y : Fin r → T.M) (q : Fin r → Ω), (∀ i, IsNormalisingRoot p T (Y i) (q i)) ∧ x = ∑ i, T.ϑ (Y i) / q i

def EigenSectionsOfSquareLevel (T : ThetaVarietyData K Ω) (ν : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω)
    (L : IntermediateField K Ω) (e : ℕ) : Set (T.M → Ω) :=
  {F | F ∈ T.Sec L (e ^ 2 * ν) ((e ^ 2 * ν) • β) ∧
    ∀ w ∈ W, ∀ a : Ω, T.Tr ν w f = a • f → T.Tr (e ^ 2 * ν) w F = a ^ (e ^ 2) • F}


def Z1 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ (n : ℕ) (A : T.M) (f : T.M → Ω), 2 ≤ n → T.IsFixedOverSubfield L A →
    f ∈ T.Sec L n A → f ≠ 0 → ∀ (r : ℕ) (a : Ω) (X Y : T.M), 3 ≤ r → a ≠ 0 →
    (∀ B : Fin r → T.M, ∑ i, B i = 0 → ∏ i, f (Y + B i) = a * ∏ i, f (X + B i)) →
    ∃ (η : T.M →+ Additive Ωˣ) (a' : Ωˣ), ∀ U, f (U + (Y - X)) = (a' : Ω) * ((Additive.toMul (η U) : Ωˣ) : Ω) * f U

def NormalisedThetaValuesBounded : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∃ S : Finset Ω, (↑S : Set Ω) ⊆ k0 K k Ω ∧ ∀ (w : ValuationSubring Ω) (X : T.M) (q : Ω), IsNormalisingRoot p T X q →
    ∃ γ ∈ S, w.valuation (T.ϑ X / q) ≤ w.valuation γ

def Sv : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (X Y : T.M) (q q' : Ω), IsNormalisingRoot p T X q → IsNormalisingRoot p T Y q' → T.ϑ Y ≠ 0 →
    IsSeparable K ((T.ϑ X / q) / (T.ϑ Y / q'))

def Qq : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∀ (a : ℕ) (y : T.M), y ∈ T.Λ → T.cx (a • y) = T.cx y ^ (a ^ 2)) ∧
    ∀ (a : ℕ) (X b : T.M) (q q' : Ω), IsNormalisingRoot p T X q → IsNormalisingRoot p T b q' → a • b ∈ T.Λ →
      IsNormalisingRoot p T (a • X + b) (q ^ (a ^ 2) * q' * T.χx (a • b) X)

def F1 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l m : ℕ) (W : AddSubgroup T.M), l.Prime → l ≠ p → 1 ≤ m → IsStableMaximalIsotropic T (l ^ (2 * m)) W →
    ∃ (β : T.M) (f : T.M → Ω), IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f ∧
      ∀ (X : T.M) (q : Ω), IsNormalisingRoot p T (X + β) q → IsSumOfNormalisedThetaValues p T (f X / q ^ (l ^ (2 * m)))

def S4 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ σ : Ω ≃ₐ[K] Ω, ∃ Q : T.M → Ωˣ, IsQuadraticUnitsFunction Q ∧ (∀ X, T.ϑ (σ • X) = (Q X : Ω) * σ (T.ϑ X)) ∧
    ∀ (n : ℕ) (A : T.M) (f : T.M → Ω), 2 ≤ n → T.IsFixedOverSubfield (k0 K k Ω) A →
      (∃ (a : ℕ) (A' : T.M), 2 ≤ a ∧ ¬ p ∣ a ∧ n = a ^ 2 ∧ T.IsFixedOverSubfield (k0 K k Ω) A' ∧ A = a • A') →
      f ∈ T.Sec (k0 K k Ω) n A → ∃ f' ∈ T.Sec (k0 K k Ω) n (σ • A),
        Sim (T := T) (fun X => (Q X : Ω) ^ n * σ (f X)) fun X => f' (σ • X)

def F2 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω), l.Prime → l ≠ p → 1 ≤ m →
    IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f → IsStableMaximalIsotropic T (l ^ (2 * m)) W →
    (∀ t, Sim f (fun X => f (X + t)) ↔ t ∈ W) ∧
    (∀ (β' : T.M) (f' : T.M → Ω), IsSymmetricEigenSection k T l (l ^ (2 * m)) W β' f' →
      ∃ t, 2 • t ∈ W ∧ t ∈ T.TorsionPreimageSubgroup (l * l ^ (2 * m)) ∧ Sim (fun X => f (X + t)) f') ∧
    ∃ U : Subgroup (Ω ≃ₐ[K] Ω), U.index ≠ 0 ∧ U.index ≤ 4 ^ h ∧ ∀ σ ∈ U, ∀ Q : T.M → Ωˣ,
        (∀ X, T.ϑ (σ • X) = (Q X : Ω) * σ (T.ϑ X)) → IsQuadraticUnitsFunction Q →
        Sim (T := T) (fun X => (Q X : Ω) ^ (l ^ (2 * m)) * σ (f X)) fun X => f (σ • X)

def F3 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l m : ℕ) (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω) (e : ℕ) (L : IntermediateField K Ω),
    l.Prime → l ≠ p → 1 ≤ m → IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f → IsStableMaximalIsotropic T (l ^ (2 * m)) W →
    ¬ p ∣ e → ¬ l ∣ e → 2 ≤ e → IsAlgClosedFiniteTrdeg L →
    Module.finrank L (Submodule.span L (EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e)) = e ^ (2 * h) ∧
    (∀ b ∈ T.TorsionPreimageSubgroup (e ^ 2), T.IsFixedOverSubfield (k0 K k Ω) b → ∀ F ∈ EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e,
      T.Tr (e ^ 2 * l ^ (2 * m)) b F ∈ EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e) ∧
    ∀ U : Submodule L (T.M → Ω), U ≤ Submodule.span L (EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e) →
      (∀ b ∈ T.TorsionPreimageSubgroup (e ^ 2), T.IsFixedOverSubfield (k0 K k Ω) b → ∀ F ∈ U, T.Tr (e ^ 2 * l ^ (2 * m)) b F ∈ U) →
      U = ⊥ ∨ U = Submodule.span L (EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e)

end PadicSections.G.ZarhinThetaJacobians
