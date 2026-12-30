import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Statement

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

noncomputable def valuationInertiaFixedField {N : Type*} [Field N] (K : Subfield N)
    (v : AddValuation N (WithTop ℝ)) : Subfield N :=
  (IntermediateField.fixedField
    (Subgroup.closure {σ : N ≃ₐ[K] N | ∀ w, 0 ≤ v w → 0 < v (σ w - w)})).toSubfield

def galoisValueGroupEq : Prop :=
  ∀ (N : Type) [Field N] (p : ℕ) (v : AddValuation N (WithTop ℝ)) (C K : Subfield N)
    [FiniteDimensional K N] [IsGalois K N],
    isRootClosedConstantSet p v (C : Set N) → (∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) →
    (∀ x ∈ K, x ≠ 0 → ∃ c ∈ C, v c = v x) →
    ∀ z : N, z ≠ 0 → ∃ c ∈ C, v c = v z

def isRadicalTower {N : Type*} [Field N] (p : ℕ) (L : Subfield N) (r : ℕ)
    (F : ℕ → Subfield N) (y : ℕ → N) : Prop :=
  F 0 = L ∧ F r = ⊤ ∧
    (∀ j ≤ r, L ≤ F j ∧ FiniteDimensional (F j) N ∧ IsGalois (F j) N) ∧
    ∀ j < r, y j ^ p ∈ F j ∧ y j ∉ F j ∧
      ((IntermediateField.adjoin (F j) {y j} : IntermediateField (F j) N) : Set N) =
        (F (j + 1) : Set N)

def pGroupKummerTowerExists : Prop :=
  ∀ (N : Type) [Field N] (p : ℕ) [Fact p.Prime] (L : Subfield N)
    [FiniteDimensional L N] [IsGalois L N],
    IsPGroup p (N ≃ₐ[L] N) → (∃ ζ ∈ L, IsPrimitiveRoot ζ p) →
    ∃ (r : ℕ) (F : ℕ → Subfield N) (y : ℕ → N), isRadicalTower p L r F y

def inertiaRadicalTowerExists : Prop :=
  ∀ (N : Type) [Field N] (p : ℕ) [Fact p.Prime] (v : AddValuation N (WithTop ℝ))
    (C K : Subfield N) [FiniteDimensional K N] [IsGalois K N],
    isRootClosedConstantSet p v (C : Set N) → C ≤ K → (∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) →
    (∀ x ∈ K, x ≠ 0 → ∃ c ∈ C, v c = v x) →
    K ≤ valuationInertiaFixedField K v ∧
      ∃ (r : ℕ) (F : ℕ → Subfield N) (y : ℕ → N), isRadicalTower p (valuationInertiaFixedField K v) r F y ∧
        ∀ j ≤ r, ∀ σ : N ≃ₐ[F j] N, ∀ z, v (σ z) = v z

def unramifiedGeneratorExists : Prop :=
  ∀ (N : Type) [Field N] (p : ℕ) [Fact p.Prime] (v : AddValuation N (WithTop ℝ))
    (C K : Subfield N) [FiniteDimensional K N] [IsGalois K N],
    isRootClosedConstantSet p v (C : Set N) → C ≤ K → (∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) →
    hasConstValuesAndPthPowersMod p v (C : Set N) (K : Set N) →
    ∃ (F : N[X]) (x : N), x ∈ valuationInertiaFixedField K v ∧ 0 ≤ v x ∧ F.Monic ∧
      (∀ i, F.coeff i ∈ K ∧ 0 ≤ v (F.coeff i)) ∧ F.eval x = 0 ∧
      v (F.derivative.eval x) = 0 ∧
      ∀ z ∈ valuationInertiaFixedField K v, 0 ≤ v z →
        ∃ f : N[X], (∀ i, f.coeff i ∈ K ∧ 0 ≤ v (f.coeff i)) ∧ z = f.eval x

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
