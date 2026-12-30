import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section W

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def T8 (T : ThetaVarietyData K Ω) (p h : ℕ) (L0 : IntermediateField K Ω) : Prop :=
  ∀ a : T.M, T.Gen h L0 a → ∃ (N : ℕ) (B : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T.IsFixedOverSubfield L0 X₀ ∧ T.ϑ (X₀ + a) ≠ 0 ∧
    (∀ i, ∑ j, B i j = p • a ∧ (∀ j : Fin p, j.val ≠ 0 → T.IsFixedOverSubfield L0 (B i j)) ∧ T.ThetaTranslateProduct (B i) X₀ ≠ 0 ∧
      r i ∈ L0 ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ∧
    LinearIndependent (↥(L0 ⊔ T.fl (p • a))) r ∧
    (∀ X : T.M, (T.ϑ (X + a) / T.ϑ (X₀ + a)) ^ p = ∑ i, r i * (T.ThetaTranslateProduct (B i) X / T.ThetaTranslateProduct (B i) X₀)) ∧
    ∀ B' : Fin p → T.M, ∑ j, B' j = p • a →
      T.ThetaTranslateProduct B' ∈ Submodule.span Ω (Set.range fun i => T.ThetaTranslateProduct (B i))

def TorsionZeroCountBound (T : ThetaVarietyData K Ω) (p h : ℕ) (L0 : IntermediateField K Ω) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ c : ℕ, ∀ (j : ℕ) (A : T.M), ∀ f ∈ T.Sec L0 n A, T.IsFixedOverSubfield L0 A → f ≠ 0 →
    ¬ p ∣ j → n + 2 ≤ j ^ 2 →
      Set.ncard {x : T.TorsionQuotient (j ^ 2) | f ((Quotient.out x : T.TorsionPreimageSubgroup (j ^ 2)) : T.M) = 0} * j ^ 4 ≤
        c * j ^ (4 * h)

end W

def T8J : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → T8 T p C.g (k0 K k Ω)

def T8P : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  T8 T p h (k0 K k Ω) → T8 T' p h' (k0 K k Ω) → T8 (T.prod T') p (h + h') (k0 K k Ω)

def CzJ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → TorsionZeroCountBound T p C.g (k0 K k Ω)

def CzP : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  TorsionZeroCountBound T p h (k0 K k Ω) → TorsionZeroCountBound T' p h' (k0 K k Ω) → TorsionZeroCountBound (T.prod T') p (h + h') (k0 K k Ω)


end PadicSections.G.Mv
