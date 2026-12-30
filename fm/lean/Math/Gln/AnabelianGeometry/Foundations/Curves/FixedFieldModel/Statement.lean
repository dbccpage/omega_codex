import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.InvariantSpan

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B

def FixedFieldModelExists : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N] (Q : Type) [Group Q] [Fintype Q]
  (ρ : Q →* (N ≃ₐ[k] N)) (Cu T : Finset (HPlace k N)) (gN gL e : ℕ), IsCurveActionWithPointSets ρ Cu T gN → largeDegreeAndPoints Cu T e gN →
    IsInnerRigidAction ρ → (Fintype.card Q : k) ≠ 0 → Cu.Nonempty →
    IsGenus k (IntermediateField.fixedField ρ.range) (gL : ℤ) → (4 * gL + 2) * Fintype.card Q ≤ e →
    ∀ (B : ℕ), T.card ≤ B → ∀ k₁ : Subfield k,
    (∀ a : k, (∃ P : Polynomial k, P ≠ 0 ∧ (∀ j, P.coeff j ∈ k₁) ∧ P.eval a = 0) → a ∈ k₁) →
    (∀ o q₀ x, frameNormalForm Cu T e ρ B o q₀ x ∈ k₁) →
    ∃ Z : Finset N, (∀ z ∈ Z, ∃ mu i, z = intFrameAveragedElement Cu T e ρ B mu i) ∧
    let L₁ := Subfield.closure (Set.range (fun c : k₁ => algebraMap k N c) ∪ (Z : Set N))
    (L₁ : Set N) ⊆ IntermediateField.fixedField ρ.range ∧
    IntermediateField.adjoin k (L₁ : Set N) = IntermediateField.fixedField ρ.range ∧
    (∀ a ∈ L₁, IsAlgebraic k a → ∃ c ∈ k₁, a = algebraMap k N c) ∧
    (∃ t ∈ L₁, Transcendental k t ∧ ∀ a ∈ L₁, ∃ P : MvPolynomial (Fin 2) k, P ≠ 0 ∧
      (∀ d, P.coeff d ∈ k₁) ∧ MvPolynomial.eval₂ (algebraMap k N) ![t, a] P = 0) ∧
    (∀ x ∈ Cu, ∃ a ∈ L₁, a ∉ x.1) ∧
    ∀ (thK : k ≃+* k) (th : N ≃+* N), (∀ c, th (algebraMap k N c) = algebraMap k N (thK c)) →
      (∀ c, c ∈ k₁ ↔ thK c ∈ k₁) → (∀ V V', carriesPlace₃ th V V' → (V ∈ Cu ↔ V' ∈ Cu)) →
      (∀ V V', carriesPlace₃ th V V' → (V ∈ T ↔ V' ∈ T)) → (∀ q, ∃ q', ∀ x, th (ρ q x) = ρ q' (th x)) →
      ∀ a ∈ L₁, th a ∈ L₁

end MarkedCurveModel
end G
end PadicSections
