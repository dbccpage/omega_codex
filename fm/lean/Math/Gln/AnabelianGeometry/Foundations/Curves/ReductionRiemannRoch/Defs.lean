import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

def HasValueAtPlace {κ F : Type} [Field κ] [Field F] [Algebra κ F] (x : HPlace κ F) (f : F) (c : κ) : Prop :=
  x.1.valuation (f - algebraMap κ F c) < 1

def integralFunctionsBoundedPole {κ F : Type} [Field κ] [Field F] [Algebra κ F] (t : F) (N : ℕ) : Set F :=
  {f | IsIntegral (Algebra.adjoin κ {t}) f ∧ IsIntegral (Algebra.adjoin κ {t⁻¹}) (f * t⁻¹ ^ N)}

def IntegralSubspaceDimensionLowerBound : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (z : L), GrdSet (k₁ := k₁) p z →
    ∀ g : ℤ, IsGenus k₁ L g → ∀ N : ℕ, ∃ U : Submodule k₁ L, FiniteDimensional k₁ U ∧
      (∀ y ∈ U, y ∈ adjoinIntegralClosure (k₁ := k₁) z ∧ y * z⁻¹ ^ N ∈ adjoinIntegralClosure (k₁ := k₁) z⁻¹) ∧
      (N : ℤ) * Module.finrank (IntermediateField.adjoin k₁ {z}) L + 1 - g ≤ Module.finrank k₁ U

def IndependentReductionsExist : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring L) (Fb : ι → Type) [∀ i, Field (Fb i)]
      [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i),
      GrdData O z Wv Fb res →
    ∀ U : Submodule k₁ L, FiniteDimensional k₁ U → (∀ x ∈ U, x ∈ adjoinIntegralClosure (k₁ := k₁) z) →
      ∃ (y : Fin (Module.finrank k₁ U) → L) (hy : ∀ j i, y j ∈ Wv i),
        (∀ j, y j ∈ U ∧ y j ∈ gaussIntegralFunctions O z) ∧
        LinearIndependent (IsLocalRing.ResidueField O)
          (fun j => (fun i => res i ⟨y j, hy j i⟩ : (i : ι) → Fb i))

def ReductionsIntegral : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring L) (Fb : ι → Type) [∀ i, Field (Fb i)]
      [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i),
      GrdData O z Wv Fb res → ∀ i (hz : z ∈ Wv i),
      (∀ b ∈ gaussIntegralClosure O z, ∀ hb : b ∈ Wv i,
        IsIntegral (Algebra.adjoin (IsLocalRing.ResidueField O) {res i ⟨z, hz⟩}) (res i ⟨b, hb⟩)) ∧
      (∀ b ∈ gaussIntegralClosureInv O z, ∀ hb : b ∈ Wv i,
        IsIntegral (Algebra.adjoin (IsLocalRing.ResidueField O) {(res i ⟨z, hz⟩)⁻¹}) (res i ⟨b, hb⟩))

def EvaluationOntoFinitePlaces : Prop :=
  ∀ (κ F : Type) [Field κ] [Field F] [Algebra κ F], IsAlgClosed κ → IsFunField κ F →
    ∀ gF : ℤ, IsGenus κ F gF → ∀ t : F, Transcendental κ t → ∀ X : Finset (HPlace κ F),
    ∃ N0 : ℕ, ∀ N ≥ N0, ∃ (S : Submodule κ F) (ev : HPlace κ F → (S →ₗ[κ] κ)),
      (∀ f, f ∈ S ↔ f ∈ integralFunctionsBoundedPole (κ := κ) t N) ∧ FiniteDimensional κ S ∧
      (Module.finrank κ S : ℤ) ≤ N * Module.finrank (IntermediateField.adjoin κ {t}) F - gF + 1 ∧
      (∀ x ∈ X, ∀ f : S, ((∃ c, HasValueAtPlace x t c) → HasValueAtPlace x (f : F) (ev x f)) ∧
        (¬ (∃ c, HasValueAtPlace x t c) → HasValueAtPlace x ((f : F) * t⁻¹ ^ N) (ev x f))) ∧
      ∀ a : HPlace κ F → κ, ∃ f : S, ∀ x ∈ X, ev x f = a x

def ReductionTranscendental : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring L) (Fb : ι → Type) [∀ i, Field (Fb i)]
      [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i),
      GrdData O z Wv Fb res → ∀ i (hz : z ∈ Wv i),
      Transcendental (IsLocalRing.ResidueField O) (res i ⟨z, hz⟩)

def ReductionDegreeSumLe : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring L) (Fb : ι → Type) [∀ i, Field (Fb i)]
      [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i),
      GrdData O z Wv Fb res → ∀ hz : ∀ i, z ∈ Wv i,
      ∑ i, Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O)
          {res i ⟨z, hz i⟩}) (Fb i) ≤ Module.finrank (IntermediateField.adjoin k₁ {z}) L

def EvaluationLinearAlgebraBound : Prop :=
  ∀ (κ M Pt : Type) [Field κ] [AddCommGroup M] [Module κ M] [FiniteDimensional κ M]
    (ev : Pt → (M →ₗ[κ] κ)) (cl : Finset (Finset Pt)),
    (cl : Set (Finset Pt)).PairwiseDisjoint id →
    (∀ a : Pt → κ, ∃ v : M, ∀ K ∈ cl, ∀ P ∈ K, ev P v = a P) →
    ∀ (n : ℕ) (v : Fin n → M), LinearIndependent κ v →
      (∀ j, ∀ K ∈ cl, ∀ P ∈ K, ∀ Q ∈ K, ev P (v j) = ev Q (v j)) →
      (n : ℤ) ≤ Module.finrank κ M - ∑ K ∈ cl, ((K.card : ℤ) - 1)

def ResidueFieldAlgClosed : Prop :=
  ∀ (k₁ : Type) [Field k₁] (O : ValuationSubring k₁), IsAlgClosed k₁ →
    IsAlgClosed (IsLocalRing.ResidueField O)

end G
end PadicSections
