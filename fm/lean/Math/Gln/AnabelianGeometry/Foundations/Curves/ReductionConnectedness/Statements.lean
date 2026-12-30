import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

def ExistsIndicatorReduction : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring L) (Fb : ι → Type) [∀ i, Field (Fb i)]
      [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i),
      GrdData O z Wv Fb res →
    ∀ I : Set ι, (∀ P Q : GrdPt O Fb, P.1 ∈ I → Q.1 ∉ I → ¬ GrdSame O z Wv Fb res P Q) →
      ∃ b ∈ gaussIntegralClosure O z, ∀ i (h : b ∈ Wv i), res i ⟨b, h⟩ = if i ∈ I then 1 else 0

def ExistsIndicatorReductionAtInfinity : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring L) (Fb : ι → Type) [∀ i, Field (Fb i)]
      [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i),
      GrdData O z Wv Fb res →
    ∀ I : Set ι, (∀ P Q : GrdPt O Fb, P.1 ∈ I → Q.1 ∉ I → ¬ GrdSame O z Wv Fb res P Q) →
      ∃ b ∈ gaussIntegralClosureInv O z, ∀ i (h : b ∈ Wv i), res i ⟨b, h⟩ = if i ∈ I then 1 else 0

def ZeroReductionDivisible : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → GrdRankOne O →
    ∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring L) (Fb : ι → Type) [∀ i, Field (Fb i)]
      [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i),
      GrdData O z Wv Fb res →
    ∀ x ∈ gaussIntegralFunctions O z, (∀ i (h : x ∈ Wv i), res i ⟨x, h⟩ = 0) →
      ∃ π : O, π ∈ IsLocalRing.maximalIdeal O ∧ π ≠ 0 ∧
        ∃ c ∈ gaussIntegralFunctions O z, x = algebraMap k₁ L (π : k₁) * c

def GaussLatticeCommonDenominator : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∃ a : O, a ≠ 0 ∧ ∀ y ∈ gaussIntegralFunctions O z, (∃ u ∈ adjoinIntegralClosure (k₁ := k₁) z, ∃ u' ∈ adjoinIntegralClosure (k₁ := k₁) z⁻¹, y = u + u') →
      ∃ b ∈ gaussIntegralClosure O z, ∃ b' ∈ gaussIntegralClosureInv O z, algebraMap k₁ L (a : k₁) * y = b + b'

def IntegralAtBothChartsConstant : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ x ∈ adjoinIntegralClosure (k₁ := k₁) z, x ∈ adjoinIntegralClosure (k₁ := k₁) z⁻¹ →
      x ∈ Set.range (algebraMap k₁ L)

end G
end PadicSections
