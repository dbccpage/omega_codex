import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionStatements

noncomputable section

namespace PadicSections
namespace G

def GaussExtensionsIncomparable : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ W W' : ValuationSubring L, GrdGauss O z W → GrdGauss O z W' →
      W ≤ W' → W = W'

def ValuationRingsChineseRemainder : Prop :=
  ∀ (L : Type) [Field L] (ι : Type) [Fintype ι] [DecidableEq ι] (W : ι → ValuationSubring L),
    (∀ i j, W i ≤ W j → i = j) → ∀ (i : ι) (y : L), y ∈ W i →
      ∃ b : L, (∀ j, b ∈ W j) ∧ (W i).valuation (b - y) < 1 ∧ ∀ j, j ≠ i → (W j).valuation b < 1

def GaussFundamentalInequality : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∀ (ι : Type) [Fintype ι] (W : ι → ValuationSubring L), Function.Injective W →
      (∀ i, GrdGauss O z (W i)) → ∀ (m : ι → ℕ) (x : ∀ i, Fin (m i) → L), (∀ i j, x i j ∈ W i) →
      (∀ i (P : Fin (m i) → Polynomial k₁), (∀ j n, (P j).coeff n ∈ O) →
        (W i).valuation (∑ j, Polynomial.aeval z (P j) * x i j) < 1 →
        ∀ j n, O.valuation ((P j).coeff n) < 1) →
      ∑ i, m i ≤ Module.finrank (IntermediateField.adjoin k₁ {z}) L

end G
end PadicSections
