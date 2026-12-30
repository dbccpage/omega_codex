import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

def ExistsSeparatingFunctionNonempty : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z₀ : L),
    GrdSet (k₁ := k₁) p z₀ → ∀ Y : Finset L, Y.Nonempty → (∀ y ∈ Y, y ∉ Set.range (algebraMap k₁ L)) →
    ∃ z : L, GrdSet (k₁ := k₁) p z ∧ (∀ σ : L ≃ₐ[k₁] L, (∀ y ∈ Y, σ y ∈ Y) → σ z = z) ∧
      (∀ (ι : Type) [Fintype ι] (Wv : ι → ValuationSubring L) (Fb : ι → Type)
        [∀ i, Field (Fb i)] [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)]
        (res : ∀ i, Wv i →+* Fb i), GrdData O z Wv Fb res →
        ∀ P Q : GrdPt O Fb, GrdSame O z Wv Fb res P Q → ∀ y ∈ Y, GrdOneVal O Wv Fb res P Q y) ∧
      ∀ W : ValuationSubring L, W.comap (algebraMap k₁ L) = O →
        (∃ y ∈ Y, y ∈ W ∧ ∀ c ∈ O, W.valuation (y - algebraMap k₁ L c) = 1) → GrdGauss O z W

end G
end PadicSections
