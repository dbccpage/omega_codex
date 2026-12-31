import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

def PowerOfSeparatingElement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k M : Type) [Field k] [Field M] [Algebra k M], IsAlgClosed k → CharP k p →
    B.IsFunField k M → ∀ h : M, h ∉ Set.range (algebraMap k M) →
    ∃ (b : ℕ) (y : M), y ^ (p ^ b) = h ∧ Transcendental k y ∧
      Algebra.IsSeparable (IntermediateField.adjoin k {y}) M

def GrdNineDAdm {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
    (V : ValuationSubring L) : Prop :=
  (∀ c ∈ O, algebraMap k₁ L c ∈ V) ∧
    ∀ c ∈ O, O.valuation c = 1 → V.valuation (algebraMap k₁ L c) = 1

def GrdNineDGoodI {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
    (Y : Finset L) (β β' : k₁) : Prop :=
  ∀ V : ValuationSubring L, GrdNineDAdm O V → ∀ y ∈ Y, ∀ y' ∈ Y,
    ¬ (V.valuation (y - algebraMap k₁ L β) < 1 ∧ V.valuation (y' - algebraMap k₁ L β') < 1)

def GrdNineDGoodII {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
    (Y : Finset L) (β : k₁) : Prop :=
  ∀ W : ValuationSubring L, W.comap (algebraMap k₁ L) = O →
    (∃ y ∈ Y, y ∈ W ∧ ∀ c ∈ O, W.valuation (y - algebraMap k₁ L c) = 1) →
    ∀ y' ∈ Y, ¬ W.valuation (y' - algebraMap k₁ L β) < 1

def mobiusRatioProduct {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (Y : Finset L) (β β' : k₁) : L :=
  ∏ y ∈ Y, (y - algebraMap k₁ L β') / (y - algebraMap k₁ L β)

def MobiusConstantsExist : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z₀ : L),
    GrdSet (k₁ := k₁) p z₀ → ∀ Y : Finset L, (∀ y ∈ Y, y ∉ Set.range (algebraMap k₁ L)) →
    ∃ β β' : k₁, β ∈ O ∧ β' ∈ O ∧ GrdNineDGoodI O Y β β' ∧ GrdNineDGoodII O Y β

def MobiusProductTrichotomy : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁) (Y : Finset L)
    (β β' : k₁), (∀ y ∈ Y, y ≠ algebraMap k₁ L β ∧ y ≠ algebraMap k₁ L β') →
    GrdNineDGoodI O Y β β' → ∀ V : ValuationSubring L, GrdNineDAdm O V →
    ((∃ y ∈ Y, V.valuation (y - algebraMap k₁ L β) < 1) →
        mobiusRatioProduct Y β β' ≠ 0 ∧ V.valuation (mobiusRatioProduct Y β β')⁻¹ < 1) ∧
      ((¬ ∃ y ∈ Y, V.valuation (y - algebraMap k₁ L β) < 1) → mobiusRatioProduct Y β β' ∈ V) ∧
      ((∃ y ∈ Y, V.valuation (y - algebraMap k₁ L β') < 1) → V.valuation (mobiusRatioProduct Y β β') < 1)

def TranscendentalVanishesAtSomePlace : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (t : F), Transcendental K t →
    ∃ V : ValuationSubring F, (∀ c, algebraMap K F c ∈ V) ∧ V.valuation t < 1

def CompositeValuationWithValue : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L], IsAlgClosed k₁ →
    ∀ (O : ValuationSubring k₁) (W : ValuationSubring L), W.comap (algebraMap k₁ L) = O →
    ∀ y ∈ W, (∀ c ∈ O, W.valuation (y - algebraMap k₁ L c) = 1) → ∀ β ∈ O,
    ∃ R : ValuationSubring L, R ≤ W ∧ (∀ c ∈ O, algebraMap k₁ L c ∈ R) ∧
      R.valuation (y - algebraMap k₁ L β) < 1

def NonconstantReductionGaussValuation : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L], IsAlgClosed k₁ →
    ∀ (O : ValuationSubring k₁) (W : ValuationSubring L) (x : L), W.comap (algebraMap k₁ L) = O →
    x ∈ W → (∀ c ∈ O, W.valuation (x - algebraMap k₁ L c) = 1) → GrdGauss O x W

def IntegralOfMemValuationRings : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (t x : L),
    (∀ V : ValuationSubring L, (∀ c, algebraMap k₁ L c ∈ V) → t ∈ V → x ∈ V) →
    IsIntegral (Algebra.adjoin k₁ {t}) x

def ValueConstantOnClass : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁) (z : L)
    (ι : Type) (Wv : ι → ValuationSubring L) (Fb : ι → Type)
    [∀ i, Field (Fb i)] [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)]
    (res : ∀ i, Wv i →+* Fb i), GrdData O z Wv Fb res →
    ∀ P Q : GrdPt O Fb, GrdSame O z Wv Fb res P Q →
    ∀ (y : L) (β β' : k₁), β ∈ O → β' ∈ O → y ≠ algebraMap k₁ L β → y ≠ algebraMap k₁ L β' →
      (y - algebraMap k₁ L β)⁻¹ ∈ gaussIntegralClosure O z → (y - algebraMap k₁ L β')⁻¹ ∈ gaussIntegralClosureInv O z →
      GrdOneVal O Wv Fb res P Q y

end G
end PadicSections
