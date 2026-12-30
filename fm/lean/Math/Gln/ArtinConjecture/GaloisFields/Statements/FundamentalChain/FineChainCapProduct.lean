import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.FineFundamentalChainCap
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
def LabelledCapFine : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (hm : X.q + X.q' + 1 = Fintype.card X.ι) (c : ℝ) ch L (ϑ : X.ValuedDifferentialForm X.q) (c₁ : ℝ)
  (ch' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) → X.IsFund o c ch → (∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) → IsLabelling₂ X L →
  X.Closed false ϑ → 0 < c₁ → c₁ ≤ c → X.IsFund o c₁ ch' → (∀ σ ∈ ch'.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  (∀ x ∈ X.cone, ∀ a, X.Short c₁ (x, QuotientGroup.mk a) → ϑ x a = 0) →
  ∃ w b : VCh X, (∀ x ∈ b.support, ¬ ArtinSoluble.L.Op.Spans x.1) ∧ ∀ F, Inv X F →
    evV X F (capV X (labelSimplexChain X L ch) X.q (dRγ X ϑ)) = evV X F (chainLabels X L (X.cap hm ch' (X.straightSimplexDeRhamMap ϑ))) + evV X F (bdV X w) +
      evV X F b
def FineFund : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (ϑ : X.ValuedDifferentialForm X.q), X.Std → X.Closed false ϑ → ∀ c : ℝ, 0 < c →
  ∃ (c₁ : ℝ) (ch' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ), 0 < c₁ ∧ c₁ ≤ c ∧ X.IsFund o c₁ ch' ∧
    (∀ σ ∈ ch'.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) ∧ ∀ x ∈ X.cone, ∀ a, X.Short c₁ (x, QuotientGroup.mk a) → ϑ x a = 0
def LabelledCapOfFine : Prop := FineFund → LabelledCapFine → ArtinGalois.FundamentalChainEigenclass.LabelledCap
def CombinatorialChainWithSupport : Prop := ArtinGalois.SmallTriangulationOrientation.OrientInv → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (T : Set (Fin (Fintype.card X.ι) → X.Z))
    (R : Finset (Fin (Fintype.card X.ι) → X.Z)), X.Std → 0 < c → ArtinGalois.SmallTriangulationOrientation.TriData X o c T R →
    ∃ ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ, ch.support ⊆ R ∧ ArtinGalois.FundamentalChainSplit.Supp X ch ∧ ArtinGalois.FundamentalChainSplit.FaceCancel X c ch ∧
      ArtinGalois.FundamentalChainSplit.Cov X o c ch
def FineFundJ : Prop := ArtinGalois.SmallTriangulationOrientation.Geo → CombinatorialChainWithSupport → ArtinGalois.SmallTriangulationOrientation.OrientInv → ArtinGalois.FundamentalChainSplit.TruncCpt → ArtinGalois.FundamentalChainSplit.RelCycle → ArtinGalois.FundamentalChainSplit.Unfold →
  FineFund
end ArtinGalois.FineFundamentalChainCap
