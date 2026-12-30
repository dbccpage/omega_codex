import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.FineChainCapProduct
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.LabelledCapChange
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble

def LabelledCapsHomologous : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) ch L (ϑ : X.ValuedDifferentialForm X.q) (c₁ : ℝ)
  (ch' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) → X.IsFund o c ch → (∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) → IsLabelling₂ X L →
  X.Closed false ϑ → 0 < c₁ → c₁ ≤ c → X.IsFund o c₁ ch' → (∀ σ ∈ ch'.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  ∃ w b : VCh X, (∀ x ∈ b.support, ¬ ArtinSoluble.L.Op.Spans x.1) ∧ ∀ F, Inv X F →
    evV X F (capV X (labelSimplexChain X L ch) X.q (dRγ X ϑ)) = evV X F (capV X (labelSimplexChain X L ch') X.q (dRγ X ϑ)) +
      evV X F (bdV X w) + evV X F b

def CapOne : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (hm : X.q + X.q' + 1 = Fintype.card X.ι) (c : ℝ) ch L (ϑ : X.ValuedDifferentialForm X.q),
  X.Std → 0 < c → c < 1 / (2 * N) → X.IsFund o c ch → (∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) → IsLabelling₂ X L →
  X.Closed false ϑ →
  ∃ w b : VCh X, (∀ x ∈ b.support, ¬ ArtinSoluble.L.Op.Spans x.1) ∧ ∀ F, Inv X F →
    evV X F (capV X (labelSimplexChain X L ch) X.q (dRγ X ϑ)) = evV X F (chainLabels X L (X.cap hm ch (X.straightSimplexDeRhamMap ϑ))) +
      evV X F (bdV X w) + evV X F b

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

end


def HadamardShortLatticeVectorsSubspace : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (z : X.Z) (d : ℕ) (v : Fin d → Fin N → K), X.Std → z.1 ∈ X.cone → (∀ i, Setup.InLat z.2.out (v i)) →
  (∀ i, X.scaleFreeLength z (v i) < 1) → ∃ x : Fin N → K, x ≠ 0 ∧ ∀ i, x ⬝ᵥ v i = 0
def LabelledCapFineOfHadamard : Prop := LabelledCapsHomologous → HadamardShortLatticeVectorsSubspace → ArtinGalois.FineFundamentalChainCap.LabelledCapFine
end ArtinGalois.LabelledCapChange
