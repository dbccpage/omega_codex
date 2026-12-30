import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.CoveringAndTranslation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.OneLevelIndependence
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble
def Indep : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c c' : ℝ) (ch ch' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
  (L L' : X.Z → GL (Fin N) K), X.Std → Pkg X o c ch L → Pkg X o c' ch' L' →
  ∀ (A : Type) [AddCommGroup A] (d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A), ArtinSoluble.Z.K.cob d = 0 →
    (∀ t, ¬ ArtinSoluble.L.Op.Spans t → d t = 0) →
    (∀ γ t a, ∀ v ∈ X.U, d (t.map (γ * ·)) (iK K N γ * a * v) = d t a) →
    ArtinSoluble.L.Op.integ (labelSimplexChain X L' ch') d = ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) d
end ArtinGalois.OneLevelIndependence
