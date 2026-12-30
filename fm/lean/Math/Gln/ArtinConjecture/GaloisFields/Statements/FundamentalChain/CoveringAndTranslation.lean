import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.LabelFubiniReduction
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble

def LabelCoveringCompat : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X Y : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (p : Fin (Fintype.card Y.ι) ≃ Y.ι) (c e : ℝ)
  (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (ch' : (Fin (Fintype.card Y.ι) → Y.Z) →₀ ℤ)
  (L : X.Z → GL (Fin N) K) (L' : Y.Z → GL (Fin N) K),
  Y.Φ = X.Φ → HEq p o → X.Std → Y.Std → Pkg X o c ch L → Pkg Y p e ch' L' → Y.U ≤ X.U →
  ∀ (A : Type) [AddCommGroup A] (d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A), ArtinSoluble.Z.K.cob d = 0 →
    (∀ t, ¬ ArtinSoluble.L.Op.Spans t → d t = 0) →
    (∀ γ t a, ∀ v ∈ Y.U, d (t.map (γ * ·)) (iK K N γ * a * v) = d t a) →
    ArtinSoluble.L.Op.integ (labelSimplexChain Y L' ch') d =
      ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) fun t a => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U, if a⁻¹ * x.out ∈ X.U then d t x.out else 0

def LabelTranslationCompat : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X Y : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (p : Fin (Fintype.card Y.ι) ≃ Y.ι) (c e : ℝ)
  (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (ch' : (Fin (Fintype.card Y.ι) → Y.Z) →₀ ℤ)
  (L : X.Z → GL (Fin N) K) (L' : Y.Z → GL (Fin N) K) (b : FiniteAdelicGeneralLinear₂ K N),
  Y.Φ = X.Φ → HEq p o → X.Std → Y.Std → Pkg X o c ch L → Pkg Y p e ch' L' → (∀ u, u ∈ Y.U ↔ b⁻¹ * u * b ∈ X.U) →
  ∀ (A : Type) [AddCommGroup A] (d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A), ArtinSoluble.Z.K.cob d = 0 →
    (∀ t, ¬ ArtinSoluble.L.Op.Spans t → d t = 0) →
    (∀ γ t a, ∀ u ∈ X.U, d (t.map (γ * ·)) (iK K N γ * a * u) = d t a) →
    ArtinSoluble.L.Op.integ (labelSimplexChain Y L' ch') (fun t a => d t (a * b)) = ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) d

def FubiniLabelOfCoverTranslation : Prop := LabelCoveringCompat → LabelTranslationCompat → ShortestVectorLabellingExists → SmallFund → LabelledChainFubini


end ArtinGalois.LabelFubiniReduction
