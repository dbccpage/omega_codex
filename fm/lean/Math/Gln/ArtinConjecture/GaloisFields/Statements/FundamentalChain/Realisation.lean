import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.FineChainCapProduct
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.FundamentalChainRealization
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def Pkg (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
    (L : X.Z → GL (Fin N) K) : Prop :=
  0 < c ∧ c < 1 / (2 * N) ∧ X.IsFund o c ch ∧ (∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) ∧ IsLabelling₂ X L

def translateChain₂ (h : FiniteAdelicGeneralLinear₂ K N) (f : ArtinSoluble.L.Op.Chain K N) : ArtinSoluble.L.Op.Chain K N :=
  Finsupp.mapDomain (fun x => (x.1, x.2 * h)) f

def TopCard : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N),
  Fintype.card X.ι = ArtinSoluble.L.Op.top K N

def NeatLevelConjugateIntegral : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)), ArtinSoluble.L.Op.IsNeat U →
  ∃ (h : FiniteAdelicGeneralLinear₂ K N) (V : Subgroup (FiniteAdelicGeneralLinear₂ K N)), ArtinSoluble.L.Op.IsNeat V ∧ (∀ v ∈ V, ∀ w : RamanujanSelberg.Pl K, cpt w v ∈ RamanujanSelberg.KO w N) ∧
    ∀ u, u ∈ U ↔ h * u * h⁻¹ ∈ V

def ShortestVectorLabellingExists : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), X.Std → ∃ L, IsLabelling₂ X L

def SmallFund : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι), X.Std → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
    ∃ ch, X.IsFund o c ch ∧ ∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ

def PhiSwap : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₁ X₂ : Setup K N)
  (o₁ : Fin (Fintype.card X₁.ι) ≃ X₁.ι) (o₂ : Fin (Fintype.card X₂.ι) ≃ X₂.ι), ∃ ε : ℤˣ,
  ∀ (Y₁ Y₂ : Setup K N) (p₁ : Fin (Fintype.card Y₁.ι) ≃ Y₁.ι) (p₂ : Fin (Fintype.card Y₂.ι) ≃ Y₂.ι),
    Y₁.Φ = X₁.Φ → HEq p₁ o₁ → Y₂.Φ = X₂.Φ → HEq p₂ o₂ → Y₁.U = Y₂.U → Y₁.Std →
    ∀ c ch L, Pkg Y₁ p₁ c ch L → ∃ c' ch' L', Pkg Y₂ p₂ c' ch' L' ∧ labelSimplexChain Y₂ L' ch' = (ε : ℤ) • labelSimplexChain Y₁ L ch

def LabelledChainStokes : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (L : X.Z → GL (Fin N) K),
  X.Std → Pkg X o c ch L → ∀ (h : FiniteAdelicGeneralLinear₂ K N) (W : Subgroup (FiniteAdelicGeneralLinear₂ K N)), (∀ u, u ∈ W ↔ h * u * h⁻¹ ∈ X.U) →
  ∀ (A : Type) [AddCommGroup A] (cc : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A), (∀ t, ¬ ArtinSoluble.L.Op.Spans t → cc t = 0) →
    (∀ γ t a, ∀ u ∈ W, cc (t.map (γ * ·)) (iK K N γ * a * u) = cc t a) →
    ArtinSoluble.L.Op.integ (translateChain₂ h (labelSimplexChain X L ch)) (ArtinSoluble.Z.K.cob cc) = 0

def LabelledChainFubini : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X X' : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (o' : Fin (Fintype.card X'.ι) ≃ X'.ι) (c c' : ℝ)
  (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (ch' : (Fin (Fintype.card X'.ι) → X'.Z) →₀ ℤ)
  (L : X.Z → GL (Fin N) K) (L' : X'.Z → GL (Fin N) K),
  X'.Φ = X.Φ → HEq o' o → X.Std → X'.Std → Pkg X o c ch L → Pkg X' o' c' ch' L' →
  ∀ (h h' : FiniteAdelicGeneralLinear₂ K N) (W W' : Subgroup (FiniteAdelicGeneralLinear₂ K N)), (∀ u, u ∈ W ↔ h * u * h⁻¹ ∈ X.U) → (∀ u, u ∈ W' ↔ h' * u * h'⁻¹ ∈ X'.U) →
  ∀ (A : Type) [AddCommGroup A] (cc : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → A), ArtinSoluble.Z.K.cob cc = 0 →
    (∀ t, ¬ ArtinSoluble.L.Op.Spans t → cc t = 0) →
    (∀ γ t a a', ∀ u ∈ W, ∀ u' ∈ W', cc (t.map (γ * ·)) (iK K N γ * a * u) (iK K N γ * a' * u') = cc t a a') →
    (∃ C, IsCompact C ∧ ∀ t a a', cc t a a' ≠ 0 → a⁻¹ * a' ∈ C) →
    (ArtinSoluble.L.Op.integ (translateChain₂ h (labelSimplexChain X L ch)) fun t a => ∑ᶠ a' : FiniteAdelicGeneralLinear₂ K N ⧸ W', cc t a a'.out) =
      ArtinSoluble.L.Op.integ (translateChain₂ h' (labelSimplexChain X' L' ch')) fun t a' => ∑ᶠ a : FiniteAdelicGeneralLinear₂ K N ⧸ W, cc t a.out a'

def BoundarySimplexLabelsNotSpanning : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (c : ℝ) (L : X.Z → GL (Fin N) K)
  {m : ℕ} (τ : Fin m → X.Z) (g : GL (Fin N) K), X.Std → 0 < c → c < 1 / (2 * N) → IsLabelling₂ X L → (∀ i, (τ i).1 ∈ X.cone) →
  (∀ i j, (τ i).2 = (τ j).2) → ArtinGalois.SmallTriangulationOrientation.Small X τ → X.Bdc c (Finset.univ.image fun i => X.vertexAction₂ g (τ i)) →
  ¬ ArtinSoluble.L.Op.Spans (List.ofFn fun i => L (τ i))
def NeatLevelConjugateImplication : Prop := ArtinGalois.FundamentalChainEigenclass.ConjStd → NeatLevelConjugateIntegral
def StokesJ : Prop := BoundarySimplexLabelsNotSpanning → LabelledChainStokes
def SmallFundJ : Prop := ArtinGalois.SmallTriangulationOrientation.Geo → ArtinGalois.FineFundamentalChainCap.CombinatorialChainWithSupport → ArtinGalois.SmallTriangulationOrientation.OrientInv → ArtinGalois.FundamentalChainSplit.TruncCpt → ArtinGalois.FundamentalChainSplit.RelCycle →
  ArtinGalois.FundamentalChainSplit.Unfold → SmallFund
def FundRealJ : Prop := TopCard → NeatLevelConjugateIntegral → ShortestVectorLabellingExists → SmallFund → PhiSwap → LabelledChainStokes → LabelledChainFubini → ArtinGalois.FundamentalChainEigenclass.FundReal

end ArtinGalois.FundamentalChainRealization
