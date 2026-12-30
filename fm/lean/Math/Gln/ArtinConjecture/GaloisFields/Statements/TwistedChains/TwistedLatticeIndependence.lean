import Gln.ArtinConjecture.GaloisFields.Statements.TwistedChains.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.ChainIndependence.ShortRemainder
import Gln.ArtinConjecture.GaloisFields.Statements.ChainIndependence.Independence
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.TwistedCoverLabelling
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

def IndepT : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (b : FiniteAdelicGeneralLinear₂ K N) (c c' : ℝ) (ch ch' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
  (L L' : X.Z → GL (Fin N) K), X.Std → (∀ u ∈ X.U, ∀ w : RamanujanSelberg.Pl K, cpt w (b⁻¹ * u * b) ∈ RamanujanSelberg.KO w N) →
  IsTwistedLabelledChain X b o c ch L → IsTwistedLabelledChain X b o c' ch' L' →
  ∀ (A : Type) [AddCommGroup A] (d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A), ArtinSoluble.Z.K.cob d = 0 →
    (∀ t, ¬ ArtinSoluble.L.Op.Spans t → d t = 0) →
    (∀ γ t a, ∀ u ∈ X.U, d (t.map (γ * ·)) (iK K N γ * a * u) = d t a) →
    ArtinSoluble.L.Op.integ (labelSimplexChain X L' ch') d = ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) d

def FundExT : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (b : FiniteAdelicGeneralLinear₂ K N), X.Std →
  (∀ u ∈ X.U, ∀ w : RamanujanSelberg.Pl K, cpt w (b⁻¹ * u * b) ∈ RamanujanSelberg.KO w N) →
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ → ∃ ch L, IsTwistedLabelledChain X b o c ch L

def TwistedCoverLabelSmallConst : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X Y : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (p : Fin (Fintype.card Y.ι) ≃ Y.ι) (b : FiniteAdelicGeneralLinear₂ K N),
  Y.Φ = X.Φ → HEq p o → X.Std → Y.Std → (∀ u ∈ X.U, ∀ w : RamanujanSelberg.Pl K, cpt w (b⁻¹ * u * b) ∈ RamanujanSelberg.KO w N) →
  Y.U = X.U → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (c e : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
    (ch' : (Fin (Fintype.card Y.ι) → Y.Z) →₀ ℤ) (L : X.Z → GL (Fin N) K) (L' : Y.Z → GL (Fin N) K),
    c < c₀ → e < c₀ → IsTwistedLabelledChain X b o c ch L → Pkg Y p e ch' L' →
    ∀ (A : Type) [AddCommGroup A] (d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A), ArtinSoluble.Z.K.cob d = 0 →
      (∀ t, ¬ ArtinSoluble.L.Op.Spans t → d t = 0) →
      (∀ γ t a, ∀ u ∈ X.U, d (t.map (γ * ·)) (iK K N γ * a * u) = d t a) →
      ArtinSoluble.L.Op.integ (labelSimplexChain Y L' ch') d = ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) d

def TwistedCoverLabelOfIndependence : Prop := ArtinGalois.OneLevelIndependence.Indep → ArtinGalois.FundamentalChainRealization.SmallFund → ArtinGalois.FundamentalChainRealization.ShortestVectorLabellingExists → IndepT → FundExT → TwistedCoverLabelSmallConst →
  ArtinGalois.TwistedCoverLabel.TwistedLabellingIndependence

def TwistedCoverLabelOfFactorFour : Prop := ArtinGalois.FactorFourHomologousChains.HomChgZ4 → ArtinGalois.FundamentalChainRealization.SmallFund → TwistedCoverLabelSmallConst → ArtinGalois.TwistedCoverLabel.TwistedLabellingIndependence
end ArtinGalois.TwistedCoverLabelling
