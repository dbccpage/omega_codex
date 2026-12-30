import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical Real
noncomputable section
namespace ArtinGalois.HeckeEigenStandardLevel
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)
def HasEigenStd {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} (𝔣 : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N) : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E),
    (∀ σ, σ ∈ Φ ↔ e.symm (ComplexEmbedding.conjugate (e σ)) ∉ Φ) →
  ∃ ε : ℤˣ, ∀ (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ), (∀ σ i, 1 ≤ 𝒱.wt i + k σ ↔ σ ∈ Φ) → ∀ U, IsNeat U →
  (∀ u ∈ U, ∀ w : RamanujanSelberg.Pl K, cpt w u ∈ RamanujanSelberg.KO w N) →
  ∀ φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ, IsLocallyConstant φ → HasCompactSupport φ →
    (∀ u ∈ U, ∀ x, φ (x * u.val) = φ x ∧ φ (u.val * x) = φ x) → (∀ x, x.det = 0 → φ x = 0) →
  ∀ c β, IsAbsoluteCochain (complexTwistedRep e 𝒱 k) U (top K N) c → IsAbsoluteCochain (complexTwistedRep e 𝒱 k) U (top K N - 1) β → cob c = 0 →
    (∀ t, ¬ Spans (t.map Prod.snd) → c t = 0) → (∀ t, t.length = top K N → c t = theta e Φ 𝒱 k φ t + cob β t) → β [] = 0 →
  ∀ (f : Z.Form) η, ArtinGalois.Z.HasWeights₂ f K (fun σ i => 𝒱.wt i + k (e.symm σ)) → IsClass (IsComplexCochain (complexTwistedRep e 𝒱 k) U) (eulerAt K f) η →
  ∀ ξ : AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ, (∀ θ, IsComplexCochain (complexTwistedRep e 𝒱 k) U θ → ξ (cob θ) = 0) →
  ∃ (F : ℂ → ℂ) (r : ℝ), Differentiable ℂ F ∧
    (∀ s : ℂ, r < s.re → HasSum (fun d : DoubleCoset.Quotient (U : Set (FiniteAdelicGeneralLinear₂ K N)) U => (ArtinSoluble.L.Op.adet d.out : ℂ) ^ s * φ d.out.val *
      ξ fun t a => ∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) (_ : DoubleCoset.mk U U x.out = d), η t (a * x.out)) (F s)) ∧
    ξ (cap (𝔣 U) c η) = (ε : ℤ) * (2 * π * Complex.I) ^ low K N * (∏ σ ∈ Φ, 𝒱.fact (k σ) : ℕ) * F 0

def RightTrans : Prop := ConjStd → ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ)
  (𝔣 : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N), 0 < N → IsFund 𝔣 → HasEigenStd 𝔣 → HasEigen 𝔣

def EilenbergZilberShuffleLeibniz : Prop := ∃ ε₁ ε₂ : ℕ → ℕ → ℤˣ, ∀ (I I' A : Type) [AddCommGroup A] (β : List (I × I') → A), β [] = 0 →
  ∀ (s : List I) (t : List I'), s ≠ [] → t ≠ [] →
    ez (cob β) s t = (ε₁ s.length t.length : ℤ) • ∑ j ∈ Finset.range s.length, ((-1 : ℤ) ^ j) • ez β (s.eraseIdx j) t +
      (ε₂ s.length t.length : ℤ) • ∑ j ∈ Finset.range t.length, ((-1 : ℤ) ^ j) • ez β s (t.eraseIdx j)

def LabelPointComparison : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (L : X.Z → GL (Fin N) K), IsLabelling₂ X L →
  ∀ (n : ℕ) (z : X.SimplexChains n) (β : X.ValuedDifferentialForm n), X.Cycle true z → X.Closed0 false β →
    ((chainLabels X L z).sum fun x v => dRγ X β x.1 x.2 ⬝ᵥ v) = X.simplexChainIntegral β z

def DoubleCosetFinite : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)), IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N)) →
  IsCompact (U : Set (FiniteAdelicGeneralLinear₂ K N)) → ∀ d : DoubleCoset.Quotient (U : Set (FiniteAdelicGeneralLinear₂ K N)) U,
    Set.Finite {x : FiniteAdelicGeneralLinear₂ K N ⧸ U | DoubleCoset.mk U U x.out = d}

def CapFundamentalChainValue : Prop :=
  ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X₀ : Setup K N)
    (o₀ : Fin (Fintype.card X₀.ι) ≃ X₀.ι) (b₀ : X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit) (p₀ : X₀.ι ≃ Fin (X₀.q + X₀.q' + 1))
    (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E), ∃ ε : ℤˣ,
  ∀ (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι), Fix X X₀ → HEq o o₀ → X.Std →
  ∀ (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k X.U eq →
    X.q + X.q' + 1 = Fintype.card X.ι →
  ∀ 𝔣 : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N, IsFund 𝔣 → ∀ (c₀ : ℝ) ch L (ε₀ : ℤˣ), 0 < c₀ → c₀ < 1 / (2 * N) →
    X.IsFund o c₀ ch → (∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) → IsLabelling₂ X L → 𝔣 X.U = (ε₀ : ℤ) • labelSimplexChain X L ch →
  ∀ φ, X.IsTest φ → (∀ x, x.det = 0 → φ x = 0) →
  ∀ c β, IsAbsoluteCochain (complexTwistedRep e 𝒱 k) X.U (top K N) c → IsAbsoluteCochain (complexTwistedRep e 𝒱 k) X.U (top K N - 1) β → cob c = 0 →
    (∀ t, ¬ Spans (t.map Prod.snd) → c t = 0) → (∀ t, t.length = top K N → c t = theta e Φ 𝒱 k φ t + cob β t) →
    β [] = 0 →
  ∀ (η : AdelicCochain K N ℂ (E → 𝒱.d)) (ϑ : X.ValuedDifferentialForm X.q), X.Closed false ϑ → (∀ s, s.length ≠ X.q + 1 → η s = 0) →
    Exact (IsComplexCochain (complexTwistedRep e 𝒱 k) X.U) (fun s a j => η s a j - dRγ X ϑ s a (eq.symm j)) →
  ∀ ξ : AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ, (∀ θ, IsComplexCochain (complexTwistedRep e 𝒱 k) X.U θ → ξ (cob θ) = 0) →
  ∀ (D : Set X.Z) (η' : X.ValuedDifferentialForm X.q') (z' : X.SimplexChains X.q), X.IsStrictFundamentalDomain D → X.Closed true η' → X.PD' D η' z' →
    (∀ θ, IsComplexCochain (complexTwistedRep e 𝒱 k) X.U θ → cob θ = 0 → (∀ s, s.length ≠ X.q + 1 → θ s = 0) →
      ξ θ = (chainLabels X L z').sum fun x v => ∑ j, θ x.1 x.2 (eq j) * v j) →
    ξ (cap (𝔣 X.U) c η) = ((ε * ε₀ : ℤˣ) : ℤ) * X.ZetaIntegral D φ η' ϑ 0

def CapFundamentalChainValueOfLeibniz : Prop := EilenbergZilberShuffleLeibniz → LabelledCap → Comp → CapPoincareDuality → DualCycleIntegral → LinearConeReplacement → S1 → CapFundamentalChainValue

def HeckeTermsEqPairing : Prop :=
  ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
    (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
    (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k X.U eq → X.Std → ∀ L, IsLabelling₂ X L →
  ∀ φ, X.IsTest φ → ∀ (η : AdelicCochain K N ℂ (E → 𝒱.d)) (ϑ : X.ValuedDifferentialForm X.q), X.Closed false ϑ →
    Exact (IsComplexCochain (complexTwistedRep e 𝒱 k) X.U) (fun s a j => η s a j - dRγ X ϑ s a (eq.symm j)) →
  ∀ ξ : AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ, (∀ θ, IsComplexCochain (complexTwistedRep e 𝒱 k) X.U θ → ξ (cob θ) = 0) →
  ∀ (D : Set X.Z) (η' : X.ValuedDifferentialForm X.q') (z' : X.SimplexChains X.q), X.IsStrictFundamentalDomain D → X.Closed true η' → X.PD' D η' z' →
    (∀ θ, IsComplexCochain (complexTwistedRep e 𝒱 k) X.U θ → cob θ = 0 → (∀ s, s.length ≠ X.q + 1 → θ s = 0) →
      ξ θ = (chainLabels X L z').sum fun x v => ∑ j, θ x.1 x.2 (eq j) * v j) →
  ∀ d : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U,
    φ d.out.val * ξ (fun t a => ∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (_ : DoubleCoset.mk X.U X.U x.out = d), η t (a * x.out)) =
      X.pair D η' (X.conv φ d ϑ)

def HeckeTermsEqPairingOfComparison : Prop := LabelPointComparison → DoubleCosetFinite → S0 → HeckeTermsEqPairing

def StandardLevelEigenvalueReduction : Prop := CapFundamentalChainValue → HeckeTermsEqPairing → DeRhamCompactRepresentative → CyclesRepresentFunctionals → SetupEx → S0 → S1 → P4 → ArtinGalois.AutZ.ArchimedeanIntegralFormula →
  ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (𝔣 : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N),
    0 < N → IsFund 𝔣 → IsLabelledFundamentalChain 𝔣 → HasEigenStd 𝔣
def SplitJ : Prop := RightTrans → EilenbergZilberShuffleLeibniz → LabelPointComparison → DoubleCosetFinite → CapFundamentalChainValueOfLeibniz → HeckeTermsEqPairingOfComparison → StandardLevelEigenvalueReduction → ArtinGalois.FundamentalChainEigenclass.HasEigenJ
end ArtinGalois.HeckeEigenStandardLevel
