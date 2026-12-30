import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AutomorphicDefs
import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.StraightSimplexDeRhamMap
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ValueAtZero
import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.TruncationTriangulation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.FundamentalChainEigenclass
open ArtinGalois.Z ArtinSoluble
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def ptγ (X : Setup K N) (γ : GL (Fin N) K) : X.H := fun σ => un (γ.val.map σ.1 * (γ.val.map σ.1)ᴴ)
abbrev VCh (X : Setup K N) : Type := List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N →₀ (X.δ → ℂ)
def bdV (X : Setup K N) (z : VCh X) : VCh X :=
  z.sum fun x v => ∑ k ∈ Finset.range x.1.length, Finsupp.single (x.1.eraseIdx k, x.2) (((-1 : ℂ) ^ k) • v)
def dRγ (X : Setup K N) {n : ℕ} (η : X.ValuedDifferentialForm n) : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → X.δ → ℂ := fun s a =>
  if h : s.length = n + 1 then X.straightSimplexDeRhamMap η a (fun i => ptγ X (s.get ⟨i.val, by have := i.isLt; omega⟩)) else 0
def capV (X : Setup K N) (f : ArtinSoluble.L.Op.Chain K N) (n : ℕ) (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → X.δ → ℂ) : VCh X :=
  f.sum fun x k => Finsupp.single (x.1.drop n, x.2) ((k : ℂ) • F (x.1.take (n + 1)) x.2)
def evV (X : Setup K N) (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) (z : VCh X) : ℂ :=
  z.sum fun x v => F x.1 x.2 v
def Inv (X : Setup K N) (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  (∀ γ s a, F (s.map (γ * ·)) (iK K N γ * a) = F s a ∘ₗ (X.ρ true γ)ᵀ.mulVecLin) ∧ ∀ u ∈ X.U, ∀ s a, F s (a * u) = F s a
def col (γ : GL (Fin N) K) (i₀ : Fin N) : Fin N → K := fun i => γ.val i i₀
def IsLabelling₂ (X : Setup K N) (L : X.Z → GL (Fin N) K) : Prop :=
  (∀ g z, z.1 ∈ X.cone → L (X.vertexAction₂ g z) = g * L z) ∧ ∀ z, z.1 ∈ X.cone → col (L z) ⟨0, X.pos⟩ ≠ 0 ∧
    Setup.InLat z.2.out (col (L z) ⟨0, X.pos⟩) ∧
    ∀ v : Fin N → K, v ≠ 0 → Setup.InLat z.2.out v → X.scaleFreeLength z (col (L z) ⟨0, X.pos⟩) ≤ X.scaleFreeLength z v
def labelSimplexChain (X : Setup K N) (L : X.Z → GL (Fin N) K) {d : ℕ} (ch : (Fin d → X.Z) →₀ ℤ) : ArtinSoluble.L.Op.Chain K N :=
  ch.sum fun σ n => Finsupp.single (List.ofFn fun i => L (σ i), (X.tag σ).out) n
def chainLabels (X : Setup K N) (L : X.Z → GL (Fin N) K) {m : ℕ} (z : X.SimplexChains m) : VCh X :=
  z.sum fun c v => Finsupp.single (List.ofFn fun i => L (c.2 i, (QuotientGroup.mk c.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)), c.1) v
def IsLabelledFundamentalChain {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} (𝔣 : Subgroup (FiniteAdelicGeneralLinear₂ K N) → ArtinSoluble.L.Op.Chain K N) : Prop :=
  ∀ (X₀ : Setup K N) (o₀ : Fin (Fintype.card X₀.ι) ≃ X₀.ι), ∃ ε : ℤˣ, ∀ (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι),
    X.Φ = X₀.Φ → HEq o o₀ → X.Std → ∃ (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (L : X.Z → GL (Fin N) K),
      0 < c ∧ c < 1 / (2 * N) ∧ X.IsFund o c ch ∧ (∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) ∧ IsLabelling₂ X L ∧
      𝔣 X.U = (ε : ℤ) • labelSimplexChain X L ch
def FundReal : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ), 0 < N →
  ∃ 𝔣 : Subgroup (FiniteAdelicGeneralLinear₂ K N) → ArtinSoluble.L.Op.Chain K N, ArtinSoluble.L.Op.IsFund 𝔣 ∧ IsLabelledFundamentalChain 𝔣
def LabelledCap : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (hm : X.q + X.q' + 1 = Fintype.card X.ι) (c : ℝ) ch L (ϑ : X.ValuedDifferentialForm X.q),
  X.Std → 0 < c → c < 1 / (2 * N) → X.IsFund o c ch → (∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) → IsLabelling₂ X L →
  X.Closed false ϑ →
  ∃ (c₁ : ℝ) (ch' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (w b : VCh X), 0 < c₁ ∧ c₁ ≤ c ∧ X.IsFund o c₁ ch' ∧
    (∀ σ ∈ ch'.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) ∧ (∀ x ∈ X.cone, ∀ a, X.Short c₁ (x, QuotientGroup.mk a) → ϑ x a = 0) ∧
    (∀ x ∈ b.support, ¬ ArtinSoluble.L.Op.Spans x.1) ∧ ∀ F, Inv X F →
      evV X F (capV X (labelSimplexChain X L ch) X.q (dRγ X ϑ)) = evV X F (chainLabels X L (X.cap hm ch' (X.straightSimplexDeRhamMap ϑ))) + evV X F (bdV X w) +
        evV X F b
def Match (X : Setup K N) {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N)
    (k : E → ℤ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (eq : X.δ ≃ (E → 𝒱.d)) : Prop :=
  X.U = U ∧ (∀ σ, e σ ∈ X.Φ ↔ σ ∈ Φ) ∧ (∀ σ i, X.k (e σ) i = 𝒱.wt i + k σ) ∧
    X.q = (N.choose 2) * (Module.finrank ℚ K / 2) ∧
    ∀ g a b, X.ρ false g a b = ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k g⁻¹ (eq b) (eq a)
def DeRhamCompactRepresentative : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) eq,
  Match X e Φ 𝒱 k X.U eq → X.Std → ∀ (f : ArtinSoluble.Z.Form) (η : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)),
    ArtinGalois.Z.HasWeights₂ f K (fun σ i => 𝒱.wt i + k (e.symm σ)) →
    ArtinSoluble.L.Op.IsClass (ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U) (ArtinSoluble.L.Op.eulerAt K f) η →
    ∃ ηf : X.ValuedDifferentialForm X.q, X.Closed false ηf ∧
      ArtinSoluble.L.Op.Exact (ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U) (fun s a j => η s a j - dRγ X ηf s a (eq.symm j))
def CyclesRepresentFunctionals : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) eq
  (L : X.Z → GL (Fin N) K), Match X e Φ 𝒱 k X.U eq → X.Std → IsLabelling₂ X L → ∀ (D : Set X.Z), X.IsStrictFundamentalDomain D →
  ∀ ξ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ, (∀ θ, ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U θ → ξ (Z.K.cob θ) = 0) →
    ∃ (η' : X.ValuedDifferentialForm X.q') (z' : X.SimplexChains X.q), X.Closed true η' ∧ X.PD' D η' z' ∧
      ∀ θ, ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U θ → Z.K.cob θ = 0 →
        (∀ s, s.length ≠ X.q + 1 → θ s = 0) → ξ θ = (chainLabels X L z').sum fun x v => ∑ j, θ x.1 x.2 (eq j) * v j
def kernelShuffleProductValue (X : Setup K N) {E : Type} [Fintype E] {𝒱 : ArtinSoluble.L.Loc.Weight N} (eq : X.δ ≃ (E → 𝒱.d))
    (c : ArtinSoluble.L.Op.Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d)) (z' z : VCh X) : ℂ :=
  z'.sum fun x' v' => z.sum fun x v => ∑ i, ∑ j, v (eq.symm i) * ArtinSoluble.L.Op.ez c x'.1 x.1 x'.2 x.2 i j * v' (eq.symm j)
def Comp : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X₀ : Setup K N)
  (o₀ : X₀.ι ≃ Fin (X₀.q + X₀.q' + 1)) (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E),
  ∃ ε : ℤˣ, ∀ (X : Setup K N) (o : X.ι ≃ Fin (X.q + X.q' + 1)), Fix X X₀ → HEq o o₀ →
  ∀ (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) eq
    (L : X.Z → GL (Fin N) K) P (φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ), Match X e Φ 𝒱 k X.U eq → X.Std →
    IsLabelling₂ X L → X.IsPol P → X.IsTest φ → (∀ x, x.det = 0 → φ x = 0) → ∀ (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q'), X.Cycle true z' → X.Cycle false z →
      kernelShuffleProductValue X eq (ArtinSoluble.L.Op.theta e Φ 𝒱 k φ) (chainLabels X L z') (chainLabels X L z) = ((ε : ℤ) : ℂ) * X.shuffleCocycle o P φ z' z
def ConjStd : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)), IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N)) →
  IsCompact (U : Set (FiniteAdelicGeneralLinear₂ K N)) → ∃ a : FiniteAdelicGeneralLinear₂ K N, ∀ u ∈ U, ∀ w : RamanujanSelberg.Pl K, cpt w (a⁻¹ * u * a) ∈ RamanujanSelberg.KO w N
def SetupEx : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ), 0 < N →
  ∀ (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E),
  (∀ σ, σ ∈ Φ ↔ e.symm (NumberField.ComplexEmbedding.conjugate (e σ)) ∉ Φ) →
  ∀ (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ), (∀ σ i, 1 ≤ 𝒱.wt i + k σ ↔ σ ∈ Φ) →
  ∀ U : Subgroup (FiniteAdelicGeneralLinear₂ K N), ArtinSoluble.L.Op.IsNeat U → (∀ u ∈ U, ∀ w : RamanujanSelberg.Pl K, cpt w u ∈ RamanujanSelberg.KO w N) →
    ∃ (X : Setup K N) (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k U eq ∧ X.q' + X.q + 1 = Fintype.card X.ι
def HasEigenJ : Prop := LabelledCap → Comp → DeRhamCompactRepresentative → CyclesRepresentFunctionals → CapPoincareDuality → ConjStd → SetupEx → S0 → DualCycleIntegral → LinearConeReplacement → S1 → P4 → AutZ.ArchimedeanIntegralFormula →
  ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (𝔣 : Subgroup (FiniteAdelicGeneralLinear₂ K N) → ArtinSoluble.L.Op.Chain K N),
    0 < N → ArtinSoluble.L.Op.IsFund 𝔣 → IsLabelledFundamentalChain 𝔣 → ArtinSoluble.L.Op.HasEigen 𝔣
def FundEigenJ : Prop := FundReal → HasEigenJ → LabelledCap → Comp → DeRhamCompactRepresentative → CyclesRepresentFunctionals → CapPoincareDuality → ConjStd → SetupEx → S0 → DualCycleIntegral → LinearConeReplacement → S1 → P4 →
  AutZ.ArchimedeanIntegralFormula → ArtinSoluble.L.Op.FundEigen
end ArtinGalois.FundamentalChainEigenclass
