import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.PoincareDualCycles
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinSoluble.Z.K (cob)
def pr {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {E : Type} [Fintype E] [DecidableEq E]
    {𝒱 : ArtinSoluble.L.Loc.Weight N} (eq : X.δ ≃ (E → 𝒱.d)) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (w : VCh X) : ℂ :=
  w.sum fun x v => ∑ j, θ x.1 x.2 (eq j) * v j

def IsListCycle {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {E : Type} [Fintype E] [DecidableEq E]
    (e : E ≃ (K →+* ℂ)) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) (eq : X.δ ≃ (E → 𝒱.d)) (w : VCh X) : Prop :=
  ∀ θ, ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U θ → pr X eq (Z.K.cob θ) w = 0

def ListRep : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
  (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k X.U eq → X.Std →
  ∀ ξ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ, (∀ θ, ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U θ → ξ (Z.K.cob θ) = 0) →
    ∃ w : VCh X, IsListCycle X e 𝒱 k eq w ∧ ∀ θ, ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U θ → Z.K.cob θ = 0 →
      (∀ s, s.length ≠ X.q + 1 → θ s = 0) → ξ θ = pr X eq θ w

def LabelCycleComparison : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
  (eq : X.δ ≃ (E → 𝒱.d)) (L : X.Z → GL (Fin N) K), Match X e Φ 𝒱 k X.U eq → X.Std → IsLabelling₂ X L →
  ∀ w : VCh X, IsListCycle X e 𝒱 k eq w → ∃ z' : X.SimplexChains X.q, X.Cycle true z' ∧
    ∀ θ, ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U θ → Z.K.cob θ = 0 → (∀ s, s.length ≠ X.q + 1 → θ s = 0) →
      pr X eq θ (chainLabels X L z') = pr X eq θ w

def CyclePoincareDuality : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∀ D : Set X.Z, X.IsStrictFundamentalDomain D → ∀ z' : X.SimplexChains X.q, X.Cycle true z' →
    ∃ η' : X.ValuedDifferentialForm X.q', X.Closed true η' ∧ X.PD' D η' z'

def FinDimH : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
  (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k X.U eq → X.Std →
  ∃ (m : ℕ) (b : Fin m → ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)), ∀ θ, ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U θ →
    cob θ = 0 → (∀ s, s.length ≠ X.q + 1 → θ s = 0) →
      ∃ (c : Fin m → ℂ) (β : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)), ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U β ∧
        θ = ∑ i, c i • b i + cob β
def PoincareDualOfCycleDuality : Prop := FinDimH → CyclePoincareDuality → ArtinGalois.FundamentalChainEigenclass.CyclesRepresentFunctionals
end ArtinGalois.PoincareDualCycles
