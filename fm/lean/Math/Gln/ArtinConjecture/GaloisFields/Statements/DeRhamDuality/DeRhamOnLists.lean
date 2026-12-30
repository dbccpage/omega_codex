import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.StraightSimplexDeRham
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

structure IsSmoothInvariantForm (X : Setup K N) (dual : Bool) {n : ℕ} (η : X.ValuedDifferentialForm n) : Prop where
  smooth : ∀ a, ContDiffOn ℝ ∞ (η · a) X.cone
  eqv : ∀ g, ∀ x ∈ X.cone, ∀ a v, η (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = X.ρ dual g *ᵥ η x a v
  lev : ∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, η x (a * u) = η x a
  scale : ∀ r : ℝ, 0 < r → ∀ x ∈ X.cone, ∀ a v, η (r • x) a (r • v) = η x a v
  basic : ∀ x ∈ X.cone, ∀ a v i, v i = x → η x a v = 0

structure SClosed (X : Setup K N) (dual : Bool) {n : ℕ} (η : X.ValuedDifferentialForm n) : Prop extends IsSmoothInvariantForm X dual η where
  closed : ∀ a, ∀ x ∈ X.cone, extDeriv (η · a) x = 0

def AreCohomologousForms (X : Setup K N) (dual : Bool) {n : ℕ} (w₁ w₂ : X.ValuedDifferentialForm n) : Prop :=
  (∀ a, ∀ x ∈ X.cone, w₁ x a = w₂ x a) ∨ ∃ (m : ℕ) (h : m + 1 = n) (β : X.ValuedDifferentialForm m), IsSmoothInvariantForm X dual β ∧
    ∀ a, ∀ x ∈ X.cone, ∀ v : Fin n → X.H, w₁ x a v - w₂ x a v = extDeriv (β · a) x (fun i => v (Fin.cast h i))


def DeRhamStraightSimplices : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
  (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k X.U eq → X.Std → ∀ η : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d),
    ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U η → Z.K.cob η = 0 → (∀ s, s.length ≠ X.q + 1 → η s = 0) →
    ∃ w0 : X.ValuedDifferentialForm X.q, SClosed X false w0 ∧
      ArtinSoluble.L.Op.Exact (ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U) (fun s a j => η s a j - dRγ X w0 s a (eq.symm j))

def StokesList : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
  (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k X.U eq → X.Std → ∀ w₁ w₂ : X.ValuedDifferentialForm X.q,
    SClosed X false w₁ → SClosed X false w₂ → AreCohomologousForms X false w₁ w₂ →
    ArtinSoluble.L.Op.Exact (ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U)
      (fun s a j => dRγ X w₁ s a (eq.symm j) - dRγ X w₂ s a (eq.symm j))

def CompactRep : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
  (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k X.U eq → X.Std → ∀ (f : ArtinSoluble.Z.Form) (η : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)),
    ArtinGalois.Z.HasWeights₂ f K (fun σ i => 𝒱.wt i + k (e.symm σ)) →
    ArtinSoluble.L.Op.IsClass (ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U) (ArtinSoluble.L.Op.eulerAt K f) η →
    ∀ w0 : X.ValuedDifferentialForm X.q, SClosed X false w0 →
      ArtinSoluble.L.Op.Exact (ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U) (fun s a j => η s a j - dRγ X w0 s a (eq.symm j)) →
      ∃ ηf : X.ValuedDifferentialForm X.q, X.Closed false ηf ∧ AreCohomologousForms X false w0 ηf
def DeRhamCompactRepOfStokes : Prop := DeRhamStraightSimplices → StokesList → CompactRep → ArtinGalois.FundamentalChainEigenclass.DeRhamCompactRepresentative
end ArtinGalois.StraightSimplexDeRham
