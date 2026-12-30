import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.CompactRepresentatives
set_option autoImplicit false
open NumberField Matrix Filter Topology
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.BorelNearCutoff
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.CompactRepresentativeBorel ArtinSoluble
def SR {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (c : ℝ) (a : FiniteAdelicGeneralLinear₂ K N) : Set X.H :=
  {x | x ∈ X.cone ∧ X.Short c (x, QuotientGroup.mk a)}

structure SInvNear {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (c : ℝ) {n : ℕ} (η : X.ValuedDifferentialForm n) : Prop where
  smooth : ∀ a, ContDiffOn ℝ ∞ (η · a) (SR X c a)
  eqv : ∀ g, ∀ x ∈ X.cone, ∀ a v, η (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = X.ρ false g *ᵥ η x a v
  lev : ∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, η x (a * u) = η x a
  scale : ∀ r : ℝ, 0 < r → ∀ x ∈ X.cone, ∀ a v, η (r • x) a (r • v) = η x a v
  basic : ∀ x ∈ X.cone, ∀ a v i, v i = x → η x a v = 0

def BoundaryExact2 : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
  (eq : X.δ ≃ (E → 𝒱.d)), 2 ≤ N → Match X e Φ 𝒱 k X.U eq → X.Std → ∀ (f : ArtinSoluble.Z.Form) (η : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)),
    ArtinGalois.Z.HasWeights₂ f K (fun σ i => 𝒱.wt i + k (e.symm σ)) →
    ArtinSoluble.L.Op.IsClass (ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U) (ArtinSoluble.L.Op.eulerAt K f) η →
    ∀ w0 : X.ValuedDifferentialForm X.q, SClosed X false w0 →
      ArtinSoluble.L.Op.Exact (ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U) (fun s a j => η s a j - dRγ X w0 s a (eq.symm j)) →
      ∃ c : ℝ, 0 < c ∧ ∃ (m : ℕ) (h : m + 1 = X.q) (β : X.ValuedDifferentialForm m), SInvNear X c β ∧
        ∀ a, ∀ x ∈ X.cone, X.Short c (x, QuotientGroup.mk a) → w0 x a = dF X h β x a

def CutFun : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (c : ℝ), X.Std → 0 < c →
  ∃ c' : ℝ, 0 < c' ∧ ∃ χ : X.H → FiniteAdelicGeneralLinear₂ K N → ℝ, (∀ a, ContDiffOn ℝ ∞ (χ · a) X.cone) ∧
    (∀ g, ∀ x ∈ X.cone, ∀ a, χ (X.act g x) (iK K N g * a) = χ x a) ∧
    (∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, χ x (a * u) = χ x a) ∧
    (∀ r : ℝ, 0 < r → ∀ x ∈ X.cone, ∀ a, χ (r • x) a = χ x a) ∧
    (∀ a, ∀ x ∈ X.cone, (∀ᶠ y in 𝓝 x, y ∈ SR X c a) ∨ (∀ᶠ y in 𝓝 x, χ y a = 0)) ∧
    (∀ a, ∀ x ∈ X.cone, X.Short c' (x, QuotientGroup.mk a) → ∀ᶠ y in 𝓝 x, χ y a = 1)
def BorelJ : Prop := BoundaryExact2 → CutFun → ArtinGalois.CompactRepresentativeBorel.BorelNear
end ArtinGalois.BorelNearCutoff
