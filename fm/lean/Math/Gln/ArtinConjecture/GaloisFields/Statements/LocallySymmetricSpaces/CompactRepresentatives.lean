import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DeRhamOnLists
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.CompactRepresentativeBorel
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinSoluble

def dF {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m n : ℕ} (h : m + 1 = n) (β : X.ValuedDifferentialForm m) :
    X.ValuedDifferentialForm n := h ▸ fun x a => extDeriv (β · a) x

def BorelNear : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
  (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k X.U eq → X.Std → ∀ (f : ArtinSoluble.Z.Form) (η : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)),
    ArtinGalois.Z.HasWeights₂ f K (fun σ i => 𝒱.wt i + k (e.symm σ)) →
    ArtinSoluble.L.Op.IsClass (ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U) (ArtinSoluble.L.Op.eulerAt K f) η →
    ∀ w0 : X.ValuedDifferentialForm X.q, SClosed X false w0 →
      ArtinSoluble.L.Op.Exact (ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U) (fun s a j => η s a j - dRγ X w0 s a (eq.symm j)) →
      ∃ c : ℝ, 0 < c ∧
        ((∀ a, ∀ x ∈ X.cone, X.Short c (x, QuotientGroup.mk a) → w0 x a = 0) ∨
          ∃ (m : ℕ) (h : m + 1 = X.q) (β : X.ValuedDifferentialForm m), IsSmoothInvariantForm X false β ∧
            ∀ a, ∀ x ∈ X.cone, X.Short c (x, QuotientGroup.mk a) → w0 x a = dF X h β x a)

def DiffSInv : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (m n : ℕ) (h : m + 1 = n)
  (w : X.ValuedDifferentialForm n) (β : X.ValuedDifferentialForm m), SClosed X false w → IsSmoothInvariantForm X false β → SClosed X false (fun x a => w x a - dF X h β x a)

def CptOfFar : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (n : ℕ) (w : X.ValuedDifferentialForm n) (c : ℝ), X.Std → 0 < c → SClosed X false w →
    (∀ a, ∀ x ∈ X.cone, X.Short c (x, QuotientGroup.mk a) → w x a = 0) → X.Closed false w

def CompactRepJ : Prop := BorelNear → ArtinGalois.StraightSimplexDeRham.CompactRep
end ArtinGalois.CompactRepresentativeBorel
