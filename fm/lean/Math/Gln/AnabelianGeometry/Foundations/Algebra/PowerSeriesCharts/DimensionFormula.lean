import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

open IsLocalRing Finset
open Classical

def PowerSeriesDimensionFormulaAt (Λ σ : Type) [CommRing Λ] [Fintype σ] (δ : ℕ) : Prop :=
  IsNoetherianRing (MvPowerSeries σ Λ) ∧ ∀ P : Ideal (MvPowerSeries σ Λ), P.IsPrime →
    ((P.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (MvPowerSeries σ Λ ⧸ P) =
      ((Fintype.card σ + δ : ℕ) : WithBot ℕ∞)

def PowerSeriesDimensionFormula : Prop :=
  (∀ (Λ : Type) [Field Λ] (σ : Type) [Fintype σ], PowerSeriesDimensionFormulaAt Λ σ 0) ∧
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ],
      IsAdicComplete (maximalIdeal Λ) Λ → ∀ (σ : Type) [Fintype σ], PowerSeriesDimensionFormulaAt Λ σ 1

def PowerSeriesPrimePairDimension : Prop :=
  ∀ (k : Type) [Field k] (σ : Type) [Fintype σ] (P Q : Ideal (MvPowerSeries σ k)),
    P.IsPrime → Q.IsPrime →
      ringKrullDim (MvPowerSeries σ k ⧸ P) + ringKrullDim (MvPowerSeries σ k ⧸ Q) ≤
        ringKrullDim (MvPowerSeries σ k ⧸ (P ⊔ Q)) + ((Fintype.card σ : ℕ) : WithBot ℕ∞)

def PowerSeriesPrimeDimensionInfiniteField : Prop :=
  ∀ (k : Type) [Field k] [Infinite k] (σ : Type) [Fintype σ] (P : Ideal (MvPowerSeries σ k))
    (e : ℕ), P.IsPrime → ringKrullDim (MvPowerSeries σ k ⧸ P) = ((e + 1 : ℕ) : WithBot ℕ∞) →
      ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (_ : Algebra k V)
        (φ : MvPowerSeries σ k →ₐ[k] V) (ϖ : V) (β : σ → V),
        RingHom.ker φ = P ∧ ϖ ≠ 0 ∧ ϖ ∈ maximalIdeal V ∧
          (∀ i, φ (MvPowerSeries.X i) = ϖ * β i) ∧
          ∃ T : Finset σ, #T = e ∧ AlgebraicIndependent k fun i : T => residue V (β i)

def PowerSeriesSystemPrimeLemma : Prop :=
  ∀ (k : Type) [Field k] (σ : Type) [Fintype σ] (c : ℕ) (f : Fin c → MvPowerSeries σ k)
    (w : Fin c → σ) (P : Ideal (MvPowerSeries σ k)), P.IsPrime → (∀ i, f i ∈ P) →
      (Matrix.of fun i j => MvPowerSeries.pderiv (R := k) (w j) (f i)).det ∉ P →
      ∃ Q : Ideal (MvPowerSeries σ k), Q.IsPrime ∧ Q.height = c ∧
        ∀ g, g ∈ Q ↔ ∃ u ∉ P, u * g ∈ Ideal.span (Set.range f)

def PolynomialToSumPowerSeries (Λ σ τ : Type) [CommRing Λ] (t : τ → Λ) :
    MvPolynomial τ (MvPowerSeries σ Λ) →+* MvPowerSeries (σ ⊕ τ) Λ :=
  letI : Filter.TendstoCofinite (Sum.inl : σ → σ ⊕ τ) :=
    Filter.tendstoCofinite_of_injective Sum.inl_injective
  MvPolynomial.eval₂Hom (MvPowerSeries.rename (R := Λ) (Sum.inl : σ → σ ⊕ τ)).toRingHom
    fun j => MvPowerSeries.C (t j) + MvPowerSeries.X (Sum.inr j)

def PowerSeriesFlatnessAt (Λ σ τ : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype σ] [Fintype τ] : Prop :=
  ∀ t : τ → Λ, (PolynomialToSumPowerSeries Λ σ τ t).Flat ∧
    ∀ J : Ideal (MvPolynomial τ (MvPowerSeries σ Λ)), J.IsPrime →
      J ≤ (maximalIdeal (MvPowerSeries (σ ⊕ τ) Λ)).comap (PolynomialToSumPowerSeries Λ σ τ t) →
      ringKrullDim (MvPowerSeries σ Λ ⧸ J.comap MvPolynomial.C) ≤
        ringKrullDim (MvPowerSeries (σ ⊕ τ) Λ ⧸ J.map (PolynomialToSumPowerSeries Λ σ τ t))

def PowerSeriesFlatness₂ : Prop :=
  (∀ (Λ : Type) [Field Λ] (σ τ : Type) [Fintype σ] [Fintype τ], PowerSeriesFlatnessAt Λ σ τ) ∧
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ],
      IsAdicComplete (maximalIdeal Λ) Λ → ∀ (σ τ : Type) [Fintype σ] [Fintype τ], PowerSeriesFlatnessAt Λ σ τ

end MarkedProTwoPresentation
end G
end PadicSections
