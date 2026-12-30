import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.PointsStatement
import Gln.AnabelianGeometry.Foundations.Curves.BoxPrinciple.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CrossedMapsToPoints

open GenusZeroPrimeToP

def FrobeniusElementExists : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [CharP K p] (u : ValuationSubring (HE.Cl K)) (d D : ℕ),
    u ≠ ⊤ → HE.DegIs p u d → 0 < D → d ∣ D → ∃ g : HE.GK K, HE.Fr p g u D

def ValuationSubringExtendsToClosure : Prop :=
  ∀ (K : Type) [Field K] (L : IntermediateField K (HE.Cl K)) (v : ValuationSubring L),
    ∃ u : ValuationSubring (HE.Cl K), u.comap (algebraMap L (HE.Cl K)) = v

def FinitePlacesAbove : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
    B.IsFunField ka' K → ∀ S' : Set (ValuationSubring K), S'.Finite →
    {v : ValuationSubring (ConstantFieldCompositum₃ ka' K) | v ≠ ⊤ ∧ v.comap (algebraMap K (ConstantFieldCompositum₃ ka' K)) ∈ S'}.Finite

def DirichletBoxConstantExtension : Prop :=
  DirichletBoxPowerProductBound → ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
    B.IsFunField ka' K → ∀ (t : ℕ) (h : Fin t → ConstantFieldCompositum₃ ka' K), (∀ i, h i ≠ 0) → ∀ de : ℝ, 0 < de →
    ∃ J : ℕ, ∀ D : ℕ, 0 < D → ∀ ga : ConstantFieldCompositum₃ ka' K, ga ≠ 0 → ((ga : HE.Cl K) ∈ HE.kSet (K := K) p) →
      ∀ (e : Fin t → ℤ) (X : Finset (ValuationSubring (ConstantFieldCompositum₃ ka' K))),
      (∀ v ∈ X, v ≠ ⊤ ∧ ∀ i, v.valuation (h i) = 1 ∧ v.valuation (h i ^ (p ^ D - 1) - 1) < 1) →
      (∀ v ∈ X, v.valuation (ga * ∏ i, h i ^ e i - 1) < 1) →
      de * (p : ℝ) ^ D ≤ X.card →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ ∃ c : ConstantFieldCompositum₃ ka' K, c ≠ 0 ∧ ((c : HE.Cl K) ∈ HE.kSet (K := K) p) ∧
        ∃ m : Fin t → ℤ, ∏ i, h i ^ ((j : ℤ) * e i) = c * (∏ i, h i ^ m i) ^ (p ^ D - 1)

def FixedRootMemCompositum : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
    B.IsFunField ka' K → ∀ (y : HE.Cl K) (M : ℕ), 0 < M → ¬ p ∣ M → y ^ M ∈ ConstantFieldCompositum₃ ka' K →
    (∀ g : HE.GK K, FixesConstants₂ p g → g y = y) → y ∈ ConstantFieldCompositum₃ ka' K

def NonconstantHasPlaceOfNonzeroOrder : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
    B.IsFunField ka' K → ∀ y : ConstantFieldCompositum₃ ka' K, y ≠ 0 → (y : HE.Cl K) ∉ HE.kSet (K := K) p →
    ∃ o : ℕ, 0 < o ∧ ∀ (N : ℤ) (M : ℕ) (c w : ConstantFieldCompositum₃ ka' K), ((c : HE.Cl K) ∈ HE.kSet (K := K) p) → c ≠ 0 →
      y ^ N = c * w ^ M → (M : ℤ) ∣ (o : ℤ) * N

end CrossedMapsToPoints
end G
end PadicSections
