import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.PointsStatement
import Gln.AnabelianGeometry.Foundations.Curves.MasonInequality.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.UltrafilterFamilies

noncomputable section

namespace PadicSections
namespace G
namespace CrossedMapsToPoints

open GenusZeroPrimeToP Filter

def FrobeniusOfDegreeExists : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
    B.IsFunField ka' K → ∀ (u : ValuationSubring (HE.Cl K)) (d D : ℕ), HE.DegIs p u d → d ∣ D → 0 < D →
    ∃ g : HE.GK K, HE.Fr p g u D

def LocalValuesAtPlace : Prop :=
  FrobeniusOfDegreeExists →
  ∀ (p n : ℕ), p.Prime → 3 ≤ n →
  ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K], B.IsFunField ka' K →
  ∀ (S : Set (ValuationSubring K)), S.Finite →
  ∀ (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop),
    (∀ u d b, R u d b → HE.DegIs p u d ∧ HR.PtNorm b ∧
      ∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) →
    (∀ u ∈ closurePlacesOffSet S, ∃ d b, R u d b) →
  ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, R u0 d0 b0 → ∀ ka, KSk p S R u0 d0 b0 ka →
  ∀ (S' : Set (ValuationSubring K)), S ⊆ S' → ∀ (t : ℕ) (h : Fin t → K), (∀ i, h i ≠ 0) →
    (∀ i, ∀ v : ValuationSubring K, v ≠ ⊤ → v ∉ S' → v.valuation (h i) = 1) →
  ∀ (γ : Fin n × Fin n × Fin n → ℕ → ka') (e : Fin n × Fin n × Fin n → ℕ → Fin t → ℤ),
    (∀ x ∈ finiteCuspTriples n, ∀ D : ℕ, 0 < D → d0 ∣ D → γ x D ≠ 0 ∧
        IsKummerMapOfFunction p D (ka x D) (algebraMap ka' K (γ x D) * ∏ i, h i ^ e x D i)) →
  ∀ D : ℕ, 0 < D → d0 ∣ D → ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S' →
  ∀ d, HE.DegIs p u d → d ∣ D →
    (∀ x ∈ finiteCuspTriples n, ∀ g, HE.Fr p g u D → u.valuation (ka x D g -
        algebraMap K (HE.Cl K) (algebraMap ka' K (γ x D) * ∏ i, h i ^ e x D i)) < 1) ∧
    ∃ β : Fin n → Option (HE.Cl K), HR.PtNorm β ∧ (∀ i c, β i = some c → c ^ (p ^ D) = c) ∧
      ∀ x ∈ finiteCuspTriples n, u.valuation
        (algebraMap K (HE.Cl K) (algebraMap ka' K (γ x D) * ∏ i, h i ^ e x D i) - xOf β x) < 1

def WeilPlaceCountLowerBound : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
    B.IsFunField ka' K → ∀ (S' : Set (ValuationSubring K)), S'.Finite →
    ∀ (u0 : ValuationSubring (HE.Cl K)) (d0 : ℕ), HE.DegIs p u0 d0 →
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → d0 ∣ D → ∃ X : Finset (ValuationSubring (ConstantFieldCompositum₃ ka' K)),
      (p : ℝ) ^ D / 2 ≤ X.card ∧ ∀ v ∈ X, v ≠ ⊤ ∧ ∀ u, placeBelowCompositum₂ ka' u = v →
        HE.below u ∉ S' ∧ ∃ d, HE.DegIs p u d ∧ d ∣ D

def CrossRatioOnDensePlaces : Prop :=
  UltrafilterFamiliesMonomial → GenusZeroPrimeToP.MasonTupleFiniteness →
  ∀ (p : ℕ), p.Prime → ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F],
    B.IsFunField k F → ∀ (n t : ℕ) (h : Fin t → F), (∀ i, h i ≠ 0) →
  ∀ (ga : Fin n × Fin n × Fin n → ℕ → k) (e : Fin n × Fin n × Fin n → ℕ → Fin t → ℤ)
    (V : Ultrafilter ℕ) (Y : ℕ → Finset (B.HPlace k F)) (de0 : ℝ), 0 < de0 →
    (∀ᶠ D in (V : Filter ℕ), 0 < D ∧ de0 * (p : ℝ) ^ D ≤ (Y D).card ∧ (∀ x ∈ finiteCuspTriples n, ga x D ≠ 0) ∧
      ∀ y ∈ Y D, (∀ i, y.1.valuation (h i) = 1 ∧ y.1.valuation (h i ^ (p ^ D - 1) - 1) < 1) ∧
        ∃ β : Fin n → Option k, HR.PtNorm β ∧ (∀ i c, β i = some c → c ^ (p ^ D) = c) ∧
          ∀ x ∈ finiteCuspTriples n, y.1.valuation (algebraMap k F (ga x D) * ∏ i, h i ^ e x D i -
            algebraMap k F (xOf β x)) < 1) →
  ∃ de : ℝ, 0 < de ∧
    ((∀ᶠ D in (V : Filter ℕ), ∃ z : Fin n → Option k, HR.PtNorm z ∧ ∃ m : ℕ, ∃ X ⊆ Y D,
        de * (p : ℝ) ^ D ≤ X.card ∧ ∀ y ∈ X, ∀ x ∈ finiteCuspTriples n, y.1.valuation
          (algebraMap k F (ga x D) * ∏ i, h i ^ e x D i - algebraMap k F (xOf z x ^ (p ^ m))) < 1) ∨
     ∃ z : Fin n → Option F, HR.PtNorm z ∧ (∃ i c, z i = some c ∧ c ∉ Set.range (algebraMap k F)) ∧
      ∀ᶠ D in (V : Filter ℕ), ∃ m : ℕ, ∃ X ⊆ Y D, de * (p : ℝ) ^ D ≤ X.card ∧ ∀ y ∈ X, ∀ x ∈ finiteCuspTriples n,
        y.1.valuation (algebraMap k F (ga x D) * ∏ i, h i ^ e x D i - xOf z x ^ (p ^ m)) < 1)

end CrossedMapsToPoints
end G
end PadicSections
