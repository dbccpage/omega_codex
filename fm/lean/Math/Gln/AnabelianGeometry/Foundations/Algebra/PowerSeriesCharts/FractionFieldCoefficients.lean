import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.OpenSubgroups.PointConditions
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesCharts.DimensionFormula

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

open IsLocalRing Polynomial
open Classical
open scoped NNReal

def up (O σ : Type) [CommRing O] : PS σ O →+* PS σ (FractionRing O) :=
  MvPowerSeries.map (algebraMap O (FractionRing O))

def HasWeightedOrderGe (O : Type) [CommRing O] {σ : Type} (h n : ℕ) (f : PS σ (FractionRing O)) : Prop :=
  ∀ m : σ →₀ ℕ, ∃ c : O, (MvPowerSeries.coeff m f) ^ h * 2 ^ m.degree =
    2 ^ n * algebraMap O (FractionRing O) c

def WeightedPolynomialLimits (O σ : Type) [CommRing O] (h : ℕ) : Set (PS σ (FractionRing O)) :=
  {f | HasWeightedOrderGe O h 0 f ∧ ∀ n, ∃ p : MvPolynomial σ (FractionRing O), HasWeightedOrderGe O h n (f - (p : PS σ (FractionRing O)))}

def WeightedValuationExists : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O →
  ∀ (σ : Type) [Fintype σ] (h : ℕ), 1 ≤ h →
    ∃ (B : Subring (PS σ (FractionRing O))) (ν : Valuation B ℝ≥0), (B : Set _) = WeightedPolynomialLimits O σ h ∧
      (∀ f : PS σ O, up O σ f ∈ B) ∧
      (∀ (f : B) (n : ℕ), ν f ≤ 2⁻¹ ^ n ↔ HasWeightedOrderGe O h n (f : PS σ (FractionRing O))) ∧
      (∀ f : B, f ≠ 0 → ∃ n : ℕ, ν f = 2⁻¹ ^ n) ∧
      (∀ r : ℕ → B, (∀ n, HasWeightedOrderGe O h n ((r (n + 1) : PS σ (FractionRing O)) - (r n : PS σ (FractionRing O)))) →
        ∃ l : B, ∀ n, HasWeightedOrderGe O h n ((l : PS σ (FractionRing O)) - (r n : PS σ (FractionRing O)))) ∧
      ∀ n, ∀ f ∈ maximalIdeal (PS σ O) ^ n, HasWeightedOrderGe O h n (up O σ f)

def WeightedSeriesOverExtension : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O →
  ∀ (σ : Type) [Fintype σ] (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra O O'] [Module.Finite O O'] [CharZero O'] (x : PS σ O →ₐ[O] O'),
    ∃ h₀ : ℕ, ∀ h, h₀ ≤ h → ∀ (f : PS σ O) (n : ℕ), HasWeightedOrderGe O h n (up O σ f) → (2 : O') ^ n ∣ x f ^ h

def PolynomialOverPowerSeriesLemma : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O →
  ∀ (σ : Type) [Fintype σ] (F : (PS σ O)[X]), F.Monic → Irreducible F →
    ∃ h₀ : ℕ, ∀ h, h₀ ≤ h → ∀ G : (PS σ (FractionRing O))[X], G.Monic → G ∣ F.map (up O σ) →
      (∀ i, HasWeightedOrderGe O h 0 (G.coeff i)) → G = 1 ∨ G = F.map (up O σ)

def IsIntegralOfReducedDegree {Λ : Type} [Field Λ] (w : Valuation Λ ℝ≥0) (g : Λ[X]) (D : ℕ) : Prop :=
  (∀ i, w (g.coeff i) ≤ 1) ∧ w (g.coeff D) = 1 ∧ ∀ i, D < i → w (g.coeff i) < 1

def ReducedDegreePairLemma : Prop := ∀ (Λ : Type) [Field Λ] [IsAlgClosed Λ] (w : Valuation Λ ℝ≥0) (a ρ : Λ[X]) (D D' : ℕ)
  (l s : Λ), IsIntegralOfReducedDegree w a D → IsIntegralOfReducedDegree w ρ D' → D' < D → l ≠ 0 → w l < 1 →
    (∀ z, w z ≤ 1 → w (a.eval z) = w l → w (s * ρ.eval z) ≤ w l) → w s ^ D ≤ w l

def TwoAdicPowerSeriesStatement : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O →
  ∀ (σ : Type) [Fintype σ] (h : ℕ), 1 ≤ h → ∀ (a b : PS σ O) (M : (PS σ O)[X]) (κ N : ℕ),
    M.Monic → 1 ≤ M.natDegree → HasWeightedOrderGe O h κ (up O σ a) → ¬ HasWeightedOrderGe O h (κ + 1) (up O σ a) →
    HasWeightedOrderGe O h (M.natDegree * κ * (N + 1)) (up O σ ((M.scaleRoots a).eval b)) →
    ∃ r ∈ WeightedPolynomialLimits O σ h, HasWeightedOrderGe O h (κ + N) (up O σ b - up O σ a * r)

def ValuationExtendsToAlgebraic : Prop := ∀ (B : Type) [CommRing B] [IsDomain B] (ν : Valuation B ℝ≥0), (∀ f, ν f = 0 → f = 0) →
  ∀ (Λ : Type) [Field Λ] [Algebra B Λ] [FaithfulSMul B Λ] [Algebra.IsAlgebraic B Λ],
    ∃ w : Valuation Λ ℝ≥0, ∀ f, w (algebraMap B Λ f) = ν f

def TwoAdicPowerSeriesReduction : Prop := WeightedValuationExists → ReducedDegreePairLemma → ValuationExtendsToAlgebraic → TwoAdicPowerSeriesStatement
def NrOf2 : Prop := PowerSeriesDimensionFormula → WeightedValuationExists → WeightedSeriesOverExtension → PolynomialOverPowerSeriesLemma → TwoAdicPowerSeriesStatement → ValuationExtendsToAlgebraic → PowerSeriesIdealStatement₂

end MarkedProTwoPresentation
end G
end PadicSections
