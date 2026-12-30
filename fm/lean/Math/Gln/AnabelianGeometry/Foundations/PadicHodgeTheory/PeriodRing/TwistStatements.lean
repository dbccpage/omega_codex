import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
def B3e : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ (t : O) (X : R) (u : Au l → R), D.IsTeichmullerThetaPair te θ → sh t = ϖ →
  D.al ϖ * X = D.al ϖ - te t → (∀ σ, IsIsometryFixingField k σ → D.ac σ X = u σ * X) →
  ∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ‖θ (u σ) - 1‖ ≤ ε
def B3c : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ (t : O) (X : R) (u : Au l → R), D.IsTeichmullerThetaPair te θ → sh t = ϖ →
  D.al ϖ * X = D.al ϖ - te t → (∀ σ, IsIsometryFixingField k σ → D.ac σ X = u σ * X) →
  ∃ m > 0, ∃ b ≠ (0 : ℂ_[l]), ∀ σ, IsIsometryFixingField k σ → θ (u σ) ^ m * σ b = chi σ * b
def B4s : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ, D.IsTeichmullerThetaPair te θ →
  (∃ t : O, sh t = ϖ) ∧ ∀ z, ∃ y, θ y = z ∧ ‖(ϖ : ℂ_[l])‖ * ‖y‖ ≤ ‖z‖
def B4q : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ (t : O) (X : R), D.IsTeichmullerThetaPair te θ → sh t = ϖ → D.al ϖ * X = D.al ϖ - te t →
  ∀ (i : ℕ) y w, ‖y‖ ≤ 1 → ‖D.Φ y - X ^ (2 * i) * w‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (2 * i) → ‖D.Φ y‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ i
end PadicSections.G.HilbertFormsHodgeTate
