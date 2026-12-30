import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.HeightTwoPeriods
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

def FixedFieldOfFrobeniusSq : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l)
    (ϖ : k.1) (q : ℕ) (R : Type) [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) te θ (R₀ : Subring R) (φ₃ : R₀ →+* R₀)
    (e : ℕ), D.IsTeichmullerThetaPair te θ → ‖(ϖ : ℂ_[l])‖ ^ e = (l : ℝ)⁻¹ →
  R₀ = (Subring.closure (insert (D.al (l : k.1)⁻¹) (Set.range fun b => (te b : R)))).topologicalClosure →
  Continuous φ₃ → (∀ b (h : (te b : R) ∈ R₀), (φ₃ ⟨_, h⟩ : R) = te b ^ l) →
  ∀ (I n : Type) [Fintype I] (y : I → n → R₀) (ε : ℤˣ), (∀ i a, φ₃ (φ₃ (y i a)) = (ε : ℤ) • l • y i a) →
    (∀ c : I → ℚ_[l], (∀ a, ∑ i, D.al (algebraMap _ _ (c i)) * y i a = 0) → c = 0) →
    ∃ J : Finset I, Fintype.card I ≤ 2 * J.card ∧
      ∀ c : I → k.1, (∀ a, ∑ i ∈ J, D.al (c i) * y i a = 0) → ∀ i ∈ J, c i = 0
end PadicSections.G.LocalCurveModels
