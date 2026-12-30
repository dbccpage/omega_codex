import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.HeightTwoPeriods
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
def UniformiserPowersFree : Prop := ∀ (l e : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) te θ (R₀ : Subring R), D.IsTeichmullerThetaPair te θ → ‖(ϖ : ℂ_[l])‖ ^ e = (l : ℝ)⁻¹ →
  R₀ = (Subring.closure (insert (D.al (l : k.1)⁻¹) (Set.range fun b => (te b : R)))).topologicalClosure →
  ∀ y : Fin e → R₀, ∑ i : Fin e, D.al ϖ ^ (i : ℕ) * y i = 0 → y = 0
def AbsoluteFrobeniusOnBaseRing : Prop := ∀ (l e : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) te θ (R₀ : Subring R), D.IsTeichmullerThetaPair te θ → ‖(ϖ : ℂ_[l])‖ ^ e = (l : ℝ)⁻¹ →
  R₀ = (Subring.closure (insert (D.al (l : k.1)⁻¹) (Set.range fun b => (te b : R)))).topologicalClosure →
  ∃ φ : R₀ →+* R₀, Continuous φ ∧ ∀ b (h : (te b : R) ∈ R₀), (φ ⟨_, h⟩ : R) = te b ^ l

theorem p3_of (h1 : UniformiserPowersFree) (h2 : AbsoluteFrobeniusOnBaseRing) : P3 := by
  intro l e _ B _ O sh k ϖ q R _ D te θ R₀ hB he hR
  exact ⟨h1 l e B O sh k ϖ q R D te θ R₀ hB he hR, h2 l e B O sh k ϖ q R D te θ R₀ hB he hR⟩
end PadicSections.G.LocalCurveModels
