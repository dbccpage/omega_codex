import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def ExistsGoodChartAtInfinity : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  ∃ M' : GaussModel b F, M'.SameDiscClasses = M.SameDiscClasses ∧ ∀ w : M'.SpecialFibrePlace, M'.red w.1 M'.t ∉ w.2.1 → M'.Gd w
def GoodChartDiscExpansion : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) →
  ∃ (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) (_ : NormedCommRing K) (τ : Au l → ConstantPreservingAut₃ Ω F) (C : PolarGapLaurentChart D ℂ_[l] K), Nonempty (ModelInDiscsAtInfinity M τ C)
def CoprimeDivisibleGivenDiscs : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∀ (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (p : ℕ),
  ¬ l ∣ p → ∀ x ∈ M.SameDiscClasses, ∃! y, y ∈ M.SameDiscClasses ∧ p • y = x

theorem coprimeDivisible_of_goodChart (ha : ExistsGoodChartAtInfinity) (hb : GoodChartDiscExpansion) (hc : CoprimeDivisibleGivenDiscs) : D3 := by
  intro l _ Ω κ F _ _ _ _ b M p hp x hx
  obtain ⟨M', hPf, hg⟩ := ha l Ω κ F b M
  obtain ⟨k, r, D, K, _, τ, C, ⟨X⟩⟩ := hb l Ω κ F b M' hg
  rw [← hPf] at hx ⊢
  exact hc l Ω κ F b M' k r D K τ C X p hp x hx

end PadicSections.G.LocalCurveModels
