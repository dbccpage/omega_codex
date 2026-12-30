import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.PolarFunctionsStatement
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.Statement
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section DiscOrderCount
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
def DiscOrderInverseParameter (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) : ℕ := sInf {n : ℕ | ‖X.e M.t⁻¹ j n‖ = 1}
end DiscOrderCount
def DiscOrdersSumDegree : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r),
    (∀ j, 1 ≤ DiscOrderInverseParameter X j ∧ (∀ n : ℕ, n < DiscOrderInverseParameter X j → ‖X.e M.t⁻¹ j n‖ < 1) ∧ ‖X.e M.t⁻¹ j (DiscOrderInverseParameter X j)‖ = 1) ∧
    ∑ j, DiscOrderInverseParameter X j = Module.finrank Ω⟮M.t⟯ F
def PoleSpaceDimensionBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  ∀ g, IsRiemannRochGenus Ω F g → ∃ m₀ : ℕ, ∀ m ≥ m₀, FiniteDimensional Ω (Submodule.span Ω {f : F | MemPoleMultipleSpace M m f}) ∧
    (Module.finrank Ω (Submodule.span Ω {f : F | MemPoleMultipleSpace M m f}) : ℤ) ≤ m * Module.finrank Ω⟮M.t⟯ F + 1 - g
def PivotIsLeadingPivot : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r), (PivotSet X)ᶜ.Finite →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ p ∈ PivotSet X, p.2 + 1 ≤ m * DiscOrderInverseParameter X p.1 → ∃ f, MemPoleMultipleSpace M m f ∧
      (∀ j i, ‖X.e f j i‖ ≤ 1) ∧ ‖po (X.e f) p‖ = 1 ∧ ∀ p', PolarIndexOrder p < PolarIndexOrder p' → ‖po (X.e f) p'‖ < 1
end PadicSections.G.LocalCurveModels
