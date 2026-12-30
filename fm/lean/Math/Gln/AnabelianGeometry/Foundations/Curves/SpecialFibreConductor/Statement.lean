import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
def ComponentsFiniteOverLine : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (u : F), (u = M.t ∨ u = M.t⁻¹) → ∀ i, ∃ (N : ℕ) (f : Fin N → M.Fb i),
  (∀ s (W : HPlace κ (M.Fb i)), M.red i u ∈ W.1 → f s ∈ W.1) ∧
  ∀ y : M.Fb i, (∀ W : HPlace κ (M.Fb i), M.red i u ∈ W.1 → y ∈ W.1) → ∃ p : Fin N → Polynomial κ, y = ∑ s, aeval (M.red i u) (p s) * f s
def ReductionsSpanComponents : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (u : F), (u = M.t ∨ u = M.t⁻¹) → ∀ g : ∀ i, M.Fb i, ∃ q : Polynomial κ, q ≠ 0 ∧ ∃ a ∈ IntegralOverChart b u, ∀ i, M.red i a = aeval (M.red i u) q * g i
def ConductorPolynomialExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (u : F), (u = M.t ∨ u = M.t⁻¹) → ∃ δ : Polynomial κ, δ ≠ 0 ∧ ∀ g : ∀ i, M.Fb i,
  (∀ w : M.SpecialFibrePlace, M.red w.1 u ∈ w.2.1 → g w.1 ∈ w.2.1) → ∃ a ∈ IntegralOverChart b u, ∀ i, M.red i a = aeval (M.red i u) δ * g i
def GoodPlaceSeparatedUniformizer : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (u : F), (u = M.t ∨ u = M.t⁻¹) → ∀ w : M.SpecialFibrePlace, M.red w.1 u ∈ w.2.1 → M.Gd w →
  (∀ w' : M.SpecialFibrePlace, M.red w'.1 u ∈ w'.2.1 → w' ≠ w → ∃ a ∈ IntegralOverChart b u, ∃ c, Val w.2 (M.red w.1 a) c ∧ ¬ Val w'.2 (M.red w'.1 a) c) ∧
  ∃ a ∈ IntegralOverChart b u, IsUnif w.2 (M.red w.1 a)
def FinitelyManyBadPlaces : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite
end PadicSections.G.LocalCurveModels
