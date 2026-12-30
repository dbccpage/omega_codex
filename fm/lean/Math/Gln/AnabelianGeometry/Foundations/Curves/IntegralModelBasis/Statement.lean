import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def ChartIntegralityCriterion : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (a : F), a ∈ IntegralOverChart b M.t ↔ M.IsIntegralOnAllComponents a ∧ ∀ P : HPlace Ω F, M.t ∈ P.1 → a ∈ P.1

def ResidueIntegralClosureFinite : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (i : Fin M.n), ∃ (m : ℕ) (g : Fin m → M.Fb i),
    (∀ k, IsIntegral (Algebra.adjoin κ {M.red i M.t}) (g k)) ∧
    ∀ y : M.Fb i, IsIntegral (Algebra.adjoin κ {M.red i M.t}) y →
      ∃ q : Fin m → Polynomial κ, y = ∑ k, Polynomial.aeval (M.red i M.t) (q k) * g k

def ChartIntegralBasisExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∃ (N : ℕ) (e : Fin N → F), (∀ s, e s ∈ IntegralOverChart b M.t) ∧
    (∀ a ∈ IntegralOverChart b M.t, ∃ (p : Fin N → Polynomial b.O) (d : Polynomial b.O), d.map b.r = 1 ∧
      d.eval₂ (ArtinSchreierPicard.up b.O) M.t * a = ∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) M.t * e s) ∧
    ∀ p : Fin N → Polynomial κ, (∀ i, ∑ s, Polynomial.aeval (M.red i M.t) (p s) * M.red i (e s) = 0) → p = 0

end PadicSections.G.LocalCurveModels
