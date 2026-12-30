import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.TransferStatement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

def ChartChangeCoordinateRegularity : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (t' : F)
  (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U),
  ∀ w Q, M.PlaceReducesTo₂ Q w → GaussModel.ch {M with t := t', ff := h} w ∈ Q.1

def RegularFunctionIsChartQuotient : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (w : M.SpecialFibrePlace) (x : F), (∀ Q, M.PlaceReducesTo₂ Q w → x ∈ Q.1) → (∀ w', M.SameChartValues w w' → x ∈ M.V w'.1) →
  ∃ s ∈ IntegralOverChart b (M.ch w), s * x ∈ IntegralOverChart b (M.ch w) ∧ Val w.2 (M.red w.1 s) 1

end PadicSections.G.LocalCurveModels
