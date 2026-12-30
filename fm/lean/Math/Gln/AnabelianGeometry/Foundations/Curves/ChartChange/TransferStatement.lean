import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def ChartChangeTransfer : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (t' : F)
  (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U),
  ∀ w, (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t', ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧
    (∀ w', GaussModel.SameChartValues {M with t := t', ff := h} w w' ↔ M.SameChartValues w w') ∧
    (GaussModel.Gd {M with t := t', ff := h} w ↔ M.Gd w)

end PadicSections.G.LocalCurveModels
