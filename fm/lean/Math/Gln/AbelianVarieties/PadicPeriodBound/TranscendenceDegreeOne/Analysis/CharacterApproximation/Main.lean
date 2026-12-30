import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.CharacterApproximation.GradedAction
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.CharacterApproximation.Existence
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.FlatFrames.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG E.Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F}
open Metric
theorem character_approximation_of_jet (J : JetProperty) (T : BasicLawsStatement) : MovesAndCarriersStatement := gradedAction_of_jets_of_characterApproximation J (fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [J k A dg 𝒮 𝒮₁] with C J K₀ n g Φ K _ l δ Ax _ _ c a₁ a₂ a₃ a₄ a₅
  exact chr (J _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅) (flats (J _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅))) T

end TranscendenceDegreeOne.E
