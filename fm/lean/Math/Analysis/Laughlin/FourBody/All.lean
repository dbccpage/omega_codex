import Mathlib.Tactic.IntervalCases
import analysis.laughlin.finite_flux.Positive05
import analysis.laughlin.finite_flux.Positive07
import analysis.laughlin.finite_flux.Positive08
import analysis.laughlin.finite_flux.Positive09
import analysis.laughlin.finite_flux.Positive10
import analysis.laughlin.finite_flux.Positive11
import analysis.laughlin.finite_flux.Positive12
import analysis.laughlin.finite_flux.Positive13
import analysis.laughlin.finite_flux.Positive14
import analysis.laughlin.finite_flux.Positive15
import analysis.laughlin.finite_flux.Positive16
import analysis.laughlin.finite_flux.Positive17
import analysis.laughlin.finite_flux.Positive18
import analysis.laughlin.finite_flux.Positive19
import analysis.laughlin.finite_flux.Positive20
import analysis.laughlin.finite_flux.Positive21
import analysis.laughlin.finite_flux.Positive22
import analysis.laughlin.finite_flux.Positive23

namespace OAI

namespace Laughlin.Certificate

theorem four_body_certificates (D : ℕ) (hD₁ : 1 ≤ D) (hD₂ : D ≤ 23) :
    ((compressedRational D).map (Rat.castHom ℝ)).PosSemidef := by
  interval_cases D
  · exact zero_blocks_positive 1 (by decide)
  · exact zero_blocks_positive 2 (by decide)
  · exact zero_blocks_positive 3 (by decide)
  · exact zero_blocks_positive 4 (by decide)
  · exact four_body_five_positive
  · exact zero_blocks_positive 6 (by decide)
  · exact four_body_7_positive
  · exact four_body_8_positive
  · exact four_body_9_positive
  · exact four_body_10_positive
  · exact four_body_11_positive
  · exact four_body_12_positive
  · exact four_body_13_positive
  · exact four_body_14_positive
  · exact four_body_15_positive
  · exact four_body_16_positive
  · exact four_body_17_positive
  · exact four_body_18_positive
  · exact four_body_19_positive
  · exact four_body_20_positive
  · exact four_body_21_positive
  · exact four_body_22_positive
  · exact four_body_23_positive

end Laughlin.Certificate

end OAI
