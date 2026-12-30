import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.TorsionAsForms
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B PadicSections.O PadicSections.Z

theorem dlogKernelPrincipal_holds : DlogKernelPrincipal := by
  intro q k Fb _ _ _ CC hq hac hch hff hC f D hf hD
  have := hac
  have := hch
  have hFA := finiteOverTranscendentalUnconditional_holds.{0} q
  have hDA := placesDiscreteImplication_holds.{0} q (placeHasTranscendentalUnconditional_holds.{0} q) hFA (valueCosetsBoundUnconditional_holds.{0} q)
    (discreteOfCosetBoundUnconditional_holds.{0} q)
  have hF := frobeniusUniformizerPowersSpanImplication_holds.{0} q (frobeniusRankLeImplication_holds.{0} q hFA) (frobeniusNonPowerPowersIndepUnconditional_holds.{0} q)
    (uniformizerNotQthPowerUnconditional_holds.{0} q)
  have hDi := valueZPowUniformizerImplication_holds.{0} q hDA
  have hP := OCaInPlaceLOf_pf.{0} q hDA
  have hM := frobeniusTermOrderGeImplication_holds.{0} q hDi
  have hZ := infiniteOrderEqZeroImplication_holds.{0} q hDi
  have hDU := frobeniusCoeffUniqueImplication_holds.{0} q hM hZ
  have hS1 := formsSpannedByDUniformizerImplication_holds.{0} q hF
  have hDt := dUniformizerNeZeroImplication_holds.{0} q hF hDU
  have hDE := qthPowerOfDEqZeroImplication_holds.{0} q hF hDU hDt hS1
  have hCDl := cartierFixesDlogUnconditional_holds.{0} q
  have hDPw := divisorOfQthRootUnconditional_holds.{0} q
  have hFS := boundedPoleFormsSpanEqUnconditional_holds.{0} q
  have hHol := (cartier_properties.{0} q).2.2.2.1
  have hqD : ((q : ℤ) • D) = q • D := by
    ext V
    simp
  rw [hqD] at hD
  refine ⟨?_, ?_, ?_⟩
  · exact (hFS k Fb hq hff 0 _).1 (hHol k Fb hq hff f D hf hD)
  · exact hCDl k Fb hq hff CC hC f hf
  · intro h0
    have hdd : dd (k := k) f = 0 := by
      have h1 : f⁻¹ • dd (k := k) f = 0 := h0
      rcases smul_eq_zero.1 h1 with h | h
      · exact absurd (inv_eq_zero.1 h) hf
      · exact h
    obtain ⟨V, t, ht⟩ := hP k Fb hq hff
    obtain ⟨u, rfl⟩ := hDE k Fb hq hff V t ht f hdd
    have hu : u ≠ 0 := fun h => hf (by rw [h]; exact zero_pow hq.ne_zero)
    exact ⟨u, hu, hDPw k Fb hq hff u D hu hD⟩

end K
end PadicSections
