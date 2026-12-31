import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CartierOperatorKernel

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z

theorem cartierKernelExactFiniteDim_holds : CartierKernelExactFiniteDim := by
  intro p k F _ _ _ hk hp hpr hFF
  have := hk
  have := hp
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  refine ⟨hk, hp, hpr, fun G => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (PadicSections.V.CBaseT_base k F hFF).1
    exact (PadicSections.V.riemannRochForFormsAlgClosed_holds k F (g : ℤ) hk hFF hg (-G)).1
  · have hFA := finiteOverTranscendentalUnconditional_holds.{0} p
    have hF := frobeniusUniformizerPowersSpanImplication_holds.{0} p (frobeniusRankLeImplication_holds.{0} p hFA) (frobeniusNonPowerPowersIndepUnconditional_holds.{0} p)
      (uniformizerNotQthPowerUnconditional_holds.{0} p)
    have hDA := placesDiscreteImplication_holds.{0} p (placeHasTranscendentalUnconditional_holds.{0} p) hFA (valueCosetsBoundUnconditional_holds.{0} p)
      (discreteOfCosetBoundUnconditional_holds.{0} p)
    have hD := valueZPowUniformizerImplication_holds.{0} p hDA
    have hDU := frobeniusCoeffUniqueImplication_holds.{0} p (frobeniusTermOrderGeImplication_holds.{0} p hD) (infiniteOrderEqZeroImplication_holds.{0} p hD)
    have hS1 := formsSpannedByDUniformizerImplication_holds.{0} p hF
    have hDt := dUniformizerNeZeroImplication_holds.{0} p hF hDU
    have hCh := cartierTopCoeffFormulaUnconditional_holds.{0} p
    obtain ⟨V, t, ht⟩ := OCaInPlaceLOf_pf.{0} p hDA k F hpr hFF
    obtain ⟨C, hC⟩ := cartierExistsOfUniformizerImplication_holds.{0} p hF hDU hS1 hDt hCh k F hpr hFF V t ht
    refine ⟨C, hC, fun ω => ⟨fun h0 => ?_, ?_⟩⟩
    · obtain ⟨h, rfl⟩ := hS1 k F hpr hFF V t ht ω
      obtain ⟨g, rfl⟩ := hF k F hpr hFF V t ht h
      have hp1 : 0 < p := hpr.pos
      have hc := hCh k F hpr hFF C hC t g ⟨p - 1, by omega⟩ rfl
      rw [h0] at hc
      have hg0 : g ⟨p - 1, by omega⟩ = 0 := by
        rcases smul_eq_zero.1 hc.symm with h | h
        · exact h
        · exact absurd h (hDt k F hpr hFF V t ht)
      refine ⟨∑ s : Fin p, g s ^ p * t ^ ((s : ℕ) + 1) * ((((s : ℕ) + 1 : ℕ) : F))⁻¹, ?_⟩
      simp only [dd, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : (s : ℕ) + 1 < p
      · exact (differential_primitive_term (k := k) p (g s) t s hs).symm
      · have hs' : s = ⟨p - 1, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hs', hg0]
        simp [zero_pow hpr.ne_zero]
    · rintro ⟨g, rfl⟩
      exact hC.exact g

end G
end PadicSections
