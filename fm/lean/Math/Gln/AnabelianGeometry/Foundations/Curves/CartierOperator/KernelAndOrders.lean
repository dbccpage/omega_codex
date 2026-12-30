import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CartierOperatorKernel
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.HalfCanonicalDivisor

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

theorem cartierKernelExact_holds : CartierKernelExact := by
  intro p k F _ _ _ _ _ hpr hFF C hC ω
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hFA := finiteOverTranscendentalUnconditional_holds.{0} p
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
  refine ⟨fun h0 => ?_, ?_⟩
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

theorem formsOneDimensional_holds : FormsOneDimensional := by
  intro p k X _ _ _ _ _ hpr hFF θ hθ ω
  have : CharP X p := charP_of_injective_algebraMap (algebraMap k X).injective p
  have hFA := finiteOverTranscendentalUnconditional_holds.{0} p
  have hF := frobeniusUniformizerPowersSpanImplication_holds.{0} p (frobeniusRankLeImplication_holds.{0} p hFA) (frobeniusNonPowerPowersIndepUnconditional_holds.{0} p)
    (uniformizerNotQthPowerUnconditional_holds.{0} p)
  have hDA := placesDiscreteImplication_holds.{0} p (placeHasTranscendentalUnconditional_holds.{0} p) hFA (valueCosetsBoundUnconditional_holds.{0} p)
    (discreteOfCosetBoundUnconditional_holds.{0} p)
  have hS1 := formsSpannedByDUniformizerImplication_holds.{0} p hF
  obtain ⟨V, t, ht⟩ := OCaInPlaceLOf_pf.{0} p hDA k X hpr hFF
  obtain ⟨h0, e0⟩ := hS1 k X hpr hFF V t ht θ
  obtain ⟨h, e⟩ := hS1 k X hpr hFF V t ht ω
  have hh0 : h0 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [e0, zero_smul])
  refine ⟨h * h0⁻¹, ?_⟩
  rw [e, e0, smul_smul, mul_assoc, inv_mul_cancel₀ hh0, mul_one]

theorem formDivisorOrderCriterion_holds : FormDivisorOrderCriterion := by
  intro k F _ _ _ _ hFF θ Z hZ g hg G
  obtain ⟨-, hU, hDv, -⟩ := PadicSections.V.CBaseT_base k F hFF
  obtain ⟨Dg, hDg⟩ := hDv g hg
  rw [formIn_smul_iff hg hDg, hZ, Finsupp.le_def]
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  refine forall_congr' fun V => ?_
  rw [PadicSections.V.placeOrder_eq_of_isDivOf hU hDg V]
  omega

theorem exactFormHasDivisor_holds : ExactFormHasDivisor := by
  intro p k F _ _ _ _ _ hq hF
  have hFr := PadicSections.K.frobenius_uniformizerPowersSpan_holds p
  have hDU := frobeniusCoeffUniqueImplication_holds.{0} p (PadicSections.K.frobeniusTermOrderGe_holds p) (PadicSections.K.infiniteOrderEqZero_holds p)
  have hDt := dUniformizerNeZeroImplication_holds.{0} p hFr hDU
  obtain ⟨⟨g, hg⟩, hU, hDv, -, -, -, hrk⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨K, ω, hω0, hωK, -⟩ := PadicSections.V.riemannRoch_form_divisor k F hF g hg
  have hFA := finiteOverTranscendentalUnconditional_holds.{0} p
  have hDA := placesDiscreteImplication_holds.{0} p (placeHasTranscendentalUnconditional_holds.{0} p) hFA (valueCosetsBoundUnconditional_holds.{0} p)
    (discreteOfCosetBoundUnconditional_holds.{0} p)
  obtain ⟨P, t, ht⟩ := OCaInPlaceLOf_pf.{0} p hDA k F hq hF
  have hdt := hDt k F hq hF P t ht
  obtain ⟨f, hf⟩ := (finrank_eq_one_iff_of_nonzero' ω hω0).1 hrk (dd (k := k) t)
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hdt (by rw [← hf, zero_smul])
  obtain ⟨Df, hDf⟩ := hDv f hf0
  refine ⟨t, hdt, Df + K, ?_⟩
  rw [← hf]
  exact formDivIs_smul hf0 hDf hωK

end G
end PadicSections
