import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.LogarithmicDerivative.Main

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open Polynomial EulerProductAndPowerSums

theorem charpolyRev_smul₂ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n R) (Q : R) :
    (Q • M).charpolyRev = M.charpolyRev.comp (C Q * X) := by
  unfold Matrix.charpolyRev
  rw [← Polynomial.coe_compRingHom_apply, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i k => ?_
  by_cases h : i = k
  · subst h; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply]; ring
  · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, h]; ring

theorem scaledReverseCharpoly_eq_charpolyRev {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : F) (f : V →ₗ[F] V) :
    ScaledReverseCharpoly Q f = (Q • LinearMap.toMatrix (Module.finBasis F V) (Module.finBasis F V) f).charpolyRev := by
  unfold ScaledReverseCharpoly
  rw [charpolyRev_smul₂, ← Matrix.reverse_charpoly, LinearMap.charpoly_toMatrix]

theorem lg_congr_of_eq_on_pos {R : Type} [CommRing R] {Λ : PowerSeries R} {s s' : ℕ → R} (h : HasLogDerivativePowerSums Λ s)
    (hs : ∀ n, 1 ≤ n → s n = s' n) : HasLogDerivativePowerSums Λ s' := by
  refine ⟨h.1, ?_⟩
  rw [h.2]
  congr 1
  ext n
  simp only [PowerSeries.coeff_mk]
  split_ifs with hn
  · rfl
  · exact hs n (Nat.one_le_iff_ne_zero.2 hn)

theorem lg_neg_of_mul_eq_one {R : Type} [CommRing R] {A B : PowerSeries R} {a : ℕ → R} (h : HasLogDerivativePowerSums A a)
    (hAB : A * B = 1) : HasLogDerivativePowerSums B (-a) := by
  have hc : PowerSeries.constantCoeff B = 1 := by
    have := congrArg PowerSeries.constantCoeff hAB
    rw [map_mul, h.1, one_mul, map_one] at this; exact this
  refine ⟨hc, ?_⟩
  have h1 : PowerSeries.derivative (R := R) (A * B) = 0 := by rw [hAB]; exact Derivation.map_one_eq_zero _
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have hA := h.2
  change PowerSeries.X * PowerSeries.derivative (R := R) A = _ at hA
  change PowerSeries.X * PowerSeries.derivative (R := R) B = _
  set M : PowerSeries R := PowerSeries.mk fun n => if n = 0 then 0 else a n
  have hM : (PowerSeries.mk fun n => if n = 0 then (0 : R) else (-a) n) = -M := by
    ext n; simp only [M, PowerSeries.coeff_mk, map_neg, Pi.neg_apply]; split_ifs <;> simp
  rw [hM]
  linear_combination (PowerSeries.X * B) * h1 - (B * B) * hA - (PowerSeries.X * PowerSeries.derivative (R := R) B + B * M) * hAB

theorem lg_scaledReverseCharpoly_trace_pow {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : F) (f : V →ₗ[F] V) :
    HasLogDerivativePowerSums (ScaledReverseCharpoly Q f : PowerSeries F) fun n => -(Q ^ n * LinearMap.trace F V (f ^ n)) := by
  rw [scaledReverseCharpoly_eq_charpolyRev]
  refine lg_congr_of_eq_on_pos ((PadicSections.logDerivativeLaws_holds F).2 _ _) fun n _ => ?_
  rw [_root_.smul_pow, Matrix.trace_smul, smul_eq_mul, LinearMap.trace_eq_matrix_trace F (Module.finBasis F V),
    LinearMap.toMatrix_pow]

theorem exists_ratio_reverseCharpoly_log_traces {F V V' : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'] (Q : F) (T : V →ₗ[F] V) (Φ : V' →ₗ[F] V') :
    ∃ Λ : PowerSeries F, Λ * (ScaledReverseCharpoly Q Φ : PowerSeries F) = (ScaledReverseCharpoly Q T : PowerSeries F) ∧
      ∀ s : ℕ → F, (∀ n, 1 ≤ n → s n = Q ^ n * (LinearMap.trace F V' (Φ ^ n) - LinearMap.trace F V (T ^ n))) → HasLogDerivativePowerSums Λ s := by
  have hΦ := lg_scaledReverseCharpoly_trace_pow Q Φ
  have hT := lg_scaledReverseCharpoly_trace_pow Q T
  have h0 : PowerSeries.constantCoeff (ScaledReverseCharpoly Q Φ : PowerSeries F) ≠ 0 := by rw [hΦ.1]; exact one_ne_zero
  have hinv := lg_neg_of_mul_eq_one hΦ (PowerSeries.mul_inv_cancel _ h0)
  refine ⟨(ScaledReverseCharpoly Q T : PowerSeries F) * (ScaledReverseCharpoly Q Φ : PowerSeries F)⁻¹, ?_, fun s hs => ?_⟩
  · rw [mul_assoc, PowerSeries.inv_mul_cancel _ h0, mul_one]
  · refine lg_congr_of_eq_on_pos ((PadicSections.logDerivativeLaws_holds F).1 _ _ _ _ hT hinv).1 fun n hn => ?_
    rw [hs n hn]; simp only [Pi.add_apply, Pi.neg_apply]; ring

end AffineCurveCorrespondences
end G
end PadicSections
