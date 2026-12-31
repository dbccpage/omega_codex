import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.AnnulusRing
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.GaloisChartTransport
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open IsLocalRing

section Lift
variable {p : ℕ} [Fact p.Prime] {B : Type} [CommRing B]

def liftPowerSeriesCoeffwise (F : PowerSeries (ZMod p)) : PowerSeries B :=
  PowerSeries.mk fun k => (((PowerSeries.coeff k F).val : ℕ) : B)

theorem coeff_coeffLift (F : PowerSeries (ZMod p)) (k : ℕ) :
    PowerSeries.coeff k (liftPowerSeriesCoeffwise F : PowerSeries B) = (((PowerSeries.coeff k F).val : ℕ) : B) :=
  PowerSeries.coeff_mk _ _

theorem constantCoeff_coeffLift (F : PowerSeries (ZMod p)) :
    PowerSeries.constantCoeff (liftPowerSeriesCoeffwise F : PowerSeries B) = (((PowerSeries.constantCoeff F).val : ℕ) : B) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeffLift, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem coeffLift_mod_prime [CharP (B ⧸ Ideal.span {(p : B)}) p] (F : PowerSeries (ZMod p)) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : B)})) (liftPowerSeriesCoeffwise F) =
      PowerSeries.map (ZMod.castHom (dvd_refl p) (B ⧸ Ideal.span {(p : B)})) F := by
  ext k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_coeffLift, map_natCast, ZMod.castHom_apply, ZMod.natCast_val]

theorem val_cast_of {c : ZMod p} (h : c = 0 ∨ c = 1) : ((c.val : ℕ) : B) = ((c.val : ℕ) : ZMod p).val := by
  rcases h with rfl | rfl <;> simp [ZMod.val_one]

section Ev
variable [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] {β : B} (hβ : β ∈ maximalIdeal B)

theorem evAt_mem_pβ (H : PowerSeries B) (hH : ∀ k, PowerSeries.coeff k H ∈ Ideal.span {(p : B)})
    (h0 : PowerSeries.constantCoeff H = 0) : evAt β hβ H ∈ Ideal.span {(p : B) * β} := by
  choose d hd using fun k => Ideal.mem_span_singleton'.1 (hH (k + 1))
  have e : H = PowerSeries.X * (PowerSeries.C (p : B) * PowerSeries.mk d) := by
    ext k
    rcases k with _ | k
    · simp [h0]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← hd k, mul_comm]
  rw [e, map_mul, map_mul, evAt_X, evAt_C, Ideal.mem_span_singleton']
  exact ⟨evAt β hβ (PowerSeries.mk d), by ring⟩

theorem ent_evAt_mem_pβ [CharP (B ⧸ Ideal.span {(p : B)}) p] {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries B))
    (hp : D.map (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : B)}))) = 0)
    (h0 : D.map PowerSeries.constantCoeff = 0) :
    EntIn (Ideal.span {(p : B) * β}) (D.map (evAt β hβ)) := by
  intro i k
  refine evAt_mem_pβ hβ _ (fun m => ?_) (by simpa using congrFun (congrFun h0 i) k)
  have := congrArg (PowerSeries.coeff m) (congrFun (congrFun hp i) k)
  rw [Matrix.map_apply, PowerSeries.coeff_map, Matrix.zero_apply, map_zero, Ideal.Quotient.eq_zero_iff_mem] at this
  exact this

theorem evAt_mem_pow (H : PowerSeries B) (j : ℕ) (hH : ∀ k < j, PowerSeries.coeff k H = 0) :
    evAt β hβ H ∈ Ideal.span {β ^ j} := by
  rw [evAt_trunc hβ H j, Finset.sum_eq_zero (fun k hk => by rw [hH k (Finset.mem_range.1 hk), zero_mul]),
    zero_add, Ideal.mem_span_singleton']
  exact ⟨_, mul_comm _ _⟩

end Ev
end Lift
end ArtinAllFieldsProofs.CoefficientLiftEvaluation
