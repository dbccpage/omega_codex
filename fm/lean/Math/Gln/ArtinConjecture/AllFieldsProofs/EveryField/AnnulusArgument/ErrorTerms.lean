import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.CoefficientLift
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open IsLocalRing ArtinAllFields.EF.EveryFieldAutomorphy

section Err
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {O B : Type} [CommRing O] [CommRing B] [Algebra O B]
  [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] {β : B} (hβ : β ∈ maximalIdeal B)

def yB (y : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p))) : (Matrix (Fin (n + 1)) (Fin (n + 1)) B) :=
  y.map fun F => evAt β hβ (liftPowerSeriesCoeffwise F)

theorem annulusLift_eq_map_coeffwise (y : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p))) :
    yB hβ y = (y.map (liftPowerSeriesCoeffwise (B := B))).map (evAt β hβ) := rfl

theorem matrixLift_sub_one_mem {y : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p))}
    (hy : y.map PowerSeries.constantCoeff = 1) : EntIn (Ideal.span {β}) (yB hβ y - 1) := by
  intro i k
  have h0 := congrFun (congrFun hy i) k
  rw [Matrix.map_apply, Matrix.one_apply] at h0
  rw [Matrix.sub_apply, Matrix.one_apply, yB, Matrix.map_apply]
  have h1 := evAt_sub_const_mem hβ (liftPowerSeriesCoeffwise (B := B) (y i k))
  rw [constantCoeff_coeffLift, h0] at h1
  split_ifs at h1 ⊢ <;> simpa [ZMod.val_one] using h1

theorem matrixLift_one : yB hβ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p))) = 1 := by
  ext i k
  rw [yB, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · rw [show liftPowerSeriesCoeffwise (1 : PowerSeries (ZMod p)) = (1 : PowerSeries B) by
      ext m; rw [coeff_coeffLift, PowerSeries.coeff_one, PowerSeries.coeff_one]; split_ifs <;> simp [ZMod.val_one]]
    exact map_one _
  · rw [show liftPowerSeriesCoeffwise (0 : PowerSeries (ZMod p)) = (0 : PowerSeries B) by ext m; simp [coeff_coeffLift]]
    exact map_zero _

variable [CharP (B ⧸ Ideal.span {(p : B)}) p]

theorem map_coeffLift_mod_prime (y : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p))) :
    (y.map (liftPowerSeriesCoeffwise (B := B))).map (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : B)}))) =
      y.map (PowerSeries.map (ZMod.castHom (dvd_refl p) (B ⧸ Ideal.span {(p : B)}))) := by
  ext i k; simp [coeffLift_mod_prime]

theorem constantCoeff_map_coeffLift {y : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p))}
    (hy : y.map PowerSeries.constantCoeff = 1) : (y.map (liftPowerSeriesCoeffwise (B := B))).map PowerSeries.constantCoeff = 1 := by
  ext i k
  have h0 := congrFun (congrFun hy i) k
  rw [Matrix.map_apply, Matrix.one_apply] at h0
  rw [Matrix.map_apply, Matrix.map_apply, constantCoeff_coeffLift, h0, Matrix.one_apply]
  split_ifs <;> simp [ZMod.val_one]

theorem matrixLift_mul_mod {a b c : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p))} (e : a = b * c)
    (ha : a.map PowerSeries.constantCoeff = 1) (hb : b.map PowerSeries.constantCoeff = 1)
    (hc : c.map PowerSeries.constantCoeff = 1) :
    EntIn (Ideal.span {(p : B) * β}) (yB hβ a - yB hβ b * yB hβ c) := by
  set D := a.map (liftPowerSeriesCoeffwise (B := B)) - b.map liftPowerSeriesCoeffwise * c.map liftPowerSeriesCoeffwise
  have hD : yB hβ a - yB hβ b * yB hβ c = D.map (evAt β hβ) := by
    change _ = (evAt β hβ).toRingHom.mapMatrix D
    simp only [D, map_sub, map_mul]; rfl
  rw [hD]
  refine ent_evAt_mem_pβ hβ D ?_ ?_
  · change (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : B)}))).mapMatrix D = 0
    simp only [D, map_sub, map_mul]
    change (a.map liftPowerSeriesCoeffwise).map _ - (b.map liftPowerSeriesCoeffwise).map _ * (c.map liftPowerSeriesCoeffwise).map _ = 0
    rw [map_coeffLift_mod_prime, map_coeffLift_mod_prime, map_coeffLift_mod_prime, e, Matrix.map_mul, sub_self]
  · change (PowerSeries.constantCoeff (R := B)).mapMatrix D = 0
    simp only [D, map_sub, map_mul]
    change (a.map liftPowerSeriesCoeffwise).map _ - (b.map liftPowerSeriesCoeffwise).map _ * (c.map liftPowerSeriesCoeffwise).map _ = 0
    rw [constantCoeff_map_coeffLift ha, constantCoeff_map_coeffLift hb, constantCoeff_map_coeffLift hc, mul_one, sub_self]

theorem matrixLift_mul_transpose_mod {a b : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p))} (e : a * b.transpose = 1)
    (ha : a.map PowerSeries.constantCoeff = 1) (hb : b.map PowerSeries.constantCoeff = 1) :
    EntIn (Ideal.span {(p : B) * β}) (yB hβ a * (yB hβ b).transpose - 1) := by
  have hbt : b.transpose.map PowerSeries.constantCoeff = 1 := by rw [Matrix.transpose_map, hb, Matrix.transpose_one]
  have ht : (yB hβ b).transpose = yB hβ b.transpose := by rw [yB, yB, Matrix.transpose_map]
  rw [ht]
  set D := a.map (liftPowerSeriesCoeffwise (B := B)) * b.transpose.map liftPowerSeriesCoeffwise - 1
  have hD : yB hβ a * yB hβ b.transpose - 1 = D.map (evAt β hβ) := by
    change _ = (evAt β hβ).toRingHom.mapMatrix D
    simp only [D, map_sub, map_mul, map_one]; rfl
  rw [hD]
  refine ent_evAt_mem_pβ hβ D ?_ ?_
  · change (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : B)}))).mapMatrix D = 0
    simp only [D, map_sub, map_mul, map_one]
    change (a.map liftPowerSeriesCoeffwise).map _ * (b.transpose.map liftPowerSeriesCoeffwise).map _ - 1 = 0
    rw [map_coeffLift_mod_prime, map_coeffLift_mod_prime, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), sub_self]
  · change (PowerSeries.constantCoeff (R := B)).mapMatrix D = 0
    simp only [D, map_sub, map_mul, map_one]
    change (a.map liftPowerSeriesCoeffwise).map _ * (b.transpose.map liftPowerSeriesCoeffwise).map _ - 1 = 0
    rw [constantCoeff_map_coeffLift ha, constantCoeff_map_coeffLift hbt, mul_one, sub_self]

end Err
end ArtinAllFieldsProofs.CoefficientLiftEvaluation
