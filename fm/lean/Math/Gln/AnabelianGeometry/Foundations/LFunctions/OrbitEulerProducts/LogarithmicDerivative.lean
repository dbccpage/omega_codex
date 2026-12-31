import Mathlib

namespace PadicSections
namespace G
namespace PowerSeriesDlog

open PowerSeries

variable {R : Type} [CommRing R]

noncomputable def dlog (U : (PowerSeries R)ˣ) : PowerSeries R :=
  X * derivative (R := R) (U : PowerSeries R) * ((U⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)

theorem dlog_mul (U V : (PowerSeries R)ˣ) : dlog (U * V) = dlog U + dlog V := by
  unfold dlog
  have hU := U.mul_inv
  have hV := V.mul_inv
  simp only [Units.val_mul, mul_inv_rev, Derivation.leibniz, smul_eq_mul]
  linear_combination (X * derivative (R := R) (V : PowerSeries R) * ((V⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) * hU +
    (X * derivative (R := R) (U : PowerSeries R) * ((U⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) * hV

theorem dlog_one : dlog (1 : (PowerSeries R)ˣ) = 0 := by
  simp [dlog]

noncomputable def dlogHom : (PowerSeries R)ˣ →* Multiplicative (PowerSeries R) where
  toFun U := Multiplicative.ofAdd (dlog U)
  map_one' := by simp [dlog_one]
  map_mul' U V := by simp [dlog_mul, ofAdd_add]

theorem dlog_zpow (U : (PowerSeries R)ˣ) (k : ℤ) : dlog (U ^ k) = k • dlog U := by
  have h := map_zpow (dlogHom (R := R)) U k
  have h2 := congrArg Multiplicative.toAdd h
  simpa [dlogHom, toAdd_zpow] using h2

theorem dlog_inv (U : (PowerSeries R)ˣ) : dlog U⁻¹ = - dlog U := by
  have h := dlog_mul U U⁻¹
  rw [mul_inv_cancel, dlog_one] at h
  linear_combination -h

theorem dlog_prod {ι : Type} (s : Finset ι) (f : ι → (PowerSeries R)ˣ) :
    dlog (∏ i ∈ s, f i) = ∑ i ∈ s, dlog (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dlog_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, dlog_mul, ih]

end PowerSeriesDlog
end G
end PadicSections
