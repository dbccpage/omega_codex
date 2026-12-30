import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Basic

namespace AbsoluteGrothendieck.W71.EigensectionDuality₂
open AbsoluteGrothendieck.L0 PowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

theorem sesquilinear_coeff_X_mul_derivative (f : PowerSeries CC) (n : ℕ) :
    coeff n (X * derivative (R := CC) f) = (n : CC) * coeff n f := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem rescale_neg_one_X_mul_derivative (f : PowerSeries CC) :
    rescale (-1 : CC) (X * derivative (R := CC) f) = X * derivative (R := CC) (rescale (-1 : CC) f) := by
  ext n
  rw [coeff_rescale, sesquilinear_coeff_X_mul_derivative, sesquilinear_coeff_X_mul_derivative, coeff_rescale]
  ring

variable {V : Type} [AddCommGroup V] [Module (PowerSeries CC) V]

def thetaDefect (F : V → V → PowerSeries CC) (Θ : V → V) (v v' : V) : PowerSeries CC :=
  X * derivative (R := CC) (F v v') + F v v' - F (Θ v) v' - F v (Θ v')

section
variable (F : V → V → PowerSeries CC) (Θ : V → V)
    (hA1 : ∀ v1 v2 v', F (v1 + v2) v' = F v1 v' + F v2 v')
    (hA2 : ∀ v v1 v2, F v (v1 + v2) = F v v1 + F v v2)
    (hS1 : ∀ (a : PowerSeries CC) v v', F (a • v) v' = a * F v v')
    (hS2 : ∀ (a : PowerSeries CC) v v', F v (a • v') = rescale (-1 : CC) a * F v v')
    (hT1 : ∀ v1 v2, Θ (v1 + v2) = Θ v1 + Θ v2)
    (hT2 : ∀ (a : PowerSeries CC) v, Θ (a • v) = (X * derivative (R := CC) a) • v + a • Θ v)
include hA1 hA2 hS1 hS2 hT1 hT2

theorem Q_add1 (v1 v2 v' : V) : thetaDefect F Θ (v1 + v2) v' = thetaDefect F Θ v1 v' + thetaDefect F Θ v2 v' := by
  simp only [thetaDefect, hA1, hT1, map_add, mul_add]
  ring

theorem Q_smul1 (a : PowerSeries CC) (v v' : V) : thetaDefect F Θ (a • v) v' = a * thetaDefect F Θ v v' := by
  simp only [thetaDefect, hT2, hA1, hS1, Derivation.leibniz, smul_eq_mul]
  ring

theorem Q_add2 (v v1 v2 : V) : thetaDefect F Θ v (v1 + v2) = thetaDefect F Θ v v1 + thetaDefect F Θ v v2 := by
  simp only [thetaDefect, hA2, hT1, map_add, mul_add]
  ring

theorem Q_smul2 (a : PowerSeries CC) (v v' : V) :
    thetaDefect F Θ v (a • v') = rescale (-1 : CC) a * thetaDefect F Θ v v' := by
  simp only [thetaDefect, hT2, hA2, hS2, Derivation.leibniz, smul_eq_mul]
  rw [rescale_neg_one_X_mul_derivative]
  ring

theorem thetaDefect_sum_smul_eq_zero {ι : Type} [Fintype ι] (κ : ι → V) (hκ : ∀ l l', thetaDefect F Θ (κ l) (κ l') = 0)
    (a b : ι → PowerSeries CC) : thetaDefect F Θ (∑ l, a l • κ l) (∑ l, b l • κ l) = 0 := by
  classical
  have z1 : ∀ v', thetaDefect F Θ 0 v' = 0 := fun v' => by
    simpa using Q_smul1 F Θ hA1 hA2 hS1 hS2 hT1 hT2 0 0 v'
  have z2 : ∀ v, thetaDefect F Θ v 0 = 0 := fun v => by
    simpa using Q_smul2 F Θ hA1 hA2 hS1 hS2 hT1 hT2 0 v 0
  have h1 : ∀ (s : Finset ι) v', thetaDefect F Θ (∑ l ∈ s, a l • κ l) v' = ∑ l ∈ s, a l * thetaDefect F Θ (κ l) v' := by
    intro s v'
    induction s using Finset.induction_on with
    | empty => simpa using z1 v'
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Q_add1 F Θ hA1 hA2 hS1 hS2 hT1 hT2,
        Q_smul1 F Θ hA1 hA2 hS1 hS2 hT1 hT2, ih]
  have h2 : ∀ (s : Finset ι) v, thetaDefect F Θ v (∑ l ∈ s, b l • κ l) =
      ∑ l ∈ s, rescale (-1 : CC) (b l) * thetaDefect F Θ v (κ l) := by
    intro s v
    induction s using Finset.induction_on with
    | empty => simpa using z2 v
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Q_add2 F Θ hA1 hA2 hS1 hS2 hT1 hT2,
        Q_smul2 F Θ hA1 hA2 hS1 hS2 hT1 hT2, ih]
  rw [h1]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [h2, Finset.sum_eq_zero fun l' _ => by rw [hκ, mul_zero], mul_zero]

end

theorem sesquilinear_rescale_C (a c : CC) : rescale a (C c) = C c := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

theorem ode_of_thetaDefect_eq_zero (F : V → V → PowerSeries CC) (Θ : V → V)
    (hS1 : ∀ (a : PowerSeries CC) v v', F (a • v) v' = a * F v v')
    (hS2 : ∀ (a : PowerSeries CC) v v', F v (a • v') = rescale (-1 : CC) a * F v v')
    {w w' : V} {x x' : CC} (hw : Θ w = (1 + C x * X) • w) (hw' : Θ w' = (1 + C x' * X) • w')
    (hQ : thetaDefect F Θ w w' = 0) :
    X * derivative (R := CC) (F w w') = (1 + C (x - x') * X) * F w w' := by
  simp only [thetaDefect, hw, hw', hS1, hS2, map_add, map_one, map_mul, sesquilinear_rescale_C, rescale_X, map_neg] at hQ
  rw [map_sub]
  linear_combination hQ

theorem sum_smul_koszul_single {R : ℕ} (w d : Fin R → PowerSeries CC) (r : Fin R) :
    ∑ l, w l • (d r • (Pi.single l 1 : Fin R → PowerSeries CC) - d l • Pi.single r 1) =
      d r • w - (∑ l, w l * d l) • (Pi.single r 1 : Fin R → PowerSeries CC) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · simp [mul_ite, mul_comm]
  · exact Finset.sum_congr rfl fun l _ => by ring

end
end AbsoluteGrothendieck.W71.EigensectionDuality₂
