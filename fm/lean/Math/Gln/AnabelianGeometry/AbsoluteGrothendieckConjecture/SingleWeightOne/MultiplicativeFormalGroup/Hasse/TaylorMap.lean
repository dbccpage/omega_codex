import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.Linearity

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open MvPowerSeries Finset

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def onePlusXPow (I : Fin n →₀ ℕ) : MvPowerSeries (Fin n) R := ∏ i, (1 + X i) ^ (I i)

def invariantHasseDeriv (I : Fin n →₀ ℕ) (f : MvPowerSeries (Fin n) R) : MvPowerSeries (Fin n) R :=
  onePlusXPow I * mvHasseDerivCommRing I f

theorem onePlusXPow_add₂ (A B : Fin n →₀ ℕ) :
    (onePlusXPow (A + B) : MvPowerSeries (Fin n) R) = onePlusXPow A * onePlusXPow B := by
  simp only [onePlusXPow, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem onePlusXPow_zero₂ : (onePlusXPow 0 : MvPowerSeries (Fin n) R) = 1 := by
  simp [onePlusXPow]

theorem invariantHasseDeriv_mul (I : Fin n →₀ ℕ) (f g : MvPowerSeries (Fin n) R) :
    invariantHasseDeriv I (f * g) = ∑ x ∈ antidiagonal I, invariantHasseDeriv x.1 f * invariantHasseDeriv x.2 g := by
  rw [invariantHasseDeriv, mvHasseDerivCommRing_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, onePlusXPow_add₂, invariantHasseDeriv, invariantHasseDeriv]
  ring

theorem invariantHasseDeriv_add (I : Fin n →₀ ℕ) (f g : MvPowerSeries (Fin n) R) :
    invariantHasseDeriv I (f + g) = invariantHasseDeriv I f + invariantHasseDeriv I g := by
  rw [invariantHasseDeriv, mvHasseDerivCommRing_add, mul_add, invariantHasseDeriv, invariantHasseDeriv]

theorem invariantHasseDeriv_C_mul (I : Fin n →₀ ℕ) (c : R) (f : MvPowerSeries (Fin n) R) :
    invariantHasseDeriv I (C c * f) = C c * invariantHasseDeriv I f := by
  rw [invariantHasseDeriv, mvHasseDerivCommRing_C_mul, invariantHasseDeriv]
  ring

theorem invariantHasseDeriv_zero (f : MvPowerSeries (Fin n) R) : invariantHasseDeriv 0 f = f := by
  rw [invariantHasseDeriv, onePlusXPow_zero₂, mvHasseDerivCommRing_zero, one_mul]

theorem invariantHasseDeriv_one (I : Fin n →₀ ℕ) :
    invariantHasseDeriv I (1 : MvPowerSeries (Fin n) R) = if I = 0 then 1 else 0 := by
  rw [invariantHasseDeriv, mvHasseDerivCommRing_one]
  split_ifs with h
  · subst h; rw [onePlusXPow_zero₂, one_mul]
  · rw [mul_zero]

theorem constantCoeff_invariantHasseDeriv (I : Fin n →₀ ℕ) (f : MvPowerSeries (Fin n) R) :
    constantCoeff (invariantHasseDeriv I f) = coeff I f := by
  rw [invariantHasseDeriv, map_mul, ← coeff_zero_eq_constantCoeff_apply (mvHasseDerivCommRing I f), coeff_hs]
  simp [onePlusXPow, map_prod]

theorem mvHasseDerivCommRing_of_zero (I : Fin n →₀ ℕ) : mvHasseDerivCommRing I (0 : MvPowerSeries (Fin n) R) = 0 := by
  ext J
  simp [coeff_hs]

def mulTaylorSeries (f : MvPowerSeries (Fin n) R) : MvPowerSeries (Fin n) (MvPowerSeries (Fin n) R) :=
  fun I => invariantHasseDeriv I f

theorem coeff_mulTaylorSeries (I : Fin n →₀ ℕ) (f : MvPowerSeries (Fin n) R) :
    coeff I (mulTaylorSeries f) = invariantHasseDeriv I f := rfl

def mulTaylorRingHom : MvPowerSeries (Fin n) R →+* MvPowerSeries (Fin n) (MvPowerSeries (Fin n) R) where
  toFun := mulTaylorSeries
  map_one' := by
    classical
    ext I : 1
    rw [coeff_mulTaylorSeries, invariantHasseDeriv_one, coeff_one]
  map_mul' f g := by
    ext I : 1
    rw [coeff_mulTaylorSeries, coeff_mul, invariantHasseDeriv_mul]
    rfl
  map_zero' := by
    ext I : 1
    rw [coeff_mulTaylorSeries, map_zero, invariantHasseDeriv, mvHasseDerivCommRing_of_zero, mul_zero]
  map_add' f g := by
    ext I : 1
    rw [coeff_mulTaylorSeries, map_add, coeff_mulTaylorSeries, coeff_mulTaylorSeries]
    exact invariantHasseDeriv_add I f g

theorem coeff_mulTaylorRingHom (I : Fin n →₀ ℕ) (f : MvPowerSeries (Fin n) R) :
    coeff I (mulTaylorRingHom f) = invariantHasseDeriv I f := rfl

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
