import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.HasseDerivatives.Basic

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy

open MvPowerSeries Finset

noncomputable section

variable {R : Type*} [CommRing R]

def oneAddXSeries : MvPowerSeries (Fin 1) R := 1 + X 0

def hasseMulTaylorFun (f : MvPowerSeries (Fin 1) R) :
    MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R) :=
  fun t => oneAddXSeries ^ (t 0) * seriesHasseDeriv (t 0) f

lemma hasseMulTaylorFun_coeff (f : MvPowerSeries (Fin 1) R) (t : Fin 1 →₀ ℕ) :
    coeff t (hasseMulTaylorFun f) = oneAddXSeries ^ (t 0) * seriesHasseDeriv (t 0) f := rfl

def hasseMulTaylor : MvPowerSeries (Fin 1) R →+* MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R) where
  toFun := hasseMulTaylorFun
  map_one' := by
    ext t
    rw [hasseMulTaylorFun_coeff, coeff_one]
    by_cases h : t = 0
    · subst h
      simp [seriesHasseDeriv_zero]
    · have h0 : t 0 ≠ 0 := fun h' => h (Finsupp.ext fun i => by fin_cases i; simpa using h')
      rw [seriesHasseDeriv_one_pos _ (Nat.pos_of_ne_zero h0)]
      simp [h]
  map_mul' f g := by
    refine MvPowerSeries.ext fun t => ?_
    rw [hasseMulTaylorFun_coeff, coeff_mul,
      sum_antidiag t (fun a b => coeff a (hasseMulTaylorFun f) * coeff b (hasseMulTaylorFun g)),
      seriesHasseDeriv_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    simp only [hasseMulTaylorFun_coeff, oneVarExponent_zero_apply]
    rw [← hq, pow_add]
    ring
  map_zero' := by
    ext t
    rw [hasseMulTaylorFun_coeff]
    simp
  map_add' f g := by
    ext t
    simp only [hasseMulTaylorFun_coeff, map_add, mul_add]

lemma De'_coeff (f : MvPowerSeries (Fin 1) R) (t : Fin 1 →₀ ℕ) :
    coeff t (hasseMulTaylor f) = oneAddXSeries ^ (t 0) * seriesHasseDeriv (t 0) f := rfl

lemma De'_coeff_single (f : MvPowerSeries (Fin 1) R) (m : ℕ) :
    coeff (Finsupp.single 0 m) (hasseMulTaylor f) = oneAddXSeries ^ m * seriesHasseDeriv m f := by
  rw [De'_coeff]
  simp

theorem De'_constantCoeff (f : MvPowerSeries (Fin 1) R) :
    constantCoeff (hasseMulTaylor f) = f := by
  rw [← coeff_zero_eq_constantCoeff_apply, De'_coeff]
  simp [seriesHasseDeriv_zero]

theorem De'_X :
    hasseMulTaylor (X 0 : MvPowerSeries (Fin 1) R) = C (X 0) + C oneAddXSeries * X 0 := by
  refine MvPowerSeries.ext fun t => ?_
  obtain ⟨n, rfl⟩ : ∃ n, t = oneVarExponent n := ⟨t 0, (oneVarExponent_apply t).symm⟩
  rw [De'_coeff, oneVarExponent_zero_apply, map_add, coeff_C_mul, coeff_X, coeff_C, X_def (R := R),
    seriesHasseDeriv_monomial]
  rcases n with _ | _ | n
  · have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [oneVarExponent, h01]
  · simp [oneVarExponent]
  · rw [Nat.choose_eq_zero_of_lt (show 1 < n + 1 + 1 by omega)]
    simp [oneVarExponent]

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy
