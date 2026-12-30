import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.ExpLogSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.HasseDerivatives.Basic

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

open MvPowerSeries Finset AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

def addTaylorFun (f : MvPowerSeries (Fin 1) R) : MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R) :=
  fun t => seriesHasseDeriv (t 0) f

lemma addTaylorFun_coeff (f : MvPowerSeries (Fin 1) R) (t : Fin 1 →₀ ℕ) :
    coeff t (addTaylorFun f) = seriesHasseDeriv (t 0) f := rfl

def addTaylor : MvPowerSeries (Fin 1) R →+* MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R) where
  toFun := addTaylorFun
  map_one' := by
    ext t
    rw [addTaylorFun_coeff, coeff_one]
    by_cases h : t = 0
    · subst h
      simp [seriesHasseDeriv_zero]
    · have h0 : t 0 ≠ 0 := fun h' => h (Finsupp.ext fun i => by fin_cases i; simpa using h')
      rw [seriesHasseDeriv_one_pos _ (Nat.pos_of_ne_zero h0)]
      simp [h]
  map_mul' f g := by
    refine MvPowerSeries.ext fun t => ?_
    rw [addTaylorFun_coeff, coeff_mul,
      sum_antidiag t (fun a b => coeff a (addTaylorFun f) * coeff b (addTaylorFun g)),
      seriesHasseDeriv_mul]
    apply Finset.sum_congr rfl
    intro q _
    simp only [addTaylorFun_coeff, oneVarExponent_zero_apply]
  map_zero' := by
    ext t
    rw [addTaylorFun_coeff]
    simp
  map_add' f g := by
    ext t
    simp only [addTaylorFun_coeff, map_add]

lemma addTaylor_coeff (f : MvPowerSeries (Fin 1) R) (t : Fin 1 →₀ ℕ) :
    coeff t (addTaylor f) = seriesHasseDeriv (t 0) f := rfl

theorem addTaylor_const (f : MvPowerSeries (Fin 1) R) : constantCoeff (addTaylor f) = f := by
  rw [← coeff_zero_eq_constantCoeff_apply, addTaylor_coeff]
  simp [seriesHasseDeriv_zero]

theorem constantCoeff_subst_eq_constantCoeff₃ {σ τ : Type*} [Finite σ] {a : σ → MvPowerSeries τ R}
    (ha' : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha'
  have hf : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [hf]
  rw [← coe_substAlgHom ha, map_add, coe_substAlgHom, map_add,
    constantCoeff_subst_eq_zero ha ha' (f := f - C (constantCoeff f)) (by simp), add_zero, subst_C, constantCoeff_C]

end Ring

section Field

variable {K : Type} [Field K] [CharZero K]

def expScaledSeriesOneVar (c : K) : MvPowerSeries (Fin 1) K := fun t => c ^ (t 0) / ((t 0).factorial : K)

lemma expScaledSeriesOneVar_coeff (c : K) (t : Fin 1 →₀ ℕ) :
    coeff t (expScaledSeriesOneVar c) = c ^ (t 0) / ((t 0).factorial : K) := rfl

lemma choose_mul_pow_div_factorial (c : K) (a m : ℕ) :
    ((a + m).choose m : K) * (c ^ (a + m) / ((a + m).factorial : K)) =
      c ^ a / (a.factorial : K) * (c ^ m / (m.factorial : K)) := by
  have h : ((a + m).choose m : K) * (a.factorial : K) * (m.factorial : K) =
      ((a + m).factorial : K) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial a m
  have ha : (a.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← h, pow_add]
  have hc : ((a + m).choose m : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left m a)).ne'
  field_simp

theorem addTaylor_ex (c : K) :
    addTaylor (expScaledSeriesOneVar c) = C (expScaledSeriesOneVar c) * map (C : K →+* MvPowerSeries (Fin 1) K) (expScaledSeriesOneVar c) := by
  ext t : 1
  rw [addTaylor_coeff, coeff_C_mul, coeff_map]
  ext u : 1
  rw [seriesHasseDeriv_coeff, coeff_mul_C, expScaledSeriesOneVar_coeff, expScaledSeriesOneVar_coeff, expScaledSeriesOneVar_coeff]
  simp only [Finsupp.add_apply, oneVarExponent_zero_apply]
  exact choose_mul_pow_div_factorial c (u 0) (t 0)

theorem expScaledSeriesOneVar_eq (c : K) :
    expScaledSeriesOneVar c = PowerSeries.subst (X (0 : Fin 1) : MvPowerSeries (Fin 1) K)
      (PowerSeries.rescale c (PowerSeries.exp K)) := by
  ext I
  rw [exp_coeff, expScaledSeriesOneVar_coeff]

theorem expScaledSeriesOneVar_subst (q c : K) :
    subst (fun _ : Fin 1 => C q * (logOneAddSeries : MvPowerSeries (Fin 1) K)) (expScaledSeriesOneVar c) =
      expMulLog (q * c) := by
  have hs : HasSubst (fun _ : Fin 1 => C q * (logOneAddSeries : MvPowerSeries (Fin 1) K)) :=
    hasSubst_of_constantCoeff_zero fun _ => logOneAddSeries_smul_const q
  rw [expScaledSeriesOneVar_eq, PowerSeries.subst_def,
    subst_comp_subst_apply (PowerSeries.HasSubst.X (0 : Fin 1)).const hs]
  simp only [subst_X hs]
  rw [← PowerSeries.subst_def]
  exact subst_C_mul_logOneAddSeries_exp _ _

end Field

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps
