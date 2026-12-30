import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.CoefficientRings.PowerSeriesTopology

open scoped MvPowerSeries.WithPiTopology

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CoefficientRings
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem coeffRing_hasSubst_X (d : ℕ) (i : Fin d) :
    MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X i : MvPowerSeries (Fin d) ℤ_[p])) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)

def variableSubstHom (d : ℕ) (i : Fin d) : MvPowerSeries Unit ℤ_[p] →ₐ[ℤ_[p]] MvPowerSeries (Fin d) ℤ_[p] :=
  MvPowerSeries.substAlgHom (coeffRing_hasSubst_X p d i)

theorem continuous_variableSubstHom (d : ℕ) (i : Fin d) : Continuous (variableSubstHom p d i) := by
  simp only [variableSubstHom, MvPowerSeries.coe_substAlgHom]
  exact subst_cont p (coeffRing_hasSubst_X p d i)

theorem variableSubstHom_X (d : ℕ) (i : Fin d) : variableSubstHom p d i (MvPowerSeries.X ()) = MvPowerSeries.X i :=
  MvPowerSeries.substAlgHom_X (coeffRing_hasSubst_X p d i) ()

theorem variableSubstHom_binomialSeries_natCast (d : ℕ) (i : Fin d) (n : ℕ) :
    variableSubstHom p d i (PowerSeries.binomialSeries ℤ_[p] (n : ℤ_[p])) = (1 + MvPowerSeries.X i) ^ n := by
  rw [PowerSeries.binomialSeries_nat]
  rw [map_pow, map_add, map_one]
  exact congrArg (fun y => (1 + y) ^ n) (variableSubstHom_X p d i)

theorem constantCoeff_variableSubstHom_binomialSeries (d : ℕ) (i : Fin d) (a : ℤ_[p]) :
    MvPowerSeries.constantCoeff (variableSubstHom p d i (PowerSeries.binomialSeries ℤ_[p] a)) = 1 := by
  have h0 : MvPowerSeries.constantCoeff
      ((PowerSeries.binomialSeries ℤ_[p] a : MvPowerSeries Unit ℤ_[p]) - 1) = 0 := by
    rw [map_sub, map_one]
    exact sub_eq_zero.2 (PowerSeries.binomialSeries_constantCoeff (A := ℤ_[p]) a)
  have h1 := MvPowerSeries.constantCoeff_subst_eq_zero (coeffRing_hasSubst_X p d i) (fun _ => by simp) h0
  have h2 : (PowerSeries.binomialSeries ℤ_[p] a : MvPowerSeries Unit ℤ_[p]) =
      ((PowerSeries.binomialSeries ℤ_[p] a : MvPowerSeries Unit ℤ_[p]) - 1) + 1 := by ring
  rw [h2, map_add, map_one, map_add, map_one]
  simp only [variableSubstHom, MvPowerSeries.coe_substAlgHom]
  rw [h1, zero_add]

def universalPadicCharacter (d : ℕ) : Multiplicative (Fin d → ℤ_[p]) →* MvPowerSeries (Fin d) ℤ_[p] where
  toFun b := ∏ i, variableSubstHom p d i (PowerSeries.binomialSeries ℤ_[p] (Multiplicative.toAdd b i))
  map_one' := by simp
  map_mul' b c := by
    simp only [toAdd_mul, Pi.add_apply, PowerSeries.binomialSeries_add, map_mul]
    exact Finset.prod_mul_distrib

theorem kap0_apply (d : ℕ) (b : Fin d → ℤ_[p]) :
    universalPadicCharacter p d (Multiplicative.ofAdd b) =
      ∏ i, variableSubstHom p d i (PowerSeries.binomialSeries ℤ_[p] (b i)) := rfl

theorem kap0_cont (d : ℕ) : Continuous (universalPadicCharacter p d) := by
  show Continuous fun b : Multiplicative (Fin d → ℤ_[p]) =>
    ∏ i, variableSubstHom p d i (PowerSeries.binomialSeries ℤ_[p] (Multiplicative.toAdd b i))
  exact continuous_finsetProd _ fun i _ =>
    (continuous_variableSubstHom p d i).comp ((bin_cont p).comp ((continuous_apply i).comp continuous_toAdd))

theorem kap0_single (d : ℕ) (i : Fin d) (c : ℤ_[p]) :
    universalPadicCharacter p d (Multiplicative.ofAdd (Pi.single i c)) =
      variableSubstHom p d i (PowerSeries.binomialSeries ℤ_[p] c) := by
  rw [kap0_apply]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem kap0_X (d : ℕ) (i : Fin d) :
    universalPadicCharacter p d (Multiplicative.ofAdd (Pi.single i 1)) = 1 + MvPowerSeries.X i := by
  rw [kap0_single]
  have h := variableSubstHom_binomialSeries_natCast p d i 1
  rw [Nat.cast_one, pow_one] at h
  exact h

theorem kap0_cc (d : ℕ) (b : Multiplicative (Fin d → ℤ_[p])) :
    MvPowerSeries.constantCoeff (universalPadicCharacter p d b) = 1 := by
  show MvPowerSeries.constantCoeff
    (∏ i, variableSubstHom p d i (PowerSeries.binomialSeries ℤ_[p] (Multiplicative.toAdd b i))) = 1
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ => constantCoeff_variableSubstHom_binomialSeries p d i _

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CoefficientRings
