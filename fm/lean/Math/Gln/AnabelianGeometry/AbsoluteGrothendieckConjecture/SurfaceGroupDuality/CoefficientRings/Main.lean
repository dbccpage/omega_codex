import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.CoefficientRings.UniversalCharacter

open scoped MvPowerSeries.WithPiTopology

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CoefficientRings
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isCoef_of_complete_ultrametric (R : Type) [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [Algebra ℤ_[p] R]
    [IsScalarTower ℤ_[p] ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R] : IsCoef p R := by
  refine ⟨inferInstance, inferInstance, inferInstance, ‹_›, inferInstance, ⟨?_⟩⟩
  have h : (fun q : ℤ_[p] × R => q.1 • q.2) = fun q => (algebraMap ℤ_[p] ℚ_[p] q.1) • q.2 :=
    funext fun q => (algebraMap_smul ℚ_[p] q.1 q.2).symm
  rw [h]
  have hc : Continuous (algebraMap ℤ_[p] ℚ_[p]) := by continuity
  exact (hc.comp continuous_fst).smul continuous_snd

theorem isCoef_mvPowerSeries (d : ℕ) : IsCoef p (MvPowerSeries (Fin d) ℤ_[p]) :=
  ⟨inferInstance, inferInstance, nonarchimedeanAddGroup_mvPowerSeries_padicInt p _, inferInstance, inferInstance, inferInstance⟩

def linearMapColumn (d : ℕ) (A : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) (i : Fin d) : Fin d → ℤ_[p] :=
  A fun j => if i = j then 1 else 0

theorem hasSubst_A (d : ℕ) (A : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    MvPowerSeries.HasSubst
      (fun i : Fin d => universalPadicCharacter p d (Multiplicative.ofAdd (linearMapColumn p d A i)) - 1) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero
    (fun i => by rw [map_sub, kap0_cc, map_one, sub_self])

def linearMapSubstHom (d : ℕ) (A : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    MvPowerSeries (Fin d) ℤ_[p] →ₐ[ℤ_[p]] MvPowerSeries (Fin d) ℤ_[p] :=
  MvPowerSeries.substAlgHom (hasSubst_A p d A)

theorem continuous_linearMapSubstHom (d : ℕ) (A : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    Continuous (linearMapSubstHom p d A) := by
  simp only [linearMapSubstHom, MvPowerSeries.coe_substAlgHom]
  exact subst_cont p (hasSubst_A p d A)

theorem linearMapSubstHom_binomialSeries (d : ℕ) (A : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) (i : Fin d)
    (c : ℤ_[p]) : linearMapSubstHom p d A (variableSubstHom p d i (PowerSeries.binomialSeries ℤ_[p] c)) =
      universalPadicCharacter p d (Multiplicative.ofAdd (c • linearMapColumn p d A i)) := by
  have hXi : linearMapSubstHom p d A (MvPowerSeries.X i) =
      universalPadicCharacter p d (Multiplicative.ofAdd (linearMapColumn p d A i)) - 1 :=
    MvPowerSeries.substAlgHom_X (hasSubst_A p d A) i
  have hX : linearMapSubstHom p d A (1 + MvPowerSeries.X i) =
      universalPadicCharacter p d (Multiplicative.ofAdd (linearMapColumn p d A i)) := by
    rw [map_add, map_one, hXi]
    ring
  have hc := (PadicInt.denseRange_natCast (p := p)).equalizer
    (g := fun c : ℤ_[p] => linearMapSubstHom p d A (variableSubstHom p d i (PowerSeries.binomialSeries ℤ_[p] c)))
    (h := fun c : ℤ_[p] => universalPadicCharacter p d (Multiplicative.ofAdd (c • linearMapColumn p d A i)))
    ((continuous_linearMapSubstHom p d A).comp ((continuous_variableSubstHom p d i).comp (bin_cont p)))
    ((kap0_cont p d).comp (continuous_ofAdd.comp (continuous_id.smul continuous_const)))
    (funext fun n => by
      show linearMapSubstHom p d A (variableSubstHom p d i (PowerSeries.binomialSeries ℤ_[p] (n : ℤ_[p]))) =
        universalPadicCharacter p d (Multiplicative.ofAdd ((n : ℤ_[p]) • linearMapColumn p d A i))
      rw [variableSubstHom_binomialSeries_natCast, map_pow, hX, Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow])
  exact congrFun hc c

theorem theta_kap (d : ℕ) (A : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) (b : Fin d → ℤ_[p]) :
    linearMapSubstHom p d A (universalPadicCharacter p d (Multiplicative.ofAdd b)) =
      universalPadicCharacter p d (Multiplicative.ofAdd (A b)) := by
  rw [kap0_apply, map_prod]
  simp_rw [linearMapSubstHom_binomialSeries]
  rw [← map_prod, ← ofAdd_sum]
  exact congrArg (fun x => universalPadicCharacter p d (Multiplicative.ofAdd x))
    (LinearMap.pi_apply_eq_sum_univ A b).symm

theorem coefficientProperties_padic : CoefficientProperties p := by
  refine ⟨fun R _ _ _ _ _ _ => isCoef_of_complete_ultrametric p R,
    fun d => ⟨isCoef_mvPowerSeries p d, (universalPadicCharacter p d).toHomUnits, ?_, ?_, ?_⟩⟩
  · simp only [MonoidHom.coe_toHomUnits]
    exact kap0_cont p d
  · intro i
    rw [MonoidHom.coe_toHomUnits]
    exact kap0_X p d i
  · intro A
    refine ⟨linearMapSubstHom p d A, continuous_linearMapSubstHom p d A, fun b => ?_⟩
    rw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits]
    exact theta_kap p d A b

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CoefficientRings
