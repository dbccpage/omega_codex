import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.SenDataStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.ChainRule

namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.U MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem cg_subst_rescale {CC : Type} [CommRing CC] {h : ℕ} (g : Fin h → PowerSeries CC)
    (hg : ∀ i, PowerSeries.constantCoeff (g i) = 0) (z : Fin h → CC) (F : MvPowerSeries (Fin h) CC) :
    MvPowerSeries.subst g (MvPowerSeries.rescale z F) =
      MvPowerSeries.subst (fun i => PowerSeries.C (z i) * g i) F := by
  have hA : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg
  rw [MvPowerSeries.rescale_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.smul_X z) hA]
  congr 1
  funext i
  show MvPowerSeries.subst g (z i • (MvPowerSeries.X i : MvPowerSeries (Fin h) CC)) = _
  rw [MvPowerSeries.subst_smul hA, MvPowerSeries.subst_X hA, smul_eq_C_mul]
  rfl

theorem cg_shift_coeff {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) (I : Fin h →₀ ℕ) :
    MvPowerSeries.coeff I (shift p ζ f) =
      (∏ i, ζ i ^ I i) * MvPowerSeries.coeff I (taylorSeriesAtPoint (fun i => ζ i - 1) f) := by
  show (∑' J : Fin h →₀ ℕ, MvPowerSeries.coeff J f *
      ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * (ζ i - 1) ^ (J i - I i) * ζ i ^ I i) =
    (∏ i, ζ i ^ I i) * AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt (fun i => ζ i - 1) f I
  unfold AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt
  rw [← tsum_mul_left]
  congr 1
  funext J
  rw [Finset.prod_mul_distrib]
  ring

theorem cg_shift_map {CC : Type} [CommRing CC] {h : ℕ} (io : ℂ_[p] →+* CC) (ζ : Fin h → ℂ_[p])
    (f : padicComplexPowerSeries p h) :
    MvPowerSeries.map io (shift p ζ f) =
      MvPowerSeries.rescale (fun i => io (ζ i)) (MvPowerSeries.map io (taylorSeriesAtPoint (fun i => ζ i - 1) f)) := by
  ext I
  rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, cg_shift_coeff,
    map_mul, map_prod, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [map_pow]

theorem onS_eq_subst_taylorShift {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}
    (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) :
    onS io β (shift p ζ f) = MvPowerSeries.subst
      (fun i => PowerSeries.C (io (ζ i)) * (es (β (Pi.single i 1)) - 1))
      (MvPowerSeries.map io (taylorSeriesAtPoint (fun i => ζ i - 1) f)) := by
  unfold onS
  rw [cg_shift_map, cg_subst_rescale]
  intro i
  rw [map_sub, AbsoluteGrothendieck.W71.Sn.chainRule_constantCoeff_es, map_one, sub_self]

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
