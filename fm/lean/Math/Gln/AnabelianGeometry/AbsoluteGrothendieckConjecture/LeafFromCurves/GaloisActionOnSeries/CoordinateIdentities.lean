import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.GaloisActionOnSeries.SemilinearAction

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultivariableSenOperator.Leaf MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} (D : FormalLogarithmData S)

theorem at_act_eq (σ : G) (f : S.PS) : D.act σ f = subst D.l (S.semilinearActPowerSeries σ (subst D.li f)) := rfl

theorem hasSubst_semilinearAct_inverseLog (σ : G) : HasSubst (fun i => S.semilinearActPowerSeries σ (D.li i)) :=
  hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_semilinearActPowerSeries, D.inverse_constantCoeff, smul_zero]

def galoisImageCoordinate (σ : G) (i : Fin S.g) : S.PS := subst D.l (S.semilinearActPowerSeries σ (D.li i))

theorem constantCoeff_galoisImageCoordinate (σ : G) (i : Fin S.g) : constantCoeff (galoisImageCoordinate D σ i) = 0 := by
  rw [galoisImageCoordinate, constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_curveLog D) (constantCoeff_formalLog₂ D), constantCoeff_semilinearActPowerSeries, D.inverse_constantCoeff, smul_zero]

theorem hasSubst_galoisImageCoordinate (σ : G) : HasSubst (galoisImageCoordinate D σ) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_galoisImageCoordinate D σ)

theorem at_act_X (σ : G) (i : Fin S.g) : D.act σ (X i) = galoisImageCoordinate D σ i := by
  rw [at_act_eq, subst_X (hasSubst_curveLogInv D)]
  rfl

theorem at_act_subst (σ : G) (f : S.PS) : D.act σ f = subst (galoisImageCoordinate D σ) (powerSeriesCoeffAction S σ f) := by
  rw [at_act_eq, semilinearActPowerSeries_subst S σ (hasSubst_curveLogInv D),
    subst_comp_subst_apply (hasSubst_semilinearAct_inverseLog D σ) (hasSubst_curveLog D)]
  rfl

theorem at_act_coeffs (σ : G) (f : S.PS) : D.act σ f = subst (fun i : Fin S.g => D.act σ (X i))
    ((fun I : Fin S.g →₀ ℕ => σ • coeff I f : MvPowerSeries (Fin S.g) Cp)) := by
  simp_rw [at_act_X]
  rw [at_act_subst]
  rfl

def at_actHom (σ : G) : S.PS →+* S.PS :=
  (substAlgHom (hasSubst_galoisImageCoordinate D σ)).toRingHom.comp (powerSeriesCoeffAction S σ)

theorem at_actHom_apply (σ : G) (f : S.PS) : at_actHom D σ f = D.act σ f := by
  rw [at_act_subst]
  simp [at_actHom, coe_substAlgHom]

theorem at_act_C (σ : G) (c : Cp) : D.act σ (C c) = C (σ • c) := by
  rw [at_act_subst, powerSeriesCoeffAction, map_C, subst_C]
  rfl

theorem at_act_mul (σ τ : G) (f : S.PS) : D.act σ (D.act τ f) = D.act (σ * τ) f := by
  simp only [at_act_eq, subst_curveLogInv_subst_curveLog D]
  rw [semilinearActPowerSeries_comp]

theorem at_act_one (f : S.PS) : D.act 1 f = f := by
  rw [at_act_eq, semilinearActPowerSeries_one₃, subst_curveLog_subst_curveLogInv]

theorem at_cc_act (σ : G) (f : S.PS) : constantCoeff (D.act σ f) = σ • constantCoeff f := by
  rw [at_act_eq, constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_curveLog D) (constantCoeff_formalLog₂ D), constantCoeff_semilinearActPowerSeries,
    constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_curveLogInv D) D.inverse_constantCoeff]

theorem subst_curveLog_C_mul (c : Cp) (h : S.PS) : subst D.l (C c * h) = C c * subst D.l h := by
  rw [subst_mul (hasSubst_curveLog D), subst_C]

theorem formalLogarithm_act_ds (hds : D.Pds) (σ : G) (f : S.PS) :
    D.act σ (D.ds f) = C (S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * D.ds (D.act σ f) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = subst D.l g := ⟨subst D.li f, (subst_curveLog_subst_curveLogInv D f).symm⟩
  rw [hds.1]
  simp only [at_act_eq, subst_curveLogInv_subst_curveLog D]
  rw [hds.1, pderiv_semilinearActPowerSeries, subst_curveLog_C_mul, ← mul_assoc, ← map_mul, ← map_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, map_one, one_mul]

theorem pSeries_eq_subst_rescale_inverseLog (i : Fin S.g) :
    D.pp i = subst D.l (rescale (fun _ : Fin S.g => (p : Cp)) (D.li i)) := by
  rw [FormalLogarithmData.pp, subst_C_mul_log_eq_subst_rescale]

theorem hasSubst_rescale_inverseLog : HasSubst (fun i => rescale (fun _ : Fin S.g => (p : Cp)) (D.li i)) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
      D.inverse_constantCoeff, mul_zero]

theorem subst_pSeries_eq_subst_rescale_subst (f : S.PS) :
    subst D.pp f = subst D.l (rescale (fun _ : Fin S.g => (p : Cp)) (subst D.li f)) := by
  rw [at_rescale_subst S _ (hasSubst_curveLogInv D), subst_comp_subst_apply (hasSubst_rescale_inverseLog D) (hasSubst_curveLog D)]
  congr 1
  funext i
  rw [pSeries_eq_subst_rescale_inverseLog]

theorem formalLogarithm_act_subst_pSeries (σ : G) (f : S.PS) : D.act σ (subst D.pp f) = subst D.pp (D.act σ f) := by
  have hp : σ • (p : Cp) = p := by
    rw [← MulSemiringAction.toRingHom_apply G Cp σ, map_natCast]
  rw [subst_pSeries_eq_subst_rescale_subst, subst_pSeries_eq_subst_rescale_subst]
  simp only [at_act_eq, subst_curveLogInv_subst_curveLog D]
  rw [semilinearActPowerSeries_rescale S σ _ hp]

theorem formalLogarithm_act_ua (σ : G) (a : padicRationalSpace p S.h) : D.act σ (D.ua a) = D.ua (S.act σ a) := by
  simp only [at_act_eq, FormalLogarithmData.ua, subst_curveLogInv_subst_curveLog D, semilinearActPowerSeries_expLin]

theorem at_k_eq (n : ℕ) (x : S.Ainf) :
    D.k n x = subst D.l (rescale (fun _ : Fin S.g => (p : Cp) ^ n) (ainfExpMap S x)) := by
  rw [FormalLogarithmData.k, subst_C_mul_log_eq_subst_rescale]

theorem at_act_k (n : ℕ) (σ : G) (x : S.Ainf) :
    D.k n (ainfAction S σ x) = D.act σ (D.k n x) := by
  have hp : σ • ((p : Cp) ^ n) = (p : Cp) ^ n := by
    rw [← MulSemiringAction.toRingHom_apply G Cp σ, map_pow, map_natCast]
  rw [at_k_eq, at_k_eq, at_act_eq, subst_curveLogInv_subst_curveLog, at_Psi_act, semilinearActPowerSeries_rescale S σ _ hp]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
