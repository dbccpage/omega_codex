import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LogarithmCoordinates.LinearParts

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultivariableSenOperator.Leaf MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem coeff_semilinearActPowerSeries₃ (σ : G) (f : S.PS) (I : Fin S.g →₀ ℕ) :
    coeff I (S.semilinearActPowerSeries σ f) = S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I f := rfl

theorem constantCoeff_semilinearActPowerSeries (σ : G) (f : S.PS) : constantCoeff (S.semilinearActPowerSeries σ f) = σ • constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_semilinearActPowerSeries₃, ← coeff_zero_eq_constantCoeff_apply]
  simp

theorem semilinearActPowerSeries_comp (σ τ : G) (f : S.PS) :
    S.semilinearActPowerSeries σ (S.semilinearActPowerSeries τ f) = S.semilinearActPowerSeries (σ * τ) f := by
  ext I
  rw [coeff_semilinearActPowerSeries₃, coeff_semilinearActPowerSeries₃, coeff_semilinearActPowerSeries₃, smul_mul', smul_pow', ι_fix, smul_smul,
    ← mul_assoc, ← mul_pow, ← map_mul, ← Units.val_mul, ← map_mul]

theorem semilinearActPowerSeries_one₃ (f : S.PS) : S.semilinearActPowerSeries 1 f = f := by
  ext I
  rw [coeff_semilinearActPowerSeries₃, map_one, Units.val_one, map_one, one_pow, one_mul, one_smul]

theorem semilinearActPowerSeries_C₃ (σ : G) (c : Cp) : S.semilinearActPowerSeries σ (C c) = C (σ • c) := by
  ext I
  rw [coeff_semilinearActPowerSeries₃, coeff_C, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem semilinearActPowerSeries_rescale (σ : G) (c : Cp) (hc : σ • c = c) (f : S.PS) :
    S.semilinearActPowerSeries σ (rescale (fun _ : Fin S.g => c) f) =
      rescale (fun _ : Fin S.g => c) (S.semilinearActPowerSeries σ f) := by
  ext I
  rw [coeff_semilinearActPowerSeries₃, coeff_rescale, coeff_rescale, coeff_semilinearActPowerSeries₃,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero c), smul_mul']
  have hp : σ • (∏ i : Fin S.g, c ^ I i) = ∏ i : Fin S.g, c ^ I i := by
    rw [Finset.smul_prod']
    simp [smul_pow', hc]
  rw [hp]
  ring

theorem pderiv_semilinearActPowerSeries (σ : G) (f : S.PS) :
    pderiv (R := Cp) (0 : Fin S.g) (S.semilinearActPowerSeries σ f) =
      C (S.ι (S.chi σ : ℤ_[p])) * S.semilinearActPowerSeries σ (pderiv (R := Cp) (0 : Fin S.g) f) := by
  ext I
  rw [coeff_pderiv, coeff_C_mul, coeff_semilinearActPowerSeries₃, coeff_semilinearActPowerSeries₃, coeff_pderiv, smul_mul']
  have hn : σ • ((I 0 : Cp) + 1) = (I 0 : Cp) + 1 := by
    have h := map_natCast (MulSemiringAction.toRingHom G Cp σ) (I 0 + 1)
    simpa using h
  rw [hn, Finsupp.add_apply, Finsupp.single_eq_same, pow_succ]
  ring

theorem semilinearActPowerSeries_subst (σ : G) {a : Fin S.g → S.PS} (ha : HasSubst a) (f : S.PS) :
    S.semilinearActPowerSeries σ (subst a f) = subst (fun i => S.semilinearActPowerSeries σ (a i)) (powerSeriesCoeffAction S σ f) := by
  rw [← twistedPowerSeriesActionHom_eq, twistedPowerSeriesActionHom, RingHom.comp_apply, powerSeriesCoeffAction, map_subst ha, rescale_eq_subst,
    subst_comp_subst_apply (ha.map _) (HasSubst.smul_X _)]
  congr 1
  funext i
  rw [← rescale_eq_subst, ← twistedPowerSeriesActionHom_eq]
  rfl

theorem at_rescale_subst (c : Cp) {a : Fin S.g → S.PS} (ha : HasSubst a) (f : S.PS) :
    rescale (fun _ : Fin S.g => c) (subst a f) =
      subst (fun i => rescale (fun _ : Fin S.g => c) (a i)) f := by
  rw [rescale_eq_subst, subst_comp_subst_apply ha (HasSubst.smul_X _)]
  simp_rw [← rescale_eq_subst]

theorem at_Psi_mono (σ : G) (a : padicRationalSpace p S.h) (f : S.PS) :
    ainfExpMap S (ainfAction S σ (S.mono a f)) = S.semilinearActPowerSeries σ (ainfExpMap S (S.mono a f)) := by
  rw [ainfAction_mono₂, restriction_Psi_mono, restriction_Psi_mono, ← semilinearActPowerSeries_expLin]
  simp only [← twistedPowerSeriesActionHom_eq, map_mul]

theorem at_Psi_act (σ : G) (x : S.Ainf) :
    ainfExpMap S (ainfAction S σ x) = S.semilinearActPowerSeries σ (ainfExpMap S x) := by
  have h : (ainfExpMap S).comp (ainfAction S σ).toRingHom = (twistedPowerSeriesActionHom S σ).comp (ainfExpMap S) := by
    apply Ideal.Quotient.ringHom_ext
    apply AddMonoidAlgebra.ringHom_ext
    · intro b
      show ainfExpMap S (ainfAction S σ (S.mono 0 b)) = twistedPowerSeriesActionHom S σ (ainfExpMap S (S.mono 0 b))
      rw [at_Psi_mono, twistedPowerSeriesActionHom_eq]
    · intro a
      show ainfExpMap S (ainfAction S σ (S.mono a 1)) = twistedPowerSeriesActionHom S σ (ainfExpMap S (S.mono a 1))
      rw [at_Psi_mono, twistedPowerSeriesActionHom_eq]
  have := congrArg (fun F : S.Ainf →+* S.PS => F x) h
  simpa [twistedPowerSeriesActionHom_eq] using this

end

end AbsoluteGrothendieck.TiltCurvesLeaf
