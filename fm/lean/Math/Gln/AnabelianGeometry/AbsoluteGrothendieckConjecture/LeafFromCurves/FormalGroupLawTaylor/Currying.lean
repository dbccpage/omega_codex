import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.CurryingConstantTerm

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open MvPowerSeries MvPowerSeries.WithPiTopology

noncomputable section

section

variable {R σ τ : Type} [CommRing R] [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
  [UniformSpace R] [DiscreteUniformity R]

theorem currySeries_subst (w : σ → MvPowerSeries σ R) (u : τ → MvPowerSeries τ R)
    (hw0 : ∀ s : σ, constantCoeff (w s) = 0) (hu0 : ∀ t : τ, constantCoeff (u t) = 0)
    (f : MvPowerSeries (σ ⊕ τ) R) :
    cur (subst (Sum.elim
        (fun s : σ => subst (fun s' : σ => (X (Sum.inl s') : MvPowerSeries (σ ⊕ τ) R)) (w s))
        (fun t : τ => subst (fun t' : τ => (X (Sum.inr t') : MvPowerSeries (σ ⊕ τ) R)) (u t))) f) =
      subst (fun t : τ => MvPowerSeries.map (C : R →+* MvPowerSeries σ R) (u t))
        ((fun I : τ →₀ ℕ => subst w (coeff I (cur f))) : MvPowerSeries τ (MvPowerSeries σ R)) := by
  have hl : HasSubst (fun s : σ => (X (Sum.inl s) : MvPowerSeries (σ ⊕ τ) R)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hr : HasSubst (fun t : τ => (X (Sum.inr t) : MvPowerSeries (σ ⊕ τ) R)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have ha : HasSubst (Sum.elim
        (fun s : σ => subst (fun s' : σ => (X (Sum.inl s') : MvPowerSeries (σ ⊕ τ) R)) (w s))
        (fun t : τ => subst (fun t' : τ => (X (Sum.inr t') : MvPowerSeries (σ ⊕ τ) R)) (u t))) :=
    hasSubst_of_constantCoeff_zero fun k => by
      cases k with
      | inl s => exact constantCoeff_subst_eq_zero hl (fun _ => constantCoeff_X _) (hw0 s)
      | inr t => exact constantCoeff_subst_eq_zero hr (fun _ => constantCoeff_X _) (hu0 t)
  have hw : HasSubst w := hasSubst_of_constantCoeff_zero hw0
  have hu0' : ∀ t : τ, constantCoeff (MvPowerSeries.map (C : R →+* MvPowerSeries σ R) (u t)) = 0 :=
    fun t => by rw [constantCoeff_map, hu0 t, map_zero]
  have hu : HasSubst (fun t : τ => MvPowerSeries.map (C : R →+* MvPowerSeries σ R) (u t)) :=
    hasSubst_of_constantCoeff_zero hu0'
  have hm : ∀ F : MvPowerSeries τ (MvPowerSeries σ R),
      MvPowerSeries.map (substAlgHom (R := R) hw).toRingHom F =
        ((fun I : τ →₀ ℕ => subst w (coeff I F)) : MvPowerSeries τ (MvPowerSeries σ R)) := by
    intro F
    funext I
    exact (coeff_map _ I F).trans (substAlgHom_apply hw _)
  have := hom_ext_cont (curryRingHom.comp (substAlgHom (R := R) ha).toRingHom)
    ((substAlgHom (R := MvPowerSeries σ R) hu).toRingHom.comp
      ((MvPowerSeries.map (substAlgHom (R := R) hw).toRingHom).comp curryRingHom))
    (by
      simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom]
      exact continuous_currySeries.comp (continuous_subst ha))
    (by
      simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom]
      exact (continuous_subst_of_constantCoeff_zero _ hu0').comp
        ((continuous_mvPowerSeries_map _ (by simpa using continuous_subst (R := R) hw)).comp continuous_currySeries))
    (fun r => by simp [curryRingHom_apply, currySeries_C, map_C])
    (fun k => by
      cases k with
      | inl s =>
        simp [curryRingHom_apply, subst_X ha, currySeries_X_inl, map_C, currySeries_subst_X_inl, subst_X hw]
      | inr t =>
        simp [curryRingHom_apply, subst_X ha, currySeries_X_inr, map_X, currySeries_subst_X_inr, subst_X hu])
  have h := congrArg (fun h => h f) this
  simp only [RingHom.comp_apply, curryRingHom_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    substAlgHom_apply] at h
  rw [h, ← hm]
  simp

end

theorem curveGivesTower_holds₃ : CurveStatement := by
  intro R σ τ _ _ _ _ _
  letI : UniformSpace R := ⊥
  haveI : DiscreteUniformity R := ⟨rfl⟩
  exact ⟨⟨curryRingHom, fun f => rfl⟩, currySeries_subst_X_inl, currySeries_subst_X_inr,
    fun w u hw hu f => currySeries_subst w u hw hu f, constantCoeff_currySeries, constantCoeff_coeff_currySeries,
    coeff_currySeries_pderiv_inl, coeff_single_currySeries_eq_constantCoeff_pderiv_inr⟩

end

end AbsoluteGrothendieck.TiltCurvesLeaf
