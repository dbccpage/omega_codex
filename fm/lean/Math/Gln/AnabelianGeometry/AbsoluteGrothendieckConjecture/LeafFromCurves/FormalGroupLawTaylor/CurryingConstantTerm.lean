import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.CurryingContinuity

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open MvPowerSeries MvPowerSeries.WithPiTopology

noncomputable section

section

variable {R σ τ : Type} [CommRing R] [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
  [UniformSpace R] [DiscreteUniformity R]

theorem constantCoeff_currySeries (f : MvPowerSeries (σ ⊕ τ) R) : constantCoeff (cur f) =
    subst (Sum.elim (fun s : σ => (X s : MvPowerSeries σ R)) (fun _ : τ => 0)) f := by
  have h5 : HasSubst (Sum.elim (fun s : σ => (X s : MvPowerSeries σ R)) (fun _ : τ => 0)) :=
    hasSubst_of_constantCoeff_zero fun k => by cases k <;> simp
  have := hom_ext_cont ((constantCoeff (σ := τ) (R := MvPowerSeries σ R)).comp curryRingHom)
    (substAlgHom (R := R) h5).toRingHom
    (by simp only [RingHom.coe_comp]; exact (continuous_constantCoeff (MvPowerSeries σ R)).comp continuous_currySeries)
    (by
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom]
      exact continuous_subst h5)
    (fun r => by simp [curryRingHom_apply, currySeries_C])
    (fun k => by cases k <;> simp [curryRingHom_apply, subst_X h5, currySeries_X_inl, currySeries_X_inr])
  simpa [curryRingHom_apply] using congrArg (fun h => h f) this

theorem constantCoeff_coeff_currySeries (f : MvPowerSeries (σ ⊕ τ) R) (I : τ →₀ ℕ) :
    constantCoeff (coeff I (cur f)) =
      coeff I (subst (Sum.elim (fun _ : σ => (0 : MvPowerSeries τ R)) (fun t : τ => X t)) f) := by
  have h6 : HasSubst (Sum.elim (fun _ : σ => (0 : MvPowerSeries τ R)) (fun t : τ => X t)) :=
    hasSubst_of_constantCoeff_zero fun k => by cases k <;> simp
  have := hom_ext_cont
    ((MvPowerSeries.map (constantCoeff (σ := σ) (R := R))).comp curryRingHom)
    (substAlgHom (R := R) h6).toRingHom
    (by simp only [RingHom.coe_comp]; exact (continuous_mvPowerSeries_map _ (continuous_constantCoeff R)).comp continuous_currySeries)
    (by
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom]
      exact continuous_subst h6)
    (fun r => by simp [curryRingHom_apply, currySeries_C, map_C])
    (fun k => by
      cases k <;> simp [curryRingHom_apply, subst_X h6, currySeries_X_inl, currySeries_X_inr, map_C, map_X])
  have h := congrArg (fun h => coeff I (h f)) this
  simp only [RingHom.comp_apply, curryRingHom_apply, coeff_map, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, substAlgHom_apply] at h
  exact h

end

end

end AbsoluteGrothendieck.TiltCurvesLeaf
