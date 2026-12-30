import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.ContinuousSubstitution

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open MvPowerSeries MvPowerSeries.WithPiTopology

noncomputable section

variable {R σ τ : Type} [CommRing R] [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]

theorem continuous_currySeries [TopologicalSpace R] :
    Continuous (cur : MvPowerSeries (σ ⊕ τ) R → MvPowerSeries τ (MvPowerSeries σ R)) :=
  continuous_pi fun I => continuous_pi fun J => continuous_coeff R (Finsupp.sumElim J I)

theorem continuous_mvPowerSeries_map {A B ι : Type} [CommRing A] [CommRing B] [TopologicalSpace A]
    [TopologicalSpace B] (φ : A →+* B) (hφ : Continuous φ) :
    Continuous (MvPowerSeries.map φ : MvPowerSeries ι A → MvPowerSeries ι B) := by
  apply continuous_pi
  intro I
  have e : (fun F : MvPowerSeries ι A => MvPowerSeries.map φ F I) = fun F => φ (coeff I F) :=
    funext fun F => coeff_map φ I F
  rw [e]
  exact hφ.comp (continuous_coeff A I)

theorem currySeries_subst_X_inl [UniformSpace R] [DiscreteUniformity R] (f : MvPowerSeries σ R) :
    cur (subst (fun s : σ => (X (Sum.inl s) : MvPowerSeries (σ ⊕ τ) R)) f) = C f := by
  have h2 : HasSubst (fun s : σ => (X (Sum.inl s) : MvPowerSeries (σ ⊕ τ) R)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have := hom_ext_cont (curryRingHom.comp (substAlgHom (R := R) h2).toRingHom)
    (C : MvPowerSeries σ R →+* MvPowerSeries τ (MvPowerSeries σ R))
    (by
      simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom]
      exact continuous_currySeries.comp (continuous_subst h2))
    continuous_C
    (fun r => by simp [curryRingHom_apply, currySeries_C])
    (fun s => by simp [curryRingHom_apply, subst_X h2, currySeries_X_inl])
  simpa [curryRingHom_apply] using congrArg (fun h => h f) this

theorem currySeries_subst_X_inr [UniformSpace R] [DiscreteUniformity R] (f : MvPowerSeries τ R) :
    cur (subst (fun t : τ => (X (Sum.inr t) : MvPowerSeries (σ ⊕ τ) R)) f) =
      MvPowerSeries.map (C : R →+* MvPowerSeries σ R) f := by
  have h2 : HasSubst (fun t : τ => (X (Sum.inr t) : MvPowerSeries (σ ⊕ τ) R)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have := hom_ext_cont (curryRingHom.comp (substAlgHom (R := R) h2).toRingHom)
    (MvPowerSeries.map (C : R →+* MvPowerSeries σ R))
    (by
      simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom]
      exact continuous_currySeries.comp (continuous_subst h2))
    (continuous_mvPowerSeries_map _ continuous_C)
    (fun r => by simp [curryRingHom_apply, currySeries_C, map_C])
    (fun t => by simp [curryRingHom_apply, subst_X h2, currySeries_X_inr, map_X])
  simpa [curryRingHom_apply] using congrArg (fun h => h f) this

end

end AbsoluteGrothendieck.TiltCurvesLeaf
