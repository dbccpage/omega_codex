import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.LargestUnramifiedQuotient

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
theorem curveMapsLift_holds : ProPGrothendieck.SurfaceActionWeightCriterion.CurveMapsLift := by
  intro p _ Y k _ _ _ T hF hι σ θ hθ
  obtain ⟨⟨R⟩, hR⟩ := rep_of p k Y.Q T
  obtain ⟨h1, h2⟩ := (hR R (sg_tp_generators Y).2.1).2 _ hF
  have hk : ∀ γ, R.π γ = 1 ↔ ClassGroupPTorsion.FixesMaxProPUnramifiedOutside p (∅ : Finset (Place k R.M)) γ := fun γ => ⟨fun h => (CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ _ γ).2
    ((genus_eq_iff_ker_le_unramifiedKernel hι ⟨R.iR, R.iD, R.iS, h1⟩ (presentation_of_isProPSurfaceGroup Y.sf) R.π R.cont R.surj fun δ hδ => h2 δ ((CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ _ δ).2 hδ)).1 rfl γ h), h2 γ⟩
  let μ : R.M ≃ₐ[k] fx k T.af ⊤ := (AlgEquiv.ofInjectiveField R.j).trans (equivOfEq R.rng)
  have hμ : ∀ m, (μ m : T.KK) = R.j m := fun _ => rfl
  let α : R.M ≃+* R.M := (μ.toRingEquiv.trans θ).trans μ.toRingEquiv.symm
  have hα : ∀ m, μ (α m) = θ (μ m) := fun m => μ.apply_symm_apply _
  have hαc : ∀ c, α (algebraMap k R.M c) = algebraMap k R.M (σ c) := fun c => μ.injective (by rw [hα, μ.commutes, μ.commutes, hθ])
  let Ψ := IsAlgClosure.equivOfEquiv (AlgebraicClosure R.M) (AlgebraicClosure R.M) α
  have hΨ : ∀ m, Ψ (algebraMap R.M _ m) = algebraMap R.M _ (α m) := IsAlgClosure.equivOfEquiv_algebraMap _ _ α
  have key : ∀ (Φ : AlgebraicClosure R.M ≃+* AlgebraicClosure R.M) (β : R.M ≃+* R.M),
      (∀ m, Φ (algebraMap R.M _ m) = algebraMap R.M _ (β m)) → (∀ c : k, ∃ c' : k, β (algebraMap _ R.M c') = algebraMap _ R.M c) →
      ∀ z, Φ.symm (R.ι z) ∈ Set.range R.ι := fun Φ β hΦ hβ z => by
    refine (R.img _).2 fun γ hγ => ?_
    obtain ⟨γ', h3, h4⟩ := exists_conj_fixesMaxProPUnramifiedOutside Φ β hΦ hβ γ ((hk γ).1 hγ)
    apply Φ.injective
    rw [← h4, Φ.apply_symm_apply]
    exact (R.img _).1 ⟨z, rfl⟩ γ' ((hk γ').2 h3)
  obtain ⟨τ, κ, h3, h4, -⟩ := (towerMapsRestrictExtend_holds k Y.Q T T R R).1 Ψ (mem_range_iff_of_ringAut_lift (algebraMap R.M _) Ψ α hΨ) fun w => by
    constructor
    · rintro ⟨z, hz⟩
      have := key Ψ α hΨ (fun c => ⟨σ.symm c, by rw [hαc]; simp⟩) z
      rwa [hz, Ψ.symm_apply_apply] at this
    · rintro ⟨z, rfl⟩
      exact key Ψ.symm α.symm (fun m => by rw [Ψ.symm_apply_eq, hΨ]; simp) (fun c => ⟨σ c, by rw [← hαc]; simp⟩) z
  have h5 : ∀ z : fx k T.af ⊤, τ z = θ z := fun z => R.ι.injective (by
    obtain ⟨m, rfl⟩ := μ.surjective z
    rw [h3, ← hα, hμ, hμ, R.ovr, R.ovr, hΨ])
  refine ⟨τ, κ, ⟨fun c => ?_, h4, by simp⟩, h5⟩
  exact (h5 (algebraMap k _ c)).trans (by rw [hθ]; rfl)
end ProPGrothendieck.SurfaceActionWeightCriterion
