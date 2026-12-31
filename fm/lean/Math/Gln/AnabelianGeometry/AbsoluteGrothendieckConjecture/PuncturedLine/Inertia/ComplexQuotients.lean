import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.Places

namespace AbsoluteGrothendieck.PuncturedLineGroup.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
open AbsoluteGrothendieck.LocalLinesDensityOne (IsPlaceOverPoint AtI Ine Geo)
open AbsoluteGrothendieck.GenusZeroProLGluing (Out)

theorem complexQuotients_of_riemannExistence (hE : RiemannExistenceFunctionRing.RiemannExistenceForLine) : ComplexQuotients := by
  intro Ω _ _ _ _ _ m y hy G _ _ g hg
  obtain ⟨L, _, _, _, _, _, _, ⟨e⟩, hu⟩ := hE m y G g hy hg
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc ℂ)
  have : IsGalois (RatFunc ℂ) Ω := LocalLinesDensityOne.LineInertia.isGalois_ratFunc_closure
  let j : L →ₐ[RatFunc ℂ] Ω := IsAlgClosed.lift
  let _ : Algebra L Ω := j.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc ℂ) L Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let r : (Ω ≃ₐ[RatFunc ℂ] Ω) →* (L ≃ₐ[RatFunc ℂ] L) := AlgEquiv.restrictNormalHom L
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective Ω
  have hfd : FiniteDimensional (RatFunc ℂ) j.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField j).toLinearEquiv
  have hle : j.fieldRange.fixingSubgroup ≤ r.ker := fun γ hγ => by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hγ
    refine AlgEquiv.ext fun z => (algebraMap L Ω).injective ?_
    show algebraMap L Ω ((γ.restrictNormal L) z) = algebraMap L Ω z
    rw [AlgEquiv.restrictNormal_commutes]
    exact hγ _ ⟨z, rfl⟩
  have hop : IsOpen (r.ker : Set (Ω ≃ₐ[RatFunc ℂ] Ω)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen j.fieldRange)
  have hk : ∀ δ : Geo ℂ Ω, δ ∈ (e.toMonoidHom.comp (r.comp (Geo ℂ Ω).subtype)).ker ↔ r δ = 1 := fun δ =>
    map_eq_one_iff e e.injective
  refine ⟨e.toMonoidHom.comp (r.comp (Geo ℂ Ω).subtype), fun a => ?_, inferInstance, ?_, ?_⟩
  · obtain ⟨γ, h⟩ := hr (e.symm a)
    refine ⟨⟨γ, in_geo γ⟩, ?_⟩
    show e (r γ) = a
    rw [h, e.apply_symm_apply]
  · convert hop.preimage (continuous_subtype_val (p := fun γ => γ ∈ Geo ℂ Ω)) using 1
    exact Set.ext hk
  · rintro δ ⟨O, a, hO, ha, hI⟩
    obtain ⟨c, rfl⟩ := in_cst hO.1
    obtain ⟨V, h1, h2⟩ := in_down (L := L) hO hI
    exact (hk δ).2 (hu c V _ (fun i h => ha i (by rw [h])) h1 h2)

end AbsoluteGrothendieck.PuncturedLineGroup.In
