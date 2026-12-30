import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.FieldCurve
open scoped Pointwise

variable {K : Type} [Field K] [CharZero K] (C : FieldCurve K)

private theorem exists_restriction (θ : AlgebraicClosure K →ₐ[K] C.Ω) :
    ∃ r : (C.Ω ≃ₐ[C.F] C.Ω) →* GaloisGroup K, Continuous r ∧ Function.Surjective r ∧
      r.ker = C.geometric ∧ ∀ s y, θ (r s y) = s (θ y) := by
  let := θ.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) C.Ω := .of_algHom θ
  obtain ⟨r, hr⟩ : ∃ r : (C.Ω ≃ₐ[C.F] C.Ω) →* GaloisGroup K, ∀ s y, θ (r s y) = s (θ y) :=
    ⟨IntermediateField.restrictRestrictAlgEquivMapHom K (AlgebraicClosure K) C.F C.Ω,
      fun s => (s.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K)⟩
  refine ⟨r, continuous_of_continuousAt_one _ fun U hU => ?_, fun σ => ?_, ?_, hr⟩
  · rw [map_one, krullTopology_mem_nhds_one_iff] at hU
    obtain ⟨L, _, hL⟩ := hU
    obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
    refine Filter.mem_of_superset (f := nhds (1 : C.Ω ≃ₐ[C.F] C.Ω))
      ((stabilizer_isOpen_of_isIntegral (K := C.F) (θ α)).mem_nhds (one_mem _))
      fun s hs => hL fun x => ?_
    have : (r s).toAlgHom.comp L.val = L.val :=
      AlgHom.ext_of_adjoin_eq_top
        (Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic α) hα)
        (by rintro _ rfl; exact θ.injective ((hr _ _).trans hs))
    exact AlgHom.congr_fun this x
  · obtain ⟨s, hs⟩ := C.exists_lift θ σ
    exact ⟨s, AlgEquiv.ext fun y => θ.injective ((hr s y).trans (hs y).symm)⟩
  · ext s
    rw [mem_geometric, MonoidHom.mem_ker]
    refine ⟨fun hs x hx => ?_, fun hs => AlgEquiv.ext fun y => θ.injective ((hr s y).trans
      (hs _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)))⟩
    obtain ⟨y, rfl⟩ := hx.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) θ
    exact (hr s y).symm.trans (by rw [hs]; rfl)

theorem exists_extension_model : ∃ (X : Extension K) (M : X.Model K), M.C = C ∧
    ∀ e : X.E, ∀ x ∈ X.cuspidal, e * x * e⁻¹ ∈ X.cuspidal := by
  let θ : AlgebraicClosure K →ₐ[K] C.Ω := IsAlgClosed.lift
  obtain ⟨r, hc, hs, hk, hr⟩ := C.exists_restriction θ
  have hclosed : IsClosed (C.kernel : Set (C.Ω ≃ₐ[C.F] C.Ω)) := isClosed_closure
  have := AbsoluteGrothendieck.CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ C.kernel hclosed
  have hle : C.kernel ≤ r.ker := hk ▸ C.kernel_le_geometric
  let f := QuotientGroup.mk' C.kernel
  refine ⟨{
      E := (C.Ω ≃ₐ[C.F] C.Ω) ⧸ C.kernel
      proj := QuotientGroup.lift _ r hle
      continuous := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 hc
      surjective := QuotientGroup.lift_surjective_of_surjective _ _ hs _
      cuspGroups := {I | ∃ V ∈ C.places, V.comap (algebraMap C.F C.Ω) ∈ C.cusps ∧
        SetLike.coe I = f '' C.inertia V} },
    { C, θ, f
      θ_algebraMap := θ.commutes
      continuous := QuotientGroup.continuous_mk
      proj_apply := hr
      ker := (congrArg (· ⊓ _) (QuotientGroup.ker_mk' _)).trans (inf_eq_left.2 C.kernel_le_geometric)
      map := hk ▸ (QuotientGroup.ker_lift _ r hle).symm
      cuspGroups := rfl }, rfl, ?_⟩
  rintro e x ⟨I, ⟨V, hV, hcusp, hI⟩, hx⟩
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective C.kernel e
  obtain ⟨t, ht, rfl⟩ := hI.subset hx
  exact ⟨(C.inertiaGroup (s • V)).map f,
    ⟨s • V, C.smul_mem_places hV s, by rwa [C.comap_smul], rfl⟩, s * t * s⁻¹,
    (C.mem_inertia_smul _ _).2 (by simpa [mul_assoc] using ht), rfl⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.FieldCurve
