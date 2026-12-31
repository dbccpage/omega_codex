import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.UniqueIsomorphism.IsomorphismsOfModels
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.UniqueIsomorphism.GeometricPaths

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open CategoryTheory AlgebraicGeometry SectionsAndComplements AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Schemes.Join Dyadic.Uniqueness
open AnabelianReciprocityLaw (Extension FieldCurve)

variable {p : ℕ} {K : Type} [Field K] {X : Extension K} {C C' : Over (Spec (.of K))} {ξ : GeomPoint C} {ξ' : GeomPoint C'}
  {f : EtaleFundamentalGroup ξ →ₜ* X.E} {f' : EtaleFundamentalGroup ξ' →ₜ* X.E}

theorem isGroupOfCurve_iff_exists_identification :
    IsGroupOfCurve p X (.id K _) C ↔ ∃ (ξ : GeomPoint C) (f : EtaleFundamentalGroup ξ →ₜ* X.E), IsProIdentification p X f := by
  simp only [IsGroupOfCurve, IsProIdentification, AlgEquiv.ext_iff, AlgHom.id_apply, exists_and_left]

theorem IsProIdentification.isSmoothCurve (h : IsProIdentification p X f) : IsSmoothCurve C :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

variable [CharZero K]

def IsProIdentification.model (h : IsProIdentification p X f) {D : FieldCurve K} {G : GenericPoint C D}
    (P : AnabelianReciprocityLaw.Schemes.Comparison G ξ) : Cusps.PuncturedModel p X K := by
  refine ⟨D, P.ι.toRingHom, P.ι.commutes, f.toMonoidHom.comp P.φ, f.continuous.comp P.continuous, fun s y => ?_, ?_, ?_, ?_⟩
  all_goals
    obtain ⟨Γ, above, geometric, image, kernel, cusps⟩ := h.2.2.2.2
    obtain rfl : Γ = D.geometric.map P.φ := SetLike.coe_injective ((Set.ext geometric).trans (setOf_above_one P))
  · exact (congrArg P.ι (AlgEquiv.congr_fun (above _ _ ((above_iff_restrict P).2 rfl)) y)).trans (restrict_apply P.ι s _)
  · exact SetLike.coe_injective ((Set.image_comp f P.φ _).trans image)
  · exact (Descent.forall_eq_one_iff P f.toMonoidHom).1 kernel
  · exact SetLike.coe_injective.image_injective
      (cusps.trans (image_cuspidalInertia P cuspidalInertiaEq h.isSmoothCurve f.toMonoidHom))

omit [CharZero K] in
theorem respectsIdentifications_iff_conj (h' : IsProIdentification p X f') {u : C ≅ C'} {q : fibre (ξ ≫ u.hom) ≅ fibre ξ'}
    (hq : Above q 1) : RespectsIdentifications f f' u ↔ ∃ d ∈ X.Δ, ∀ γ, d * f' (inducedOnPi1 u q γ) * d⁻¹ = f γ := by
  obtain ⟨Γ, above, geometric, image, -⟩ := h'.2.2.2.2
  refine ⟨fun ⟨r, hr, H⟩ => ?_, fun ⟨d, hd, H⟩ => ?_⟩
  · obtain ⟨δ, hδ, rfl⟩ := exists_loop hq hr
    exact ⟨f' δ, above δ 1 hδ, by simpa only [inducedOnPi1_trans, map_mul, map_inv] using H⟩
  · obtain ⟨δ, hδ, rfl⟩ := image.ge hd
    exact ⟨q ≪≫ δ, above_one_trans hq ((geometric δ).1 hδ), by simpa only [inducedOnPi1_trans, map_mul, map_inv] using H⟩

theorem curveIsUniqueUpToUniqueIso_of_riemann [Forms.Rigidity.RiemannExistence] : CurveIsUniqueUpToUniqueIso := by
  intro p _ K _ _ X hX C C' ξ ξ' f f' h h'
  have hC := h.isSmoothCurve
  have hC' := h'.isSmoothCurve
  obtain ⟨D, ⟨G⟩⟩ := fieldOfCurve K C hC
  obtain ⟨D', ⟨G'⟩⟩ := fieldOfCurve K C' hC'
  obtain ⟨P, hP⟩ := exists_fixesConstants G ξ hC
  obtain ⟨P', hP'⟩ := exists_fixesConstants G' ξ' hC'
  obtain ⟨α, hα⟩ := exists_isModelIso (h.model P) (h'.model P') hX
  obtain ⟨u, hu⟩ := exists_iso G G' hC hC' (hα.matchesCusps hX)
  refine ⟨u, ?_, fun v ⟨q, hq, H⟩ => ?_⟩
  · obtain ⟨q, hq, induced⟩ := exists_path hP hP' hu hα.constants
    exact ⟨q, hq, P.surjective.forall.2 fun s => (congrArg f' (induced s)).trans (hα.galois s)⟩
  · obtain ⟨β, hv, const, induced⟩ := exists_fieldIso hP hP' hC' hq
    have hβ : IsModelIso (h.model P) (h'.model P') β := ⟨const, fun s => (congrArg f' (induced s)).symm.trans (H _)⟩
    exact hv.unique hC hC' ((congrArg (OnFunctions G G' u) (hα.eq_on_functionField hX hβ)).mp hu)

end MainClauses.AnabelianReciprocity.ProP
