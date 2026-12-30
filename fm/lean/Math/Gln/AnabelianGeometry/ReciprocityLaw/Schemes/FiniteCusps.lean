import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Centres

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
open CategoryTheory AlgebraicGeometry IsDedekindDomain

variable {k F : Type} [Field k] [Field F] [Algebra k F]

namespace Cusps

theorem finite_zeros {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B F]
    [IsFractionRing B F] {u : B} (hu : u ≠ 0) :
    {v : ValuationSubring F | (∀ b, algebraMap B F b ∈ v) ∧ (algebraMap B F u)⁻¹ ∉ v}.Finite := by
  refine ((Ideal.finite_factors (I := Ideal.span {u}) (by simpa using hu)).image
    (HeightOneSpectrum.valuationSubringAtPrime F)).subset ?_
  rintro v ⟨hB, hv⟩
  let p : Ideal B := (IsLocalRing.maximalIdeal v).comap ((algebraMap B F).codRestrict v hB)
  have hp : ∀ b, (algebraMap B F b)⁻¹ ∉ v → b ∈ p := fun b hb =>
    ValuationSubring.coe_mem_nonunits_iff.1 (v.mem_nonunits_iff_or.2 (.inr hb))
  refine ⟨⟨p, inferInstance, p.ne_bot_iff.2 ⟨u, hp u hv, hu⟩⟩, Ideal.dvd_span_singleton.2 (hp u hv),
    ValuationSubring.eq_of_le_of_ne_top _ ?_ fun h => hv (h ▸ ValuationSubring.mem_top _)⟩
  rintro _ ⟨a, s, hs, rfl⟩
  exact mul_mem (hB a) (by_contra fun h => hs (hp s h))

open IntermediateField IntermediateField.algebraAdjoinAdjoin in
theorem finite_poles [CharZero k] [Algebra.EssFiniteType k F] (h : Algebra.trdeg k F ≤ 1) (t : F) :
    {v : ValuationSubring F | (∀ c, algebraMap k F c ∈ v) ∧ t ∉ v}.Finite := by
  by_cases ht : IsAlgebraic k t
  · exact Set.finite_empty.subset fun v hv => hv.2 (mem_of_isIntegral hv.1 ht.isIntegral)
  obtain ⟨u, rfl⟩ := inv_surjective t
  have hu : Transcendental k u := fun h => ht h.inv
  have : IsPrincipalIdealRing (Algebra.adjoin k {u}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental k u hu).surjective
  have : Algebra.IsAlgebraic k⟮u⟯ F := isAlgebraic_adjoin_iff_top.2 (Cusps.isAlgebraic_adjoin h hu)
  have : Algebra.EssFiniteType k⟮u⟯ F := .of_comp k _ _
  have : Module.Finite k⟮u⟯ F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := integralClosure.isDedekindDomain (Algebra.adjoin k {u}) k⟮u⟯ F
  have := integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {u}) k⟮u⟯ F
  let b : integralClosure (Algebra.adjoin k {u}) F :=
    algebraMap (Algebra.adjoin k {u}) _ ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  have hb : b ≠ 0 := fun h => hu ((show u = 0 from congrArg Subtype.val h) ▸ isAlgebraic_zero)
  refine (finite_zeros hb).subset fun v hv => ⟨fun x => ?_, hv.2⟩
  refine mem_of_isIntegral (A := Algebra.adjoin k {u}) (fun a => mem_of_mem_adjoin hv.1 ?_ a.2) x.2
  simpa using (v.mem_or_inv_mem u).resolve_right hv.2

end Cusps

open Cusps in
theorem finite_cusps [CharZero k] [Algebra.EssFiniteType k F] (h : Algebra.trdeg k F = 1)
    (C : Over (Spec (.of k))) [LocallyOfFiniteType C.hom] (η : Spec (.of F) ⟶ C.left)
    (hη : η ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k F))) :
    {v : ValuationSubring F | (∀ c, algebraMap k F c ∈ v) ∧
      ¬ ∃ g, Spec.map (CommRingCat.ofHom v.subtype) ≫ g = η}.Finite := by
  obtain ⟨A, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := η (IsLocalRing.closedPoint F)) (U := ⊤) trivial
  obtain ⟨f, rfl⟩ : ∃ f, f ≫ j = η := ⟨_, IsOpenImmersion.lift_fac j η <| by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y (IsLocalRing.closedPoint F)]⟩
  obtain ⟨f, rfl⟩ := Spec.map_surjective f
  obtain ⟨c, hc⟩ := Spec.map_surjective (j ≫ C.hom)
  rw [Category.assoc, ← hc, ← Spec.map_comp, Spec.map_inj] at hη
  have hA : c.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 (hc ▸ inferInstance)
  let _ : Algebra k A := c.hom.toAlgebra
  let f' : A →ₐ[k] F := ⟨f.hom, fun a => congr($(hη).hom a)⟩
  obtain ⟨s, hs⟩ := hA.out
  refine ((s.finite_toSet.image f').biUnion fun t _ => finite_poles h.le t).subset
    fun v hv => by_contra fun hn => hv.2 (((hasCentre_specMap f v).2 fun a => ?_).comp j)
  refine mem_of_mem_adjoin hv.1 (s := f' '' s)
    (fun t ht => by_contra fun h => hn (Set.mem_biUnion ht ⟨hv.1, h⟩)) ?_
  rw [Algebra.adjoin_image, hs]
  exact ⟨a, trivial, rfl⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
