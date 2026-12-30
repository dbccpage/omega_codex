import Gln.AnabelianGeometry.RiemannExistence.Statement

noncomputable section

namespace NonPolarizableAndCovers

theorem finite_span {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (P : A → Prop)
    (hP : ∀ x : Pts A, ∃ g, x.hom g ≠ 0 ∧ P g) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ g ∈ s, P g := by
  classical
  have hS : Ideal.span {g : A | P g} = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    let _ : Field (A ⧸ M) := Ideal.Quotient.field M
    have : Algebra.FiniteType ℂ (A ⧸ M) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ M)
        (Ideal.Quotient.mkₐ_surjective ℂ M)
    have : Module.Finite ℂ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ M)
    have hsurj : Function.Surjective (algebraMap ℂ (A ⧸ M)) :=
      IsSepClosed.algebraMap_surjective ℂ (A ⧸ M)
    let e : ℂ ≃ₐ[ℂ] A ⧸ M :=
      AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ M)) ⟨(algebraMap ℂ (A ⧸ M)).injective, hsurj⟩
    let x : Pts A := (e.symm.toAlgHom).comp (Ideal.Quotient.mkₐ ℂ M)
    obtain ⟨g, hg, hPg⟩ := hP x
    have hgM : g ∈ M := hle (Ideal.subset_span hPg)
    apply hg
    change e.symm (Ideal.Quotient.mkₐ ℂ M g) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hgM, map_zero]
  obtain ⟨s, hsub, hspan⟩ := (Ideal.span_eq_top_iff_finite _).1 hS
  exact ⟨s, hspan, fun g hg => hsub hg⟩

end NonPolarizableAndCovers

end
