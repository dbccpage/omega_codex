import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem exists_algHom_eq_zero_of_not_isUnit (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (a : A) (ha : ¬ IsUnit a) : ∃ φ : A →ₐ[ℂ] ℂ, φ a = 0 := by
  obtain ⟨m, hm, ham⟩ := Ideal.exists_le_maximal (Ideal.span {a}) (by
    rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  have : Module.Finite ℂ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ m)
  let e : ℂ ≃ₐ[ℂ] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ m)) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m), ?_⟩
  have h0 : Ideal.Quotient.mk m a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (ham (Ideal.subset_span rfl))
  simp [Ideal.Quotient.mkₐ_eq_mk, h0]

theorem complexPoints_pull_apply {A : Type} [CommRing A] [Algebra ℂ A] {Y : Type} [TopologicalSpace Y]
    (p : C(Y, NonPolarizableAndCovers.Pts A)) (a : A) (y : Y) : NonPolarizableAndCovers.pull p a y = (p y).hom a := rfl

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
