import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianLaurentConstantOnMultiplicativeGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.RationalMapExtension

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj Polynomial MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative IntermediateField

namespace Abel

theorem spec_comp {R S U : Type} [CommRing R] [CommRing S] [CommRing U] (g : S →+* U) (f : R →+* S) : spec g ≫ spec f = spec (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

theorem extend_line {κ M : Type} [Field κ] [Field M] (R : CommRingCat.{0}) [IsDomain R] [Algebra κ R] [Algebra.Smooth κ R] [Algebra R M] [IsFractionRing R M]
    (B : AbelianVariety κ) (y : Spec (.of M) ⟶ B.X.left) (hy : y ≫ B.X.hom = spec (algebraMap R M) ≫ spec (algebraMap κ R)) :
    ∃ φ : Spec (.of R) ⟶ B.X.left, φ ≫ B.X.hom = spec (algebraMap κ R) ∧ spec (algebraMap R M) ≫ φ = y := by
  have := B.smooth
  let e : M ≃ₐ[R] (Spec R).functionField := IsLocalization.algEquiv (nonZeroDivisors R) M _
  have h1 : spec (e : M →+* (Spec R).functionField) ≫ spec (algebraMap R M) = (Spec R).fromSpecStalk (genericPoint _) := by
    rw [spec_comp, Spec.fromSpecStalk_eq', show (e : M →+* (Spec R).functionField).comp (algebraMap R M) = algebraMap R _ from RingHom.ext e.commutes]
    rfl
  have h2 : spec (e.symm : (Spec R).functionField →+* M) ≫ spec (e : M →+* (Spec R).functionField) = 𝟙 _ := by
    rw [spec_comp, ← Spec.map_id]
    congr 2
    exact RingHom.ext e.symm_apply_apply
  obtain ⟨U, hU, g, hg1, hg2⟩ := spread_out_of_isGermInjective' (spec (algebraMap κ R)) B.X.hom (x := genericPoint (Spec R))
    (spec (e : M →+* (Spec R).functionField) ≫ y) ((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hy).trans <|
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ spec (algebraMap κ R)) h1))
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : Smooth (spec (algebraMap κ R)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.2 inferInstance
  obtain ⟨φ, h3, h4⟩ := exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle (spec (algebraMap κ R)) (bundle_of B.X) U.ι g hg2
  refine ⟨φ, h3, ?_⟩
  rw [← h4, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι] at hg1
  have h5 : spec (e : M →+* (Spec R).functionField) ≫ y = (spec (e : M →+* (Spec R).functionField) ≫ spec (algebraMap R M)) ≫ φ :=
    hg1.trans (congrArg (· ≫ φ) h1.symm)
  have := congrArg (spec (e.symm : (Spec R).functionField →+* M) ≫ ·) h5
  simp only [← Category.assoc, h2, Category.id_comp] at this
  exact this.symm

theorem const_line {κ M : Type} [Field κ] [Field M] [Algebra κ M] (e : RatFunc κ ≃ₐ[κ] M) (B : AbelianVariety κ) (y : specOver κ M ⟶ B.X) :
    ∃ a : Spec (.of κ) ⟶ B.X.left, a ≫ B.X.hom = 𝟙 _ ∧ y.left = spec (algebraMap κ M) ≫ a := by
  have := B.smooth
  have : Algebra.Smooth κ κ[X] := {}
  have : IsScalarTower κ κ[X] (LaurentPolynomial κ) := .of_algebraMap_eq fun c => by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq, Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
  have hy : y.left ≫ B.X.hom = spec (algebraMap κ M) := Over.w y
  obtain ⟨φ, h1, h2⟩ := extend_line (.of κ[X]) B (spec (e.symm : M →+* RatFunc κ) ≫ y.left) (by
    rw [Category.assoc, hy, spec_comp, spec_comp, ← IsScalarTower.algebraMap_eq]
    congr 1
    exact RingHom.ext e.symm.commutes)
  obtain ⟨a, h3, h4⟩ := (bundle_of B.X).exists_eq_comp_of_hom_spec_laurentPolynomial (spec (algebraMap κ[X] (LaurentPolynomial κ)) ≫ φ) (by
    rw [Category.assoc, h1, spec_comp, ← IsScalarTower.algebraMap_eq])
  refine ⟨a, h3, ?_⟩
  have hX : IsUnit (algebraMap κ[X] (RatFunc κ) X) := (RatFunc.X_ne_zero (K := κ)).isUnit
  have h5 := IsLocalization.Away.lift_comp (S := LaurentPolynomial κ) (X : κ[X]) hX
  rw [← h5, ← spec_comp, Category.assoc, h4, ← Category.assoc, spec_comp, IsScalarTower.algebraMap_eq κ κ[X] (LaurentPolynomial κ),
    ← RingHom.comp_assoc, h5, ← IsScalarTower.algebraMap_eq] at h2
  have h6 := congrArg (spec (e : RatFunc κ →+* M) ≫ ·) h2
  simp only [← Category.assoc, spec_comp] at h6
  rw [show (e : RatFunc κ →+* M).comp (e.symm : M →+* RatFunc κ) = RingHom.id M from RingHom.ext e.apply_symm_apply,
    show (e : RatFunc κ →+* M).comp (algebraMap κ _) = algebraMap κ M from RingHom.ext e.commutes] at h6
  rw [h6]
  exact (Category.id_comp _).symm.trans (congrArg (· ≫ y.left) (Spec.map_id _).symm)

theorem const_of_rational {K κ M : Type} [Field K] [Field κ] [Field M] [Algebra K κ] [Algebra κ M] [Algebra K M] [IsScalarTower K κ M]
    (e : RatFunc κ ≃ₐ[κ] M) (A : AbelianVariety K) (y : specOver K M ⟶ A.X) :
    ∃ c : Spec (.of κ) ⟶ A.X.left, y.left = spec (algebraMap κ M) ≫ c := by
  obtain ⟨B, pr, h, -⟩ := base_change.1 K κ (algebraMap K κ) A.X
  obtain ⟨z, hz⟩ := h.exists_up (specOver κ M) y.left ((Over.w y).trans (by
    change spec _ = spec _ ≫ spec _
    rw [spec_comp, ← IsScalarTower.algebraMap_eq]))
  obtain ⟨a, -, ha⟩ := const_line e B z
  exact ⟨a ≫ pr, by rw [← hz, ha, Category.assoc]⟩

end Abel
end SectionsAndComplements.Jac
