import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SmoothProperCurveFiniteMap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.ResidueFibrewiseCriterion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.TensorSectionsIsDomain
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.TwoChartMaps.PoleDatumTranscendental
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.SectionStalkDiscreteValuation
section
namespace FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_flat_aeval_of_twoChartPoleDatum

set_option autoImplicit false

universe u

open scoped TensorProduct
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PoleDatumAevalFlat

theorem flat_aeval_of_injective {κ D : Type u} [Field κ] [CommRing D] [IsDomain D] [Algebra κ D] (y : D)
    (hinj : Function.Injective (Polynomial.aeval y : κ[X] →ₐ[κ] D)) :
    (Polynomial.aeval y : κ[X] →ₐ[κ] D).toRingHom.Flat := by
  letI : Algebra κ[X] D := (Polynomial.aeval y : κ[X] →ₐ[κ] D).toRingHom.toAlgebra
  haveI : Module.IsTorsionFree κ[X] D := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  show Module.Flat κ[X] D
  infer_instance

theorem flat_of_subsingleton {A D : Type u} [CommRing A] [CommRing D] [Subsingleton D] (φ : A →+* D) :
    φ.Flat := by
  letI : Algebra A D := φ.toAlgebra
  show Module.Flat A D
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ f _
  haveI : Subsingleton (N ⊗[A] D) := inferInstance
  exact Function.injective_of_subsingleton _

section Sections

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))

theorem flat_sections [Flat c] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Module.Flat R Γ(X, U) := by
  have h : RingHom.Flat (c.appLE ⊤ U le_top).hom :=
    HasRingHomProperty.appLE (P := @Flat) (f := c) inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have h2 : RingHom.Flat ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ U le_top).hom := by
    rw [CommRingCat.hom_comp]
    exact RingHom.Flat.comp
      (RingHom.Flat.of_bijective (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.bijective) h
  exact h2

theorem finitePresentation_sections [LocallyOfFinitePresentation c] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Algebra.FinitePresentation R Γ(X, U) := by
  have h : RingHom.FinitePresentation (c.appLE ⊤ U le_top).hom :=
    HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) (f := c) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have h2 : RingHom.FinitePresentation ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ U le_top).hom := by
    rw [CommRingCat.hom_comp]
    exact RingHom.finitePresentation_respectsIso.2 _
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv h
  exact h2

end Sections

section FibreMap

variable {R : Type u} [CommRing R] {B : Type u} [CommRing B] [Algebra R B] (f : B)
  (κ : Type u) [Field κ] [Algebra R κ]

theorem fibreMap_comp_polyEquivTensor
    [Algebra R[X] B] [IsScalarTower R R[X] B] (hX : algebraMap R[X] B Polynomial.X = f) :
    (Algebra.TensorProduct.map (AlgHom.id κ κ) (IsScalarTower.toAlgHom R R[X] B)).toRingHom.comp
        (polyEquivTensor R κ).toRingHom =
      (Polynomial.aeval ((1 : κ) ⊗ₜ[R] f) : κ[X] →ₐ[κ] κ ⊗[R] B).toRingHom := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [polyEquivTensor_apply, Algebra.algebraMap_eq_smul_one]
    first
    | rfl
    | (rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one])
  · simp [polyEquivTensor_apply, hX]

theorem flat_fibreMap_of_flat_aeval
    [Algebra R[X] B] [IsScalarTower R R[X] B] (hX : algebraMap R[X] B Polynomial.X = f)
    (h : (Polynomial.aeval ((1 : κ) ⊗ₜ[R] f) : κ[X] →ₐ[κ] κ ⊗[R] B).toRingHom.Flat) :
    (Algebra.TensorProduct.map (AlgHom.id κ κ) (IsScalarTower.toAlgHom R R[X] B)).toRingHom.Flat := by
  have key := fibreMap_comp_polyEquivTensor f κ hX
  have h1 : ((Algebra.TensorProduct.map (AlgHom.id κ κ) (IsScalarTower.toAlgHom R R[X] B)).toRingHom.comp
        (polyEquivTensor R κ).toRingHom).Flat := by
    rw [key]; exact h
  have h2 := RingHom.Flat.respectsIso.2 _ (polyEquivTensor R κ).symm.toRingEquiv h1

  have h3 : ((Algebra.TensorProduct.map (AlgHom.id κ κ) (IsScalarTower.toAlgHom R R[X] B)).toRingHom.comp
        (polyEquivTensor R κ).toRingHom).comp (polyEquivTensor R κ).symm.toRingEquiv.toRingHom =
      (Algebra.TensorProduct.map (AlgHom.id κ κ) (IsScalarTower.toAlgHom R R[X] B)).toRingHom := by
    refine RingHom.ext fun y => ?_
    show (Algebra.TensorProduct.map (AlgHom.id κ κ) (IsScalarTower.toAlgHom R R[X] B))
        ((polyEquivTensor R κ) ((polyEquivTensor R κ).symm y)) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  rw [h3] at h2
  exact h2

end FibreMap

theorem main
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.1.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    (Polynomial.aeval f : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Flat := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom c U

  haveI : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  haveI : Module.Flat R Γ(C, U) := flat_sections c hU
  haveI : Algebra.FinitePresentation R Γ(C, U) := finitePresentation_sections c hU

  letI algXB : Algebra R[X] Γ(C, U) := (Polynomial.aeval f : R[X] →ₐ[R] Γ(C, U)).toRingHom.toAlgebra
  haveI : IsScalarTower R R[X] Γ(C, U) := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap R Γ(C, U) r = (Polynomial.aeval f : R[X] →ₐ[R] Γ(C, U)) (algebraMap R R[X] r)
    rw [AlgHom.commutes]
  have hX : algebraMap R[X] Γ(C, U) Polynomial.X = f := Polynomial.aeval_X f

  show Module.Flat R[X] Γ(C, U)
  refine Module.Flat.of_finitePresentation_of_forall_flat_residueField_tensorProduct
    (R := R) (A := R[X]) (B := Γ(C, U)) fun p _ => ?_
  refine flat_fibreMap_of_flat_aeval f p.ResidueField hX ?_
  by_cases hne : Nontrivial (p.ResidueField ⊗[R] Γ(C, U))
  · haveI := AlgebraicGeometry.isDomain_tensorProduct_sections_of_geometricallyIntegral c U hU
      p.ResidueField hne
    exact flat_aeval_of_injective _
      (AlgebraicGeometry.SmoothProperCurve.injective_aeval_tensor_of_twoChartPoleDatum
        R c ε U V hU hV hUV hUε f g hf hg hfg p.ResidueField hne)
  · haveI : Subsingleton (p.ResidueField ⊗[R] Γ(C, U)) := not_nontrivial_iff_subsingleton.mp hne
    exact flat_of_subsingleton _

end PoleDatumAevalFlat

open scoped TensorProduct in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve NeronModelInfra in

theorem solution
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.1.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    (Polynomial.aeval f : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Flat :=
  PoleDatumAevalFlat.main R c ε U V hU hV hUV hUε f g hf hg hfg
end S_AlgebraicGeometry_SmoothProperCurve_flat_aeval_of_twoChartPoleDatum
end FermatProofs
end
section

universe u

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
  NeronModelInfra

theorem AlgebraicGeometry.SmoothProperCurve.flat_aeval_of_twoChartPoleDatum
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.1.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    (Polynomial.aeval f : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Flat := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_flat_aeval_of_twoChartPoleDatum.solution
end
section
namespace FermatProofs.S_Algebra_finrank_quotient_span_sub_eq_of_isLocalization_away_of_mul_eq_one

set_option autoImplicit false

universe u

open Polynomial
open scoped TensorProduct

namespace GLUE

section Identification

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
  [Algebra R[X] A] [IsScalarTower R R[X] A]
  (S : Type u) [CommRing S] [Algebra R S] [Algebra R[X] S] [IsScalarTower R R[X] S]
  (f : A) (s : S) (hf : algebraMap R[X] A X = f) (hs : algebraMap R[X] S X = s)

abbrev levelSetIdeal : Ideal (S ⊗[R] A) := Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}

noncomputable def fwd : S ⊗[R] A →ₐ[S] S ⊗[R[X]] A :=
  AlgHom.liftEquiv R S A (S ⊗[R[X]] A)
    ((Algebra.TensorProduct.includeRight (R := R[X]) (A := S) (B := A)).restrictScalars R)

@[scoped simp] theorem fwd_tmul (x : S) (a : A) : fwd R A S (x ⊗ₜ[R] a) = x ⊗ₜ[R[X]] a := by
  rw [fwd, AlgHom.liftEquiv_tmul, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

include hf hs in
theorem fwd_rel : fwd R A S ((1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)) = 0 := by
  rw [map_sub, fwd_tmul, fwd_tmul, ← hf, ← hs, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, sub_self]

noncomputable def fwdQ : (S ⊗[R] A ⧸ levelSetIdeal R A S f s) →ₐ[S] S ⊗[R[X]] A :=
  Ideal.Quotient.liftₐ (levelSetIdeal R A S f s) (fwd R A S) (by
    intro a ha
    rw [← RingHom.mem_ker]
    refine (Ideal.span_le.mpr ?_) ha
    rintro _ rfl
    exact fwd_rel R A S f s hf hs)

@[scoped simp] theorem fwdQ_mk (t : S ⊗[R] A) :
    fwdQ R A S f s hf hs (Ideal.Quotient.mk _ t) = fwd R A S t := rfl

noncomputable def toLevelSetQuotient : A →ₐ[R] (S ⊗[R] A ⧸ levelSetIdeal R A S f s) :=
  (Ideal.Quotient.mkₐ R (levelSetIdeal R A S f s)).comp
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A))

@[scoped simp] theorem toLevelSetQuotient_apply (a : A) :
    toLevelSetQuotient R A S f s a = Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] a) := rfl

include hf hs in

theorem toLevelSetQuotient_comp :
    (toLevelSetQuotient R A S f s).comp (IsScalarTower.toAlgHom R R[X] A) =
      IsScalarTower.toAlgHom R R[X] (S ⊗[R] A ⧸ levelSetIdeal R A S f s) := by
  refine Polynomial.algHom_ext ?_
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', toLevelSetQuotient_apply, hf]
  rw [IsScalarTower.algebraMap_apply R[X] (S ⊗[R] A) (S ⊗[R] A ⧸ levelSetIdeal R A S f s),
    Ideal.Quotient.algebraMap_eq, Algebra.TensorProduct.algebraMap_apply, hs,
    Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

noncomputable def toLevelSetQuotientPolynomial : A →ₐ[R[X]] (S ⊗[R] A ⧸ levelSetIdeal R A S f s) :=
  { toLevelSetQuotient R A S f s with
    commutes' := fun p => by
      have := congrArg (fun φ : R[X] →ₐ[R] _ => φ p) (toLevelSetQuotient_comp R A S f s hf hs)
      simpa using this }

@[scoped simp] theorem toLevelSetQuotientPolynomial_apply (a : A) :
    toLevelSetQuotientPolynomial R A S f s hf hs a = Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] a) := rfl

noncomputable def bwd : S ⊗[R[X]] A →ₐ[S] (S ⊗[R] A ⧸ levelSetIdeal R A S f s) :=
  AlgHom.liftEquiv R[X] S A _ (toLevelSetQuotientPolynomial R A S f s hf hs)

@[scoped simp] theorem bwd_tmul (x : S) (a : A) :
    bwd R A S f s hf hs (x ⊗ₜ[R[X]] a) = Ideal.Quotient.mk _ (x ⊗ₜ[R] a) := by
  rw [bwd, AlgHom.liftEquiv_tmul, toLevelSetQuotientPolynomial_apply]
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply S (S ⊗[R] A) (S ⊗[R] A ⧸ levelSetIdeal R A S f s),
    Ideal.Quotient.algebraMap_eq, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rfl

noncomputable def levelSetEquiv : (S ⊗[R] A ⧸ levelSetIdeal R A S f s) ≃ₐ[S] S ⊗[R[X]] A :=
  AlgEquiv.ofAlgHom (fwdQ R A S f s hf hs) (bwd R A S f s hf hs)
    (by
      refine Algebra.TensorProduct.ext' fun x a => ?_
      simp)
    (by
      refine Ideal.Quotient.algHom_ext _ (Algebra.TensorProduct.ext' fun x a => ?_)
      simp)

end Identification

section FibreDim

variable (K : Type u) [Field K] (D : Type u) [CommRing D] [Algebra K D] [Algebra K[X] D] [IsScalarTower K K[X] D]

theorem finrank_quotient_span_sub [Module.Finite K[X] D] [Module.Free K[X] D] (x : K) :
    Module.finrank K (D ⧸ Ideal.span {algebraMap K[X] D X - algebraMap K D x}) = Module.finrank K[X] D := by

  letI algKX : Algebra K[X] K := (Polynomial.aeval x : K[X] →ₐ[K] K).toRingHom.toAlgebra
  haveI : IsScalarTower K K[X] K := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap K K r = (Polynomial.aeval x : K[X] →ₐ[K] K) (algebraMap K K[X] r)
    rw [AlgHom.commutes]
  have hs : algebraMap K[X] K X = x := Polynomial.aeval_X x

  let e := levelSetEquiv K D K (algebraMap K[X] D X) x rfl hs

  let lid : K ⊗[K] D ≃ₐ[K] D := Algebra.TensorProduct.lid K D
  have hmap : Ideal.map lid (levelSetIdeal K D K (algebraMap K[X] D X) x) =
      Ideal.span {algebraMap K[X] D X - algebraMap K D x} := by
    rw [levelSetIdeal, Ideal.map_span, Set.image_singleton]
    congr 1
    simp [lid, Algebra.TensorProduct.lid_tmul, Algebra.smul_def]
  let q : (K ⊗[K] D ⧸ levelSetIdeal K D K (algebraMap K[X] D X) x) ≃ₐ[K]
      (D ⧸ Ideal.span {algebraMap K[X] D X - algebraMap K D x}) :=
    Ideal.quotientEquivAlg _ _ lid hmap.symm
  rw [← q.toLinearEquiv.finrank_eq, e.toLinearEquiv.finrank_eq]
  exact Module.finrank_baseChange

end FibreDim

end GLUE
p2m_reactivate "FermatProofs.S_Algebra_finrank_quotient_span_sub_eq_of_isLocalization_away_of_mul_eq_one.GLUE"

namespace GLUE

section Glued

variable {K : Type u} [Field K] {D E O : Type u} [CommRing D] [CommRing E] [CommRing O]
  [IsDomain D] [IsDomain E] [Algebra K D] [Algebra K E] [Algebra K O]
  (φ : D →ₐ[K] O) (ψ : E →ₐ[K] O) (a : D) (b : E)

theorem injective_aeval_of_glued (hφinj : Function.Injective φ) (hab : φ a * ψ b = 1)
    (hinj : Function.Injective (Polynomial.aeval a : K[X] →ₐ[K] D)) :
    Function.Injective (Polynomial.aeval b : K[X] →ₐ[K] E) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  haveI : Invertible (ψ b) := ⟨φ a, hab, by rw [mul_comm]; exact hab⟩
  have h1 : Polynomial.eval₂ (algebraMap K O) (ψ b) P = 0 := by
    rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, hP, map_zero]
  have h2 : Polynomial.eval₂ (algebraMap K O) (⅟ (ψ b)) P.reverse = 0 :=
    (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap K O) (ψ b) P).mpr h1
  have hinv : ⅟ (ψ b) = φ a := invOf_eq_right_inv (by rw [mul_comm]; exact hab)
  have h3 : φ (Polynomial.aeval a P.reverse) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, ← hinv]
    exact h2
  rw [← map_zero φ] at h3
  have h4 : P.reverse = 0 := by
    rw [← map_zero (Polynomial.aeval a : K[X] →ₐ[K] D)] at h3
    exact hinj (hφinj h3)
  exact Polynomial.reverse_eq_zero.mp h4

end Glued
p2m_reactivate "FermatProofs.S_Algebra_finrank_quotient_span_sub_eq_of_isLocalization_away_of_mul_eq_one.GLUE"

section Laurent

open LaurentPolynomial

variable {K : Type u} [Field K] {D O : Type u} [CommRing D] [CommRing O] [Algebra K D] [Algebra K O]
  [Algebra K[X] D] [IsScalarTower K K[X] D]

theorem finrank_laurent_eq [Module.Free K[X] D] (φ : D →ₐ[K] O)
    (hloc : letI := φ.toRingHom.toAlgebra; IsLocalization.Away (algebraMap K[X] D X) O)
    (hunit : IsUnit ((φ.toRingHom.comp (algebraMap K[X] D)) X)) :
    letI : Algebra K[T;T⁻¹] O := (IsLocalization.Away.lift (X : K[X]) hunit).toAlgebra
    Module.finrank K[T;T⁻¹] O = Module.finrank K[X] D := by
  letI algDO : Algebra D O := φ.toRingHom.toAlgebra
  letI algXO : Algebra K[X] O := (φ.toRingHom.comp (algebraMap K[X] D)).toAlgebra
  haveI : IsScalarTower K[X] D O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI algTO : Algebra K[T;T⁻¹] O := (IsLocalization.Away.lift (X : K[X]) hunit).toAlgebra
  haveI : IsScalarTower K[X] K[T;T⁻¹] O := IsScalarTower.of_algebraMap_eq fun p =>
    (IsLocalization.Away.lift_eq (X : K[X]) hunit p).symm
  have hM : Algebra.algebraMapSubmonoid D (Submonoid.powers (X : K[X])) =
      Submonoid.powers (algebraMap K[X] D X) := by
    show Submonoid.map _ _ = _
    rw [Submonoid.map_powers]
  haveI : IsLocalization (Algebra.algebraMapSubmonoid D (Submonoid.powers (X : K[X]))) O := by
    rw [hM]; exact hloc
  haveI : IsLocalizedModule (Submonoid.powers (X : K[X])) (IsScalarTower.toAlgHom K[X] D O).toLinearMap :=
    inferInstance
  have hBC := IsLocalizedModule.isBaseChange (Submonoid.powers (X : K[X])) K[T;T⁻¹]
    (IsScalarTower.toAlgHom K[X] D O).toLinearMap
  rw [← hBC.equiv.finrank_eq]
  exact Module.finrank_baseChange

end Laurent
p2m_reactivate "FermatProofs.S_Algebra_finrank_quotient_span_sub_eq_of_isLocalization_away_of_mul_eq_one.GLUE"

theorem main {K : Type u} [Field K] {D E O : Type u} [CommRing D] [CommRing E] [CommRing O]
    [IsDomain D] [IsDomain E] [Algebra K D] [Algebra K E] [Algebra K O]
    (φ : D →ₐ[K] O) (ψ : E →ₐ[K] O) (a : D) (b : E)
    (hφ : letI := φ.toRingHom.toAlgebra; IsLocalization.Away a O)
    (hψ : letI := ψ.toRingHom.toAlgebra; IsLocalization.Away b O)
    (hab : φ a * ψ b = 1)
    (hfinD : (Polynomial.aeval a : K[X] →ₐ[K] D).toRingHom.Finite)
    (hfinE : (Polynomial.aeval b : K[X] →ₐ[K] E).toRingHom.Finite)
    (hinj : Function.Injective (Polynomial.aeval a : K[X] →ₐ[K] D))
    (x : K) :
    Module.finrank K (D ⧸ Ideal.span {a - algebraMap K D x}) =
      Module.finrank K (E ⧸ Ideal.span {b}) := by

  have ha0 : a ≠ 0 := by
    intro h
    have : (Polynomial.aeval a : K[X] →ₐ[K] D) X = (Polynomial.aeval a : K[X] →ₐ[K] D) 0 := by
      rw [Polynomial.aeval_X, map_zero, h]
    exact Polynomial.X_ne_zero (hinj this)
  have hφinj : Function.Injective φ := by
    letI := φ.toRingHom.toAlgebra
    exact IsLocalization.injective (M := Submonoid.powers a) O
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
  have hinjE := injective_aeval_of_glued φ ψ a b hφinj hab hinj

  letI algXD : Algebra K[X] D := (Polynomial.aeval a : K[X] →ₐ[K] D).toRingHom.toAlgebra
  letI algXE : Algebra K[X] E := (Polynomial.aeval b : K[X] →ₐ[K] E).toRingHom.toAlgebra
  haveI : IsScalarTower K K[X] D := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap K D r = (Polynomial.aeval a : K[X] →ₐ[K] D) (algebraMap K K[X] r)
    rw [AlgHom.commutes]
  haveI : IsScalarTower K K[X] E := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap K E r = (Polynomial.aeval b : K[X] →ₐ[K] E) (algebraMap K K[X] r)
    rw [AlgHom.commutes]
  haveI : Module.Finite K[X] D := hfinD
  haveI : Module.Finite K[X] E := hfinE
  haveI : Module.IsTorsionFree K[X] D := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  haveI : Module.IsTorsionFree K[X] E := Module.isTorsionFree_iff_algebraMap_injective.mpr hinjE
  have haX : algebraMap K[X] D X = a := Polynomial.aeval_X a
  have hbX : algebraMap K[X] E X = b := Polynomial.aeval_X b

  have hD : Module.finrank K (D ⧸ Ideal.span {a - algebraMap K D x}) = Module.finrank K[X] D := by
    rw [← haX]; exact finrank_quotient_span_sub K D x
  have hE : Module.finrank K (E ⧸ Ideal.span {b}) = Module.finrank K[X] E := by
    have := finrank_quotient_span_sub K E 0
    rwa [map_zero, sub_zero, hbX] at this
  rw [hD, hE]

  have hua : IsUnit (φ a) := ⟨⟨φ a, ψ b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩
  have hub : IsUnit (ψ b) := ⟨⟨ψ b, φ a, by rw [mul_comm]; exact hab, hab⟩, rfl⟩
  have hunitD : IsUnit ((φ.toRingHom.comp (algebraMap K[X] D)) X) := by
    show IsUnit (φ (algebraMap K[X] D X)); rw [haX]; exact hua
  have hunitE : IsUnit ((ψ.toRingHom.comp (algebraMap K[X] E)) X) := by
    show IsUnit (ψ (algebraMap K[X] E X)); rw [hbX]; exact hub
  have h1 := finrank_laurent_eq φ (by rw [haX]; exact hφ) hunitD
  have h2 := finrank_laurent_eq ψ (by rw [hbX]; exact hψ) hunitE
  rw [← h1, ← h2]

  let α₁ : LaurentPolynomial K →+* O := IsLocalization.Away.lift (X : K[X]) hunitD
  let α₂ : LaurentPolynomial K →+* O := IsLocalization.Away.lift (X : K[X]) hunitE
  have hc : α₂.comp (LaurentPolynomial.invert (R := K)).toRingEquiv.toRingHom =
      (RingEquiv.refl O).toRingHom.comp α₁ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
    refine Polynomial.ringHom_ext (fun k => ?_) ?_
    ·
      have e1 : algebraMap K[X] (LaurentPolynomial K) (Polynomial.C k) = LaurentPolynomial.C k := by
        rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_ringEquiv, e1, LaurentPolynomial.invert_C,
        RingEquiv.refl_apply]
      rw [← e1, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
      show ψ ((Polynomial.aeval b : K[X] →ₐ[K] E) (Polynomial.C k)) =
        φ ((Polynomial.aeval a : K[X] →ₐ[K] D) (Polynomial.C k))
      rw [Polynomial.aeval_C, Polynomial.aeval_C, AlgHom.commutes, AlgHom.commutes]
    ·
      have eX : algebraMap K[X] (LaurentPolynomial K) Polynomial.X = LaurentPolynomial.T 1 := by
        rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
      have hα₂X : α₂ (LaurentPolynomial.T 1) = ψ b := by
        rw [← eX]; show IsLocalization.Away.lift _ hunitE _ = _
        rw [IsLocalization.Away.lift_eq]; show ψ (algebraMap K[X] E X) = ψ b; rw [hbX]
      have hα₁X : α₁ (LaurentPolynomial.T 1) = φ a := by
        rw [← eX]; show IsLocalization.Away.lift _ hunitD _ = _
        rw [IsLocalization.Away.lift_eq]; show φ (algebraMap K[X] D X) = φ a; rw [haX]
      have hα₂inv : α₂ (LaurentPolynomial.T (-1)) = φ a := by
        have hprod : α₂ (LaurentPolynomial.T (-1)) * ψ b = 1 := by
          rw [← hα₂X, ← map_mul, ← LaurentPolynomial.T_add]; simp
        calc α₂ (LaurentPolynomial.T (-1)) = α₂ (LaurentPolynomial.T (-1)) * (ψ b * φ a) := by
              rw [mul_comm (ψ b), hab, mul_one]
          _ = φ a := by rw [← mul_assoc, hprod, one_mul]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_ringEquiv, eX, LaurentPolynomial.invert_T,
        RingEquiv.refl_apply]
      rw [hα₂inv, hα₁X]
  exact @Algebra.finrank_eq_of_equiv_equiv (LaurentPolynomial K) O _ _ α₁.toAlgebra
    (LaurentPolynomial K) O _ _ α₂.toAlgebra (LaurentPolynomial.invert (R := K)).toRingEquiv
    (RingEquiv.refl O) hc

end GLUE
p2m_reactivate "FermatProofs.S_Algebra_finrank_quotient_span_sub_eq_of_isLocalization_away_of_mul_eq_one.GLUE"

open Polynomial in
theorem solution
    {K : Type u} [Field K] {D E O : Type u} [CommRing D] [CommRing E] [CommRing O]
    [IsDomain D] [IsDomain E] [Algebra K D] [Algebra K E] [Algebra K O]
    (φ : D →ₐ[K] O) (ψ : E →ₐ[K] O) (a : D) (b : E)
    (hφ : letI := φ.toRingHom.toAlgebra; IsLocalization.Away a O)
    (hψ : letI := ψ.toRingHom.toAlgebra; IsLocalization.Away b O)
    (hab : φ a * ψ b = 1)
    (hfinD : (Polynomial.aeval a : K[X] →ₐ[K] D).toRingHom.Finite)
    (hfinE : (Polynomial.aeval b : K[X] →ₐ[K] E).toRingHom.Finite)
    (hinj : Function.Injective (Polynomial.aeval a : K[X] →ₐ[K] D))
    (x : K) :
    Module.finrank K (D ⧸ Ideal.span {a - algebraMap K D x}) =
      Module.finrank K (E ⧸ Ideal.span {b}) :=
  GLUE.main φ ψ a b hφ hψ hab hfinD hfinE hinj x
end S_Algebra_finrank_quotient_span_sub_eq_of_isLocalization_away_of_mul_eq_one
end FermatProofs
end
section

universe u

open Polynomial

theorem Algebra.finrank_quotient_span_sub_eq_of_isLocalization_away_of_mul_eq_one
    {K : Type u} [Field K] {D E O : Type u} [CommRing D] [CommRing E] [CommRing O]
    [IsDomain D] [IsDomain E] [Algebra K D] [Algebra K E] [Algebra K O]
    (φ : D →ₐ[K] O) (ψ : E →ₐ[K] O) (a : D) (b : E)
    (hφ : letI := φ.toRingHom.toAlgebra; IsLocalization.Away a O)
    (hψ : letI := ψ.toRingHom.toAlgebra; IsLocalization.Away b O)
    (hab : φ a * ψ b = 1)
    (hfinD : (Polynomial.aeval a : K[X] →ₐ[K] D).toRingHom.Finite)
    (hfinE : (Polynomial.aeval b : K[X] →ₐ[K] E).toRingHom.Finite)
    (hinj : Function.Injective (Polynomial.aeval a : K[X] →ₐ[K] D))
    (x : K) :
    Module.finrank K (D ⧸ Ideal.span {a - algebraMap K D x}) =
      Module.finrank K (E ⧸ Ideal.span {b}) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_finrank_quotient_span_sub_eq_of_isLocalization_away_of_mul_eq_one.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_nontrivial_tensor_sections_of_twoChartPoleDatum

set_option autoImplicit false

universe u

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PoleDatumNontrivialSections

theorem exists_mem_fibre_not_mem_range
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (y : Spec (CommRingCat.of R)) :
    ∃ u : C, c.base u = y ∧ u ∉ Set.range ε.1.base := by

  let F := c.fiber y
  let ι := c.fiberι y
  let q := c.fiberToSpecResidueField y
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange 1
  haveI hsrd : SmoothOfRelativeDimension 1 q := by
    show SmoothOfRelativeDimension 1 (pullback.snd _ _)
    exact MorphismProperty.pullback_snd _ _ inferInstance
  let p : Spec ((Spec (CommRingCat.of R)).residueField y) ⟶ F :=
    pullback.lift ((Spec (CommRingCat.of R)).fromSpecResidueField y ≫ ε.1) (𝟙 _)
      (by rw [Category.assoc, ε.2, Category.comp_id, Category.id_comp])
  have hp : p ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hpι : p ≫ ι = (Spec (CommRingCat.of R)).fromSpecResidueField y ≫ ε.1 := pullback.lift_fst _ _ _

  let x₀ : F := p.base (IsLocalRing.closedPoint ((Spec (CommRingCat.of R)).residueField y))
  haveI hdvr : IsDiscreteValuationRing (F.presheaf.stalk x₀) :=
    @AlgebraicGeometry.SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_section _ _ F q
      inferInstance hsrd p hp

  let S := F.presheaf.stalk x₀
  let η : Spec (F.presheaf.stalk x₀) := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ≠ IsLocalRing.closedPoint S := by
    intro h
    have := congrArg PrimeSpectrum.asIdeal h
    exact IsDiscreteValuationRing.not_a_field S this.symm
  let u' : F := (F.fromSpecStalk x₀).base η
  have hu' : u' ≠ x₀ := by
    intro h
    apply hη
    apply (F.fromSpecStalk x₀).isEmbedding.injective
    change (F.fromSpecStalk x₀).base η = (F.fromSpecStalk x₀).base (IsLocalRing.closedPoint S)
    erw [Scheme.fromSpecStalk_closedPoint]
    exact h

  refine ⟨ι.base u', ?_, ?_⟩
  · have : ι.base u' ∈ Set.range (c.fiberι y).base := ⟨u', rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  · rintro ⟨y', hy'⟩

    have hcε : ∀ z, c.base (ε.1.base z) = z := fun z => by
      have := Scheme.Hom.comp_apply ε.1 c z
      rw [ε.2] at this
      exact this.symm
    have hyy : y' = y := by
      have h1 := hcε y'
      rw [hy'] at h1
      have : ι.base u' ∈ Set.range (c.fiberι y).base := ⟨u', rfl⟩
      rw [Scheme.Hom.range_fiberι] at this
      rw [← h1]; exact this
    subst hyy
    apply hu'
    apply ι.isEmbedding.injective
    rw [← hy']
    show _ = ι.base (p.base _)
    rw [← Scheme.Hom.comp_apply, hpι, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

end PoleDatumNontrivialSections

namespace PoleDatumNontrivialSections

theorem nontrivial_tensor_fields {R : Type u} [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime]
    (K F : Type u) [Field K] [Field F] [Algebra R K] [Algebra R F]
    (hK : ∀ r, algebraMap R K r = 0 ↔ r ∈ 𝔭) (hF : ∀ r, algebraMap R F r = 0 ↔ r ∈ 𝔭) :
    Nontrivial (K ⊗[R] F) := by
  let κ := 𝔭.ResidueField

  have liftable : ∀ (L : Type u) [Field L] [Algebra R L], (∀ r, algebraMap R L r = 0 ↔ r ∈ 𝔭) →
      𝔭.primeCompl ≤ (IsUnit.submonoid L).comap (algebraMap R L) := by
    intro L _ _ hL r hr
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, isUnit_iff_ne_zero, ne_eq, hL]
    exact hr
  have hK' : 𝔭 ≤ RingHom.ker (algebraMap R K) := fun r hr => (hK r).mpr hr
  have hF' : 𝔭 ≤ RingHom.ker (algebraMap R F) := fun r hr => (hF r).mpr hr
  letI algK : Algebra κ K := (Ideal.ResidueField.lift 𝔭 (algebraMap R K) hK' (liftable K hK)).toAlgebra
  letI algF : Algebra κ F := (Ideal.ResidueField.lift 𝔭 (algebraMap R F) hF' (liftable F hF)).toAlgebra
  haveI : IsScalarTower R κ K := IsScalarTower.of_algebraMap_eq fun r =>
    (Ideal.ResidueField.lift_algebraMap 𝔭 (algebraMap R K) hK' _ r).symm
  haveI : IsScalarTower R κ F := IsScalarTower.of_algebraMap_eq fun r =>
    (Ideal.ResidueField.lift_algebraMap 𝔭 (algebraMap R F) hF' _ r).symm

  haveI : Nontrivial (K ⊗[κ] F) := inferInstance

  let L : K ⊗[R] F →ₗ[R] K ⊗[κ] F :=
    TensorProduct.lift
      { toFun := fun k => { toFun := fun f => k ⊗ₜ[κ] f
                            map_add' := fun a b => TensorProduct.tmul_add _ _ _
                            map_smul' := fun r f => by
                              simp only [RingHom.id_apply]
                              rw [← algebraMap_smul κ r f, TensorProduct.tmul_smul, algebraMap_smul] }
        map_add' := fun a b => by ext f; exact TensorProduct.add_tmul _ _ _
        map_smul' := fun r k => by
          ext f
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
          rw [← algebraMap_smul κ r k, ← algebraMap_smul κ r (k ⊗ₜ[κ] f), TensorProduct.smul_tmul'] }
  have hL : L ((1 : K) ⊗ₜ[R] (1 : F)) = (1 : K ⊗[κ] F) := by
    simp [L, TensorProduct.lift.tmul, Algebra.TensorProduct.one_def]
  refine ⟨⟨(1 : K) ⊗ₜ[R] (1 : F), 0, fun h => ?_⟩⟩
  have := congrArg L h
  rw [hL, map_zero] at this
  exact one_ne_zero this

theorem eval_algebraMap_eq_zero_iff
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {U : C.Opens} (u : C) (hu : u ∈ U) (r : R) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    (C.evaluation U u hu).hom (algebraMap R Γ(C, U) r) = 0 ↔ r ∈ (c.base u).asIdeal := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
  rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom]
  erw [Scheme.evaluation_eq_zero_iff_notMem_basicOpen, Scheme.basicOpen_appLE, basicOpen_eq_of_affine]
  rw [TopologicalSpace.Opens.mem_inf, not_and]
  constructor
  · intro h
    have h2 : u ∉ c ⁻¹ᵁ PrimeSpectrum.basicOpen r := h hu
    change ¬ (c.base u ∈ PrimeSpectrum.basicOpen r) at h2
    exact not_not.mp ((not_congr (PrimeSpectrum.mem_basicOpen r (c.base u))).mp h2)
  · intro hr _
    change ¬ (c.base u ∈ PrimeSpectrum.basicOpen r)
    exact fun h => ((PrimeSpectrum.mem_basicOpen r (c.base u)).mp h) hr

theorem main
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.1.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (K : Type u) [Field K] [Algebra R K] :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Nontrivial (K ⊗[R] Γ(C, U)) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
  haveI : (RingHom.ker (algebraMap R K)).IsPrime := RingHom.ker_isPrime _

  let y : Spec (CommRingCat.of R) := ⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩
  obtain ⟨u, hcu, hur⟩ := exists_mem_fibre_not_mem_range c ε y
  have hu : u ∈ U := (hUε u).mpr hur

  let ev : Γ(C, U) →+* C.residueField u := (C.evaluation U u hu).hom
  letI algRF : Algebra R (C.residueField u) := (ev.comp (algebraMap R Γ(C, U))).toAlgebra
  let evₐ : Γ(C, U) →ₐ[R] C.residueField u :=
    { ev with commutes' := fun _ => rfl }
  have hF : ∀ r : R, algebraMap R (C.residueField u) r = 0 ↔ r ∈ RingHom.ker (algebraMap R K) := by
    intro r
    show ev (algebraMap R Γ(C, U) r) = 0 ↔ _
    rw [eval_algebraMap_eq_zero_iff c u hu r, hcu]
  have hK : ∀ r : R, algebraMap R K r = 0 ↔ r ∈ RingHom.ker (algebraMap R K) := fun r => Iff.rfl
  haveI := nontrivial_tensor_fields (RingHom.ker (algebraMap R K)) K (C.residueField u) hK hF
  exact (Algebra.TensorProduct.map (AlgHom.id K K) evₐ).toRingHom.domain_nontrivial

end PoleDatumNontrivialSections

open scoped TensorProduct in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve NeronModelInfra in

theorem solution
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.1.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (K : Type u) [Field K] [Algebra R K] :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Nontrivial (K ⊗[R] Γ(C, U)) :=
  PoleDatumNontrivialSections.main R c ε U V hU hV hUV hUε f g hf hg hfg K
end S_AlgebraicGeometry_SmoothProperCurve_nontrivial_tensor_sections_of_twoChartPoleDatum
end FermatProofs
end
section

universe u

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
  NeronModelInfra

theorem AlgebraicGeometry.SmoothProperCurve.nontrivial_tensor_sections_of_twoChartPoleDatum
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.1.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (K : Type u) [Field K] [Algebra R K] :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Nontrivial (K ⊗[R] Γ(C, U)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_nontrivial_tensor_sections_of_twoChartPoleDatum.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_finrank_levelSet_field_of_twoChartPoleDatum

set_option autoImplicit false

universe u

open scoped TensorProduct
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PoleDatumLevelSetRank

theorem finite_aeval_baseChange {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] (f : A)
    (hfin : (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.Finite)
    (L : Type u) [CommRing L] [Algebra R L] :
    (Polynomial.aeval ((1 : L) ⊗ₜ[R] f) : L[X] →ₐ[L] L ⊗[R] A).toRingHom.Finite := by
  classical
  letI baseAlgebraFirstSections : Algebra R[X] A := (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.toAlgebra
  haveI : Module.Finite R[X] A := hfin
  letI algLD : Algebra L[X] (L ⊗[R] A) :=
    (Polynomial.aeval ((1 : L) ⊗ₜ[R] f) : L[X] →ₐ[L] L ⊗[R] A).toRingHom.toAlgebra
  show Module.Finite L[X] (L ⊗[R] A)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R[X]) (M := A)
  refine ⟨⟨s.image (fun a => (1 : L) ⊗ₜ[R] a), ?_⟩⟩
  rw [Finset.coe_image, eq_top_iff]

  have key : ∀ (l : L) (a : A), l ⊗ₜ[R] a ∈
      Submodule.span L[X] ((fun a => (1 : L) ⊗ₜ[R] a) '' (s : Set A)) := by
    intro l a
    have ha : a ∈ Submodule.span R[X] (s : Set A) := by rw [hs]; trivial
    induction ha using Submodule.span_induction with
    | mem y hy =>
      have : l ⊗ₜ[R] y = (Polynomial.C l : L[X]) • ((1 : L) ⊗ₜ[R] y) := by
        show _ = (Polynomial.aeval ((1 : L) ⊗ₜ[R] f) (Polynomial.C l)) * _
        rw [Polynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul]
        simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hy, rfl⟩)
    | zero => simp
    | add y z _ _ hy hz => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hy hz
    | smul p y _ hy =>

      have : l ⊗ₜ[R] (p • y) = (p.map (algebraMap R L) : L[X]) • (l ⊗ₜ[R] y) := by
        show l ⊗ₜ[R] ((Polynomial.aeval f p) * y) = (Polynomial.aeval ((1 : L) ⊗ₜ[R] f) (p.map (algebraMap R L))) * _
        rw [Polynomial.aeval_map_algebraMap,
          show (Polynomial.aeval ((1 : L) ⊗ₜ[R] f) p : L ⊗[R] A) = (1 : L) ⊗ₜ[R] (Polynomial.aeval f p) from ?_,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [show ((1 : L) ⊗ₜ[R] f : L ⊗[R] A) = Algebra.TensorProduct.includeRight f from rfl,
          Polynomial.aeval_algHom_apply]
        rfl
      rw [this]
      exact Submodule.smul_mem _ _ hy
  rintro z -
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul l a => exact key l a
  | add z w hz hw => exact Submodule.add_mem _ hz hw

section Overlap

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))

theorem isLocalization_away_of_eq_basicOpen {U W : C.Opens} (hU : IsAffineOpen U) (f : Γ(C, U))
    (hW : W ≤ U) (h : W = C.basicOpen f) :
    letI := (C.presheaf.map (homOfLE hW).op).hom.toAlgebra
    IsLocalization.Away f Γ(C, W) := by
  subst h
  exact hU.isLocalization_basicOpen f

variable (L : Type u) [CommRing L] [Algebra R L]

theorem isLocalization_away_baseChange {U W : C.Opens} (hU : IsAffineOpen U) (f : Γ(C, U))
    (hW : W ≤ U) (h : W = C.basicOpen f) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c W
    letI := (Algebra.TensorProduct.map (AlgHom.id L L)
      (Scheme.TwoAffineOpenCover.restrictAlgHom c hW)).toRingHom.toAlgebra
    IsLocalization.Away ((1 : L) ⊗ₜ[R] f) (L ⊗[R] Γ(C, W)) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom c W
  letI algUW : Algebra Γ(C, U) Γ(C, W) := (C.presheaf.map (homOfLE hW).op).hom.toAlgebra
  haveI : IsScalarTower R Γ(C, U) Γ(C, W) := IsScalarTower.of_algebraMap_eq fun r =>
    ((Scheme.TwoAffineOpenCover.restrictAlgHom c hW).commutes r).symm
  haveI : IsLocalization.Away f Γ(C, W) := isLocalization_away_of_eq_basicOpen hU f hW h
  have hρ : Scheme.TwoAffineOpenCover.restrictAlgHom c hW = IsScalarTower.toAlgHom R Γ(C, U) Γ(C, W) := by
    ext x; rfl
  letI alg : Algebra (L ⊗[R] Γ(C, U)) (L ⊗[R] Γ(C, W)) :=
    (Algebra.TensorProduct.map (AlgHom.id L L)
      (Scheme.TwoAffineOpenCover.restrictAlgHom c hW)).toRingHom.toAlgebra
  have H : (algebraMap (L ⊗[R] (C.presheaf.obj (Opposite.op U))) (L ⊗[R] (C.presheaf.obj (Opposite.op W)))).comp
        Algebra.TensorProduct.includeRight.toRingHom =
      Algebra.TensorProduct.includeRight.toRingHom.comp
        (algebraMap (C.presheaf.obj (Opposite.op U)) (C.presheaf.obj (Opposite.op W))) := by
    ext t
    show (Algebra.TensorProduct.map (AlgHom.id L L) (Scheme.TwoAffineOpenCover.restrictAlgHom c hW))
      ((1 : L) ⊗ₜ[R] t) = (1 : L) ⊗ₜ[R] (algebraMap (C.presheaf.obj (Opposite.op U)) (C.presheaf.obj (Opposite.op W)) t)
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have hloc := IsLocalization.tensorProduct_tensorProduct_right R L (Submonoid.powers f)
    (C.presheaf.obj (Opposite.op W)) H
  rw [Submonoid.map_powers] at hloc
  exact hloc

end Overlap

end PoleDatumLevelSetRank

namespace PoleDatumLevelSetRank

theorem finrank_quotient_tmul {R : Type u} [CommRing R] [Nontrivial R] {B : Type u} [CommRing B] [Algebra R B] (g : B)
    (L : Type u) [Field L] [Algebra R L] [Module.Free R (B ⧸ Ideal.span {g})] :
    Module.finrank L (L ⊗[R] B ⧸ Ideal.span {(1 : L) ⊗ₜ[R] g}) = Module.finrank R (B ⧸ Ideal.span {g}) := by
  let q : B →ₐ[R] B ⧸ Ideal.span {g} := Ideal.Quotient.mkₐ R (Ideal.span {g})
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let θ : L ⊗[R] B →ₐ[L] L ⊗[R] (B ⧸ Ideal.span {g}) := Algebra.TensorProduct.map (AlgHom.id L L) q
  have hθ : Function.Surjective θ := by
    have : ⇑θ = ⇑(LinearMap.lTensor L q.toLinearMap) := by
      ext z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul l b => simp [θ, Algebra.TensorProduct.map_tmul]
      | add z w hz hw => simp only [map_add, hz, hw]
    rw [this]
    exact LinearMap.lTensor_surjective L hq
  have hker : RingHom.ker θ.toRingHom = Ideal.span {(1 : L) ⊗ₜ[R] g} := by
    have h1 : RingHom.ker θ.toRingHom = RingHom.ker (Algebra.TensorProduct.map (AlgHom.id R L) q) := by
      ext z
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      try rfl
    rw [h1, Algebra.TensorProduct.lTensor_ker q hq]
    have hkq : RingHom.ker q = Ideal.span {g} := Ideal.mk_ker
    rw [hkq, Ideal.map_span, Set.image_singleton]
    rfl
  have e₁ := Ideal.quotientKerAlgEquivOfSurjective hθ
  have e₂ := Ideal.quotientEquivAlgOfEq L hker
  rw [← e₂.toLinearEquiv.finrank_eq]
  exact e₁.toLinearEquiv.finrank_eq.trans Module.finrank_baseChange

theorem main
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.1.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (m : ℕ)
    (hfree : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      Module.Free R (Γ(C, V) ⧸ Ideal.span {g}))
    (hrank : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      Module.finrank R (Γ(C, V) ⧸ Ideal.span {g}) = m)
    (hfin : letI := Scheme.TwoAffineOpenCover.algebraOfHom c U;
      (Polynomial.aeval f : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Finite)
    (hfinV : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      (Polynomial.aeval g : Polynomial R →ₐ[R] Γ(C, V)).toRingHom.Finite)
    (L : Type u) [Field L] [Algebra R L] (x : L) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Module.finrank L (L ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : L) ⊗ₜ[R] f - x ⊗ₜ[R] (1 : Γ(C, U))}) = m := by
  letI aU := Scheme.TwoAffineOpenCover.algebraOfHom c U
  letI aV := Scheme.TwoAffineOpenCover.algebraOfHom c V
  letI aW := Scheme.TwoAffineOpenCover.algebraOfHom c (U ⊓ V)

  let ρU := Scheme.TwoAffineOpenCover.restrictAlgHom c (inf_le_left : U ⊓ V ≤ U)
  let ρV := Scheme.TwoAffineOpenCover.restrictAlgHom c (inf_le_right : U ⊓ V ≤ V)
  let φ := Algebra.TensorProduct.map (AlgHom.id L L) ρU
  let ψ := Algebra.TensorProduct.map (AlgHom.id L L) ρV
  have hφ := isLocalization_away_baseChange c L hU f (inf_le_left : U ⊓ V ≤ U) hf
  have hψ := isLocalization_away_baseChange c L hV g (inf_le_right : U ⊓ V ≤ V) hg
  have hab : φ ((1 : L) ⊗ₜ[R] f) * ψ ((1 : L) ⊗ₜ[R] g) = 1 := by
    show (Algebra.TensorProduct.map (AlgHom.id L L) ρU) ((1 : L) ⊗ₜ[R] f) *
      (Algebra.TensorProduct.map (AlgHom.id L L) ρV) ((1 : L) ⊗ₜ[R] g) = 1
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    show ((AlgHom.id L L) 1 * (AlgHom.id L L) 1) ⊗ₜ[R] ((C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g) = 1
    rw [hfg, map_one, one_mul]
    rfl

  haveI hneU := AlgebraicGeometry.SmoothProperCurve.nontrivial_tensor_sections_of_twoChartPoleDatum
    R c ε U V hU hV hUV hUε f g hf hg hfg L
  haveI : IsDomain (L ⊗[R] Γ(C, U)) :=
    AlgebraicGeometry.isDomain_tensorProduct_sections_of_geometricallyIntegral c U hU L hneU
  have hinj := AlgebraicGeometry.SmoothProperCurve.injective_aeval_tensor_of_twoChartPoleDatum
    R c ε U V hU hV hUV hUε f g hf hg hfg L hneU
  have ha0 : ((1 : L) ⊗ₜ[R] f : L ⊗[R] Γ(C, U)) ≠ 0 := by
    intro h
    have : (Polynomial.aeval ((1 : L) ⊗ₜ[R] f) : L[X] →ₐ[L] L ⊗[R] Γ(C, U)) X =
        (Polynomial.aeval ((1 : L) ⊗ₜ[R] f) : L[X] →ₐ[L] L ⊗[R] Γ(C, U)) 0 := by
      rw [Polynomial.aeval_X, map_zero, h]
    exact Polynomial.X_ne_zero (hinj this)
  have hφinj : Function.Injective φ := by
    letI := φ.toRingHom.toAlgebra
    exact IsLocalization.injective (M := Submonoid.powers ((1 : L) ⊗ₜ[R] f)) _
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
  haveI : Nontrivial (L ⊗[R] Γ(C, U ⊓ V)) := hφinj.nontrivial
  haveI hneV : Nontrivial (L ⊗[R] Γ(C, V)) := ψ.toRingHom.domain_nontrivial
  haveI : IsDomain (L ⊗[R] Γ(C, V)) :=
    AlgebraicGeometry.isDomain_tensorProduct_sections_of_geometricallyIntegral c V hV L hneV

  have hfinD := finite_aeval_baseChange f hfin L
  have hfinE := finite_aeval_baseChange g hfinV L

  have key := Algebra.finrank_quotient_span_sub_eq_of_isLocalization_away_of_mul_eq_one
    φ ψ ((1 : L) ⊗ₜ[R] f) ((1 : L) ⊗ₜ[R] g) hφ hψ hab hfinD hfinE hinj x
  have hx : (algebraMap L (L ⊗[R] Γ(C, U)) x) = x ⊗ₜ[R] (1 : Γ(C, U)) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hx] at key
  rw [key, finrank_quotient_tmul g L, hrank]

end PoleDatumLevelSetRank

open scoped TensorProduct in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve NeronModelInfra in

theorem solution
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.1.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (m : ℕ)
    (hfree : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      Module.Free R (Γ(C, V) ⧸ Ideal.span {g}))
    (hrank : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      Module.finrank R (Γ(C, V) ⧸ Ideal.span {g}) = m)
    (hfin : letI := Scheme.TwoAffineOpenCover.algebraOfHom c U;
      (Polynomial.aeval f : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Finite)
    (hfinV : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      (Polynomial.aeval g : Polynomial R →ₐ[R] Γ(C, V)).toRingHom.Finite)
    (L : Type u) [Field L] [Algebra R L] (x : L) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Module.finrank L (L ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : L) ⊗ₜ[R] f - x ⊗ₜ[R] (1 : Γ(C, U))}) = m :=
  PoleDatumLevelSetRank.main R c ε U V hU hV hUV hUε f g hf hg hfg m hfree hrank hfin hfinV L x
end S_AlgebraicGeometry_SmoothProperCurve_finrank_levelSet_field_of_twoChartPoleDatum
end FermatProofs
end
section

universe u

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
  NeronModelInfra

theorem AlgebraicGeometry.SmoothProperCurve.finrank_levelSet_field_of_twoChartPoleDatum
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.1.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (m : ℕ)
    (hfree : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      Module.Free R (Γ(C, V) ⧸ Ideal.span {g}))
    (hrank : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      Module.finrank R (Γ(C, V) ⧸ Ideal.span {g}) = m)
    (hfin : letI := Scheme.TwoAffineOpenCover.algebraOfHom c U;
      (Polynomial.aeval f : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Finite)
    (hfinV : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      (Polynomial.aeval g : Polynomial R →ₐ[R] Γ(C, V)).toRingHom.Finite)
    (L : Type u) [Field L] [Algebra R L] (x : L) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Module.finrank L (L ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : L) ⊗ₜ[R] f - x ⊗ₜ[R] (1 : Γ(C, U))}) = m := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_finrank_levelSet_field_of_twoChartPoleDatum.solution
end
section
namespace FermatProofs.S_Algebra_levelSet_finite_free_finrank_of_flat_polynomial

set_option autoImplicit false

universe u

open Polynomial
open scoped TensorProduct

namespace U4b

section Identification

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
  [Algebra R[X] A] [IsScalarTower R R[X] A]
  (S : Type u) [CommRing S] [Algebra R S] [Algebra R[X] S] [IsScalarTower R R[X] S]
  (f : A) (s : S) (hf : algebraMap R[X] A X = f) (hs : algebraMap R[X] S X = s)

abbrev levelSetIdeal : Ideal (S ⊗[R] A) := Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}

noncomputable def fwd : S ⊗[R] A →ₐ[S] S ⊗[R[X]] A :=
  AlgHom.liftEquiv R S A (S ⊗[R[X]] A)
    ((Algebra.TensorProduct.includeRight (R := R[X]) (A := S) (B := A)).restrictScalars R)

@[scoped simp] theorem fwd_tmul (x : S) (a : A) : fwd R A S (x ⊗ₜ[R] a) = x ⊗ₜ[R[X]] a := by
  rw [fwd, AlgHom.liftEquiv_tmul, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

include hf hs in
theorem fwd_rel : fwd R A S ((1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)) = 0 := by
  rw [map_sub, fwd_tmul, fwd_tmul, ← hf, ← hs, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, sub_self]

noncomputable def fwdQ : (S ⊗[R] A ⧸ levelSetIdeal R A S f s) →ₐ[S] S ⊗[R[X]] A :=
  Ideal.Quotient.liftₐ (levelSetIdeal R A S f s) (fwd R A S) (by
    intro a ha
    rw [← RingHom.mem_ker]
    refine (Ideal.span_le.mpr ?_) ha
    rintro _ rfl
    exact fwd_rel R A S f s hf hs)

@[scoped simp] theorem fwdQ_mk (t : S ⊗[R] A) :
    fwdQ R A S f s hf hs (Ideal.Quotient.mk _ t) = fwd R A S t := rfl

noncomputable def toLevelSetQuotient : A →ₐ[R] (S ⊗[R] A ⧸ levelSetIdeal R A S f s) :=
  (Ideal.Quotient.mkₐ R (levelSetIdeal R A S f s)).comp
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A))

@[scoped simp] theorem toLevelSetQuotient_apply (a : A) :
    toLevelSetQuotient R A S f s a = Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] a) := rfl

include hf hs in

theorem toLevelSetQuotient_comp :
    (toLevelSetQuotient R A S f s).comp (IsScalarTower.toAlgHom R R[X] A) =
      IsScalarTower.toAlgHom R R[X] (S ⊗[R] A ⧸ levelSetIdeal R A S f s) := by
  refine Polynomial.algHom_ext ?_
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', toLevelSetQuotient_apply, hf]
  rw [IsScalarTower.algebraMap_apply R[X] (S ⊗[R] A) (S ⊗[R] A ⧸ levelSetIdeal R A S f s),
    Ideal.Quotient.algebraMap_eq, Algebra.TensorProduct.algebraMap_apply, hs,
    Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

noncomputable def toLevelSetQuotientPolynomial : A →ₐ[R[X]] (S ⊗[R] A ⧸ levelSetIdeal R A S f s) :=
  { toLevelSetQuotient R A S f s with
    commutes' := fun p => by
      have := congrArg (fun φ : R[X] →ₐ[R] _ => φ p) (toLevelSetQuotient_comp R A S f s hf hs)
      simpa using this }

@[scoped simp] theorem toLevelSetQuotientPolynomial_apply (a : A) :
    toLevelSetQuotientPolynomial R A S f s hf hs a = Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] a) := rfl

noncomputable def bwd : S ⊗[R[X]] A →ₐ[S] (S ⊗[R] A ⧸ levelSetIdeal R A S f s) :=
  AlgHom.liftEquiv R[X] S A _ (toLevelSetQuotientPolynomial R A S f s hf hs)

@[scoped simp] theorem bwd_tmul (x : S) (a : A) :
    bwd R A S f s hf hs (x ⊗ₜ[R[X]] a) = Ideal.Quotient.mk _ (x ⊗ₜ[R] a) := by
  rw [bwd, AlgHom.liftEquiv_tmul, toLevelSetQuotientPolynomial_apply]
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply S (S ⊗[R] A) (S ⊗[R] A ⧸ levelSetIdeal R A S f s),
    Ideal.Quotient.algebraMap_eq, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rfl

noncomputable def levelSetEquiv : (S ⊗[R] A ⧸ levelSetIdeal R A S f s) ≃ₐ[S] S ⊗[R[X]] A :=
  AlgEquiv.ofAlgHom (fwdQ R A S f s hf hs) (bwd R A S f s hf hs)
    (by
      refine Algebra.TensorProduct.ext' fun x a => ?_
      simp)
    (by
      refine Ideal.Quotient.algHom_ext _ (Algebra.TensorProduct.ext' fun x a => ?_)
      simp)

end Identification

end U4b
p2m_reactivate "FermatProofs.S_Algebra_levelSet_finite_free_finrank_of_flat_polynomial.U4b"

namespace U4b

theorem main
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (f : A) (d : ℕ)
    (hfin : (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.Finite)
    (hflat : (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.Flat)
    (hrank : ∀ (L : Type u) [Field L] [Algebra R L] (x : L),
      Module.finrank L (L ⊗[R] A ⧸ Ideal.span {(1 : L) ⊗ₜ[R] f - x ⊗ₜ[R] (1 : A)}) = d)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S) :
    Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
      Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
      Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) = d := by

  letI algA : Algebra R[X] A := (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.toAlgebra
  haveI : IsScalarTower R R[X] A := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap R A r = (Polynomial.aeval f : R[X] →ₐ[R] A) (algebraMap R R[X] r)
    rw [AlgHom.commutes]
  haveI : Module.Finite R[X] A := hfin
  haveI : Module.Flat R[X] A := hflat
  have hf : algebraMap R[X] A X = f := by
    show (Polynomial.aeval f : R[X] →ₐ[R] A) X = f
    exact Polynomial.aeval_X f
  letI algS : Algebra R[X] S := (Polynomial.aeval s : R[X] →ₐ[R] S).toRingHom.toAlgebra
  haveI : IsScalarTower R R[X] S := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap R S r = (Polynomial.aeval s : R[X] →ₐ[R] S) (algebraMap R R[X] r)
    rw [AlgHom.commutes]
  have hs : algebraMap R[X] S X = s := by
    show (Polynomial.aeval s : R[X] →ₐ[R] S) X = s
    exact Polynomial.aeval_X s

  let e : (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ≃ₗ[S] S ⊗[R[X]] A :=
    (levelSetEquiv R A S f s hf hs).toLinearEquiv
  haveI hfinS : Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) :=
    Module.Finite.equiv e.symm
  haveI hflatS : Module.Flat S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) :=
    Module.Flat.of_linearEquiv e
  haveI hfree : Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) :=
    Module.free_of_flat_of_isLocalRing
  refine ⟨hfinS, hfree, ?_⟩

  let κ := IsLocalRing.ResidueField S
  have hsκ : algebraMap R[X] κ X = IsLocalRing.residue S s := by
    rw [IsScalarTower.algebraMap_apply R[X] S κ, hs]; rfl
  have h1 : Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) =
      Module.finrank S (S ⊗[R[X]] A) := e.finrank_eq
  haveI : Module.Free S (S ⊗[R[X]] A) := Module.Free.of_equiv e
  have h2 : Module.finrank S (S ⊗[R[X]] A) = Module.finrank κ (κ ⊗[S] (S ⊗[R[X]] A)) :=
    (Module.finrank_baseChange (R := κ) (S := S) (M' := S ⊗[R[X]] A)).symm
  have h3 : Module.finrank κ (κ ⊗[S] (S ⊗[R[X]] A)) = Module.finrank κ (κ ⊗[R[X]] A) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R[X] S κ κ A).finrank_eq
  have h4 : Module.finrank κ (κ ⊗[R[X]] A) =
      Module.finrank κ (κ ⊗[R] A ⧸ Ideal.span {(1 : κ) ⊗ₜ[R] f - (IsLocalRing.residue S s) ⊗ₜ[R] (1 : A)}) :=
    (levelSetEquiv R A κ f (IsLocalRing.residue S s) hf hsκ).toLinearEquiv.finrank_eq.symm
  rw [h1, h2, h3, h4]
  exact hrank κ (IsLocalRing.residue S s)

end U4b
p2m_reactivate "FermatProofs.S_Algebra_levelSet_finite_free_finrank_of_flat_polynomial.U4b"

open Polynomial in
open scoped TensorProduct in
theorem solution
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (f : A) (d : ℕ)
    (hfin : (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.Finite)
    (hflat : (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.Flat)
    (hrank : ∀ (L : Type u) [Field L] [Algebra R L] (x : L),
      Module.finrank L (L ⊗[R] A ⧸ Ideal.span {(1 : L) ⊗ₜ[R] f - x ⊗ₜ[R] (1 : A)}) = d) :
    ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
      Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
        Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
        Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) = d :=
  fun S _ _ _ s => U4b.main R A f d hfin hflat hrank S s
end S_Algebra_levelSet_finite_free_finrank_of_flat_polynomial
end FermatProofs
end
section

universe u

open Polynomial
open scoped TensorProduct

theorem Algebra.levelSet_finite_free_finrank_of_flat_polynomial
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (f : A) (d : ℕ)
    (hfin : (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.Finite)
    (hflat : (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.Flat)
    (hrank : ∀ (L : Type u) [Field L] [Algebra R L] (x : L),
      Module.finrank L (L ⊗[R] A ⧸ Ideal.span {(1 : L) ⊗ₜ[R] f - x ⊗ₜ[R] (1 : A)}) = d) :
    ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
      Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
        Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
        Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) = d := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_levelSet_finite_free_finrank_of_flat_polynomial.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_levelSet_free_of_twoChartPoleDatum

set_option autoImplicit false

universe u

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve NeronModelInfra

theorem solution
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.1.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (m : ℕ)
    (hfree : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V
      Module.Free R (Γ(C, V) ⧸ Ideal.span {g}))
    (hrank : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V
      Module.finrank R (Γ(C, V) ⧸ Ideal.span {g}) = m)
    (hfin : letI := Scheme.TwoAffineOpenCover.algebraOfHom c U;
      (Polynomial.aeval f : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Finite)
    (hfinV : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      (Polynomial.aeval g : Polynomial R →ₐ[R] Γ(C, V)).toRingHom.Finite) :
    ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
      letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
      Module.Finite S (S ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : Γ(C, U))}) ∧
        Module.Free S (S ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : Γ(C, U))}) ∧
        Module.finrank S (S ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : Γ(C, U))}) = m := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
  have hflat := AlgebraicGeometry.SmoothProperCurve.flat_aeval_of_twoChartPoleDatum
    R c ε U V hU hV hUV hUε f g hf hg hfg
  have hrk : ∀ (L : Type u) [Field L] [Algebra R L] (x : L),
      Module.finrank L (L ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : L) ⊗ₜ[R] f - x ⊗ₜ[R] (1 : Γ(C, U))}) = m :=
    fun L _ _ x => AlgebraicGeometry.SmoothProperCurve.finrank_levelSet_field_of_twoChartPoleDatum
      R c ε U V hU hV hUV hUε f g hf hg hfg m hfree hrank hfin hfinV L x
  exact Algebra.levelSet_finite_free_finrank_of_flat_polynomial R Γ(C, U) f m hfin hflat hrk
end S_AlgebraicGeometry_SmoothProperCurve_levelSet_free_of_twoChartPoleDatum
end FermatProofs
end
section

universe u

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
  NeronModelInfra

theorem AlgebraicGeometry.SmoothProperCurve.levelSet_free_of_twoChartPoleDatum
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.1.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (m : ℕ)
    (hfree : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V
      Module.Free R (Γ(C, V) ⧸ Ideal.span {g}))
    (hrank : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V
      Module.finrank R (Γ(C, V) ⧸ Ideal.span {g}) = m)
    (hfin : letI := Scheme.TwoAffineOpenCover.algebraOfHom c U;
      (Polynomial.aeval f : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Finite)
    (hfinV : letI := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      (Polynomial.aeval g : Polynomial R →ₐ[R] Γ(C, V)).toRingHom.Finite) :
    ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
      letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
      Module.Finite S (S ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : Γ(C, U))}) ∧
        Module.Free S (S ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : Γ(C, U))}) ∧
        Module.finrank S (S ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : Γ(C, U))}) = m := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_levelSet_free_of_twoChartPoleDatum.solution
end
