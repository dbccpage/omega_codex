import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.StandardCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.TwistingSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Constructions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.HilbertFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.MacaulayPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.FormsToTwistSections
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Noetherian.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.ConnectingHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.HilbertPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistSectionsFromForms
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistCohomologyOfZeroPiece
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.EventuallyPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.GotzmannPersistence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.IdealSheafOfHomogeneousIdeal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.LinearSectionMaximalGrowth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.SerreVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistCochainBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.GeneratedInOneDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.HilbertFunctionPolynomialBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.MacaulayBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.EventualMaximalGrowth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.GradedPieceBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistSectionsFieldDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.HomogeneousIdealFieldBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ClosedSubschemeBaseChange
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_hom_twist_val_eq_mul_and_injective_of_cocycle

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace TwistMultiplicationHom

p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry.OModulePresheaf"

theorem eq_zero_of_restrict_mul_eq_zero {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (t : Γ(X, U))
    (ht : ∀ y : Γ(X, U), t * y = 0 → y = 0) {V : X.Opens} (hV : V ≤ U) (g : Γ(X, V))
    (hg : (X.presheaf.map (homOfLE hV).op).hom t * g = 0) : g = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf V g 0 fun x hx => ?_
  rw [map_zero]
  letI := X.presheaf.algebra_section_stalk (⟨x, hV hx⟩ : U)
  haveI hloc := hU.isLocalization_stalk ⟨x, hV hx⟩
  have htn : t ∈ nonZeroDivisors Γ(X, U) := by
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun y hy => ht y hy, fun y hy => ht y (by rw [mul_comm]; exact hy)⟩
  have hmem := IsLocalization.nonZeroDivisors_le_comap ((hU.primeIdealOf ⟨x, hV hx⟩).asIdeal.primeCompl)
    (X.presheaf.stalk x) htn
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff] at hmem
  refine hmem.1 _ ?_
  have h2 := congrArg (fun s => (X.presheaf.germ V x hx).hom s) hg
  simp only [map_mul, map_zero] at h2
  rw [TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hV) x hx] at h2
  exact h2

section Mul

variable {A : Type u} [CommRing A] {N : ℕ} {Z : Scheme.{u}}
  (π : Z ⟶ Spec (.of A)) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))

def Cocycle (e : ℕ) (t : ∀ i : Fin (N + 1), Γ(Z, pullbackChart ι i)) : Prop :=
  ∀ i j : Fin (N + 1),
    restrictFun (inf_le_left : pullbackChart ι i ⊓ pullbackChart ι j ≤ pullbackChart ι i) (t i)
      = restrictFun (inf_le_left : pullbackChart ι i ⊓ pullbackChart ι j ≤ pullbackChart ι i) (frameUnit ι i j) ^ e
        * restrictFun (inf_le_right : pullbackChart ι i ⊓ pullbackChart ι j ≤ pullbackChart ι j) (t j)

noncomputable def mulVal (t : ∀ i : Fin (N + 1), Γ(Z, pullbackChart ι i)) (d : ℕ) (U : Z.Opens) (g : twistObj π ι d U) : ∀ i : Fin (N + 1), Γ(Z, U ⊓ pullbackChart ι i) :=
  fun i => restrictFun (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i) (t i) * g.val i

theorem twistCompatible_mulVal (e : ℕ) (t : ∀ i : Fin (N + 1), Γ(Z, pullbackChart ι i)) (htc : Cocycle ι e t)
    (d : ℕ) (U : Z.Opens) (g : twistObj π ι d U) :
    TwistCompatible ι (d + e) U (mulVal π ι t d U g) := by
  intro i j
  have hg := g.compat i j
  have ht := congrArg (restrictFun (inf_le_inf_right (pullbackChart ι j)
    (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i))) (htc i j)
  simp only [map_mul, map_pow, restrictFun_restrictFun] at ht
  simp only [mulVal, map_mul, restrictFun_restrictFun]
  rw [hg, pow_add]

  have e1 : restrictFun ((inf_le_left : (U ⊓ pullbackChart ι i) ⊓ pullbackChart ι j ≤ U ⊓ pullbackChart ι i).trans
      (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i)) (t i)
      = restrictFun ((inf_le_inf_right (pullbackChart ι j)
          (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i)).trans inf_le_left) (t i) := rfl
  have e2 : restrictFun ((le_inf (le_trans inf_le_left inf_le_left) inf_le_right :
        (U ⊓ pullbackChart ι i) ⊓ pullbackChart ι j ≤ U ⊓ pullbackChart ι j).trans
      (inf_le_right : U ⊓ pullbackChart ι j ≤ pullbackChart ι j)) (t j)
      = restrictFun ((inf_le_inf_right (pullbackChart ι j)
          (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i)).trans inf_le_right) (t j) := rfl
  have e3 : restrictFun ((inf_le_inf_right (pullbackChart ι j)
          (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i)).trans inf_le_left) (frameUnit ι i j)
      = restrictFun (le_trans inf_le_left inf_le_right :
          (U ⊓ pullbackChart ι i) ⊓ pullbackChart ι j ≤ pullbackChart ι i) (frameUnit ι i j) := rfl
  rw [e1, ht, e3, e2]
  ring

noncomputable def mulHom (e : ℕ) (t : ∀ i : Fin (N + 1), Γ(Z, pullbackChart ι i)) (htc : Cocycle ι e t) (d : ℕ) :
    Hom (twist π ι d) (twist π ι (d + e)) where
  app U :=
    { toFun := fun g => ⟨mulVal π ι t d U g, twistCompatible_mulVal π ι e t htc d U g⟩
      map_add' := fun g g' => twistObj.ext (funext fun i => by
        change restrictFun _ (t i) * (g.val i + g'.val i) = restrictFun _ (t i) * g.val i + restrictFun _ (t i) * g'.val i
        rw [mul_add])
      map_smul' := fun r g => twistObj.ext (funext fun i => by
        letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
        change restrictFun (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i) (t i)
            * (restrictFun (inf_le_left : U ⊓ pullbackChart ι i ≤ U) (algebraMap A (Γ(Z, U) : Type u) r) * g.val i)
          = restrictFun (inf_le_left : U ⊓ pullbackChart ι i ≤ U) (algebraMap A (Γ(Z, U) : Type u) r)
            * (restrictFun (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i) (t i) * g.val i)
        ring) }
  app_smul U a g := twistObj.ext (funext fun i => by
    change restrictFun (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i) (t i)
        * (restrictFun (inf_le_left : U ⊓ pullbackChart ι i ≤ U) a * g.val i)
      = restrictFun (inf_le_left : U ⊓ pullbackChart ι i ≤ U) a
        * (restrictFun (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i) (t i) * g.val i)
    ring)
  naturality {U U'} h := LinearMap.ext fun g => twistObj.ext (funext fun i => by
    show restrictFun _ (t i) * ((twist π ι d).res h g).val i
      = ((twist π ι (d + e)).res h ⟨mulVal π ι t d U' g, twistCompatible_mulVal π ι e t htc d U' g⟩).val i
    rw [twist_res_val, twist_res_val]
    show restrictFun _ (t i) * restrictFun _ (g.val i) = restrictFun _ (restrictFun _ (t i) * g.val i)
    rw [map_mul, restrictFun_restrictFun])

theorem mulHom_val (e : ℕ) (t : ∀ i : Fin (N + 1), Γ(Z, pullbackChart ι i)) (htc : Cocycle ι e t)
    (d : ℕ) (U : Z.Opens) (g : (twist π ι d).obj U) (i : Fin (N + 1)) :
    ((mulHom π ι e t htc d).app U g).val i
      = restrictFun (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i) (t i) * g.val i := rfl

theorem mulHom_injective [IsAffineHom ι] (e : ℕ) (t : ∀ i : Fin (N + 1), Γ(Z, pullbackChart ι i))
    (htc : Cocycle ι e t) (hnz : ∀ (i : Fin (N + 1)) (y : Γ(Z, pullbackChart ι i)), t i * y = 0 → y = 0)
    (d : ℕ) (U : Z.Opens) : Function.Injective ((mulHom π ι e t htc d).app U) := by
  have isAffineOpen_coverInter : ∀ i : Fin (N + 1), IsAffineOpen (pullbackChart ι i) := fun i => isAffineOpen_pullbackChart ι i
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro g hg
  rw [LinearMap.mem_ker] at hg
  refine twistObj.ext (funext fun i => ?_)
  have h := congrArg (fun s : twistObj π ι (d + e) U => s.val i) hg
  simp only [mulHom_val] at h
  exact eq_zero_of_restrict_mul_eq_zero (isAffineOpen_coverInter i) (t i) (hnz i) inf_le_right (g.val i) h

end Mul

end TwistMultiplicationHom

theorem solution
    {A : Type u} [CommRing A] {N : ℕ} {Z : Scheme.{u}}
    (π : Z ⟶ Spec (.of A)) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsAffineHom ι]
    (e : ℕ) (t : ∀ i : Fin (N + 1), Γ(Z, ProjSpace.pullbackChart ι i))
    (htc : ∀ i j : Fin (N + 1),
      ProjSpace.restrictFun (inf_le_left : ProjSpace.pullbackChart ι i ⊓ ProjSpace.pullbackChart ι j ≤ _) (t i)
        = ProjSpace.restrictFun (inf_le_left : ProjSpace.pullbackChart ι i ⊓ ProjSpace.pullbackChart ι j ≤ _)
            (ProjSpace.frameUnit ι i j) ^ e
          * ProjSpace.restrictFun (inf_le_right : ProjSpace.pullbackChart ι i ⊓ ProjSpace.pullbackChart ι j ≤ _) (t j))
    (hnz : ∀ (i : Fin (N + 1)) (y : Γ(Z, ProjSpace.pullbackChart ι i)), t i * y = 0 → y = 0) (d : ℕ) :
    ∃ μ : OModulePresheaf.Hom (ProjSpace.twist π ι d) (ProjSpace.twist π ι (d + e)),
      (∀ (U : Z.Opens) (g : (ProjSpace.twist π ι d).obj U) (i : Fin (N + 1)),
        (μ.app U g).val i
          = ProjSpace.restrictFun (inf_le_right : U ⊓ ProjSpace.pullbackChart ι i ≤ _) (t i) * g.val i) ∧
      (∀ U : Z.Opens, Function.Injective (μ.app U)) :=
  ⟨TwistMultiplicationHom.mulHom π ι e t htc d, fun U g i => rfl, TwistMultiplicationHom.mulHom_injective π ι e t htc hnz d⟩
end S_AlgebraicGeometry_ProjSpace_exists_hom_twist_val_eq_mul_and_injective_of_cocycle
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

theorem AlgebraicGeometry.ProjSpace.exists_hom_twist_val_eq_mul_and_injective_of_cocycle
    {A : Type u} [CommRing A] {N : ℕ} {Z : Scheme.{u}}
    (π : Z ⟶ Spec (.of A)) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsAffineHom ι]
    (e : ℕ) (t : ∀ i : Fin (N + 1), Γ(Z, ProjSpace.pullbackChart ι i))
    (htc : ∀ i j : Fin (N + 1),
      ProjSpace.restrictFun (inf_le_left : ProjSpace.pullbackChart ι i ⊓ ProjSpace.pullbackChart ι j ≤ _) (t i)
        = ProjSpace.restrictFun (inf_le_left : ProjSpace.pullbackChart ι i ⊓ ProjSpace.pullbackChart ι j ≤ _)
            (ProjSpace.frameUnit ι i j) ^ e
          * ProjSpace.restrictFun (inf_le_right : ProjSpace.pullbackChart ι i ⊓ ProjSpace.pullbackChart ι j ≤ _) (t j))
    (hnz : ∀ (i : Fin (N + 1)) (y : Γ(Z, ProjSpace.pullbackChart ι i)), t i * y = 0 → y = 0) (d : ℕ) :
    ∃ μ : OModulePresheaf.Hom (ProjSpace.twist π ι d) (ProjSpace.twist π ι (d + e)),
      (∀ (U : Z.Opens) (g : (ProjSpace.twist π ι d).obj U) (i : Fin (N + 1)),
        (μ.app U g).val i
          = ProjSpace.restrictFun (inf_le_right : U ⊓ ProjSpace.pullbackChart ι i ≤ _) (t i) * g.val i) ∧
      (∀ U : Z.Opens, Function.Injective (μ.app U)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_hom_twist_val_eq_mul_and_injective_of_cocycle.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_linearEquiv_H0_HSucc_coker_twist_of_ker_eq_sup

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

namespace TwistCokernelSections

section Generic

variable {R : Type*} [CommRing R]
  {M0 M1 M2 N0 N1 N2 : Type*} [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
  [AddCommGroup M2] [Module R M2] [AddCommGroup N0] [Module R N0] [AddCommGroup N1] [Module R N1]
  [AddCommGroup N2] [Module R N2]

noncomputable def kerEquiv (a : M0 →ₗ[R] M1) (b : N0 →ₗ[R] N1) (Φ0 : M0 →ₗ[R] N0) (Φ1 : M1 →ₗ[R] N1)
    (hcomm : Φ1 ∘ₗ a = b ∘ₗ Φ0) (h0 : Function.Bijective Φ0) (h1 : Function.Injective Φ1) :
    LinearMap.ker a ≃ₗ[R] LinearMap.ker b :=
  LinearEquiv.ofBijective
    ((Φ0 ∘ₗ (LinearMap.ker a).subtype).codRestrict (LinearMap.ker b) (fun x => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply,
        Submodule.subtype_apply, LinearMap.mem_ker.mp x.2, map_zero]))
    (by
      constructor
      · intro x y hxy
        apply Subtype.ext
        apply h0.1
        exact congrArg Subtype.val hxy
      · intro y
        obtain ⟨x, hx⟩ := h0.2 y.1
        have hxk : x ∈ LinearMap.ker a := by
          rw [LinearMap.mem_ker]
          apply h1
          rw [map_zero, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, hx]
          exact LinearMap.mem_ker.mp y.2
        exact ⟨⟨x, hxk⟩, Subtype.ext hx⟩)

theorem kerEquiv_apply_val (a : M0 →ₗ[R] M1) (b : N0 →ₗ[R] N1) (Φ0 : M0 →ₗ[R] N0) (Φ1 : M1 →ₗ[R] N1)
    (hcomm : Φ1 ∘ₗ a = b ∘ₗ Φ0) (h0 : Function.Bijective Φ0) (h1 : Function.Injective Φ1)
    (x : LinearMap.ker a) : (kerEquiv a b Φ0 Φ1 hcomm h0 h1 x).1 = Φ0 x.1 := rfl

abbrev HQ (a0 : M0 →ₗ[R] M1) (a1 : M1 →ₗ[R] M2) : Type _ :=
  LinearMap.ker a1 ⧸ (LinearMap.range a0).comap (LinearMap.ker a1).subtype

noncomputable def HomologyQuotientEquiv (a0 : M0 →ₗ[R] M1) (a1 : M1 →ₗ[R] M2) (b0 : N0 →ₗ[R] N1) (b1 : N1 →ₗ[R] N2)
    (Φ0 : M0 →ₗ[R] N0) (Φ1 : M1 →ₗ[R] N1) (Φ2 : M2 →ₗ[R] N2)
    (hc0 : Φ1 ∘ₗ a0 = b0 ∘ₗ Φ0) (hc1 : Φ2 ∘ₗ a1 = b1 ∘ₗ Φ1)
    (h0 : Function.Surjective Φ0) (h1 : Function.Bijective Φ1) (h2 : Function.Injective Φ2) :
    HQ a0 a1 ≃ₗ[R] HQ b0 b1 := by

  let ψ : LinearMap.ker a1 →ₗ[R] LinearMap.ker b1 :=
    (Φ1 ∘ₗ (LinearMap.ker a1).subtype).codRestrict (LinearMap.ker b1) (fun x => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.comp_apply, ← hc1, LinearMap.comp_apply,
        Submodule.subtype_apply, LinearMap.mem_ker.mp x.2, map_zero])
  have hψ : ∀ x : LinearMap.ker a1, (ψ x).1 = Φ1 x.1 := fun _ => rfl
  refine LinearEquiv.ofBijective
    (Submodule.mapQ _ _ ψ (fun x hx => ?_)) ⟨?_, ?_⟩
  ·
    obtain ⟨y, hy⟩ := Submodule.mem_comap.mp hx
    refine Submodule.mem_comap.mpr ⟨Φ0 y, ?_⟩
    rw [Submodule.subtype_apply, hψ]
    have hy' : a0 y = x.1 := hy
    rw [← hy', ← LinearMap.comp_apply, ← hc0, LinearMap.comp_apply]
  ·
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨z, hz⟩ := Submodule.mem_comap.mp hq
    rw [Submodule.subtype_apply, hψ] at hz
    obtain ⟨y, rfl⟩ := h0 z
    rw [Submodule.Quotient.mk_eq_zero]
    refine Submodule.mem_comap.mpr ⟨y, ?_⟩
    apply h1.1
    rw [Submodule.subtype_apply, ← hz, ← LinearMap.comp_apply, hc0, LinearMap.comp_apply]
  ·
    intro q
    obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, hx⟩ := h1.2 x'.1
    have hxk : x ∈ LinearMap.ker a1 := by
      rw [LinearMap.mem_ker]
      apply h2
      rw [map_zero, ← LinearMap.comp_apply, hc1, LinearMap.comp_apply, hx]
      exact LinearMap.mem_ker.mp x'.2
    refine ⟨Submodule.Quotient.mk ⟨x, hxk⟩, ?_⟩
    rw [Submodule.mapQ_apply]
    congr 1
    exact Subtype.ext hx

theorem homologyQuotientEquiv_mk (a0 : M0 →ₗ[R] M1) (a1 : M1 →ₗ[R] M2) (b0 : N0 →ₗ[R] N1) (b1 : N1 →ₗ[R] N2)
    (Φ0 : M0 →ₗ[R] N0) (Φ1 : M1 →ₗ[R] N1) (Φ2 : M2 →ₗ[R] N2)
    (hc0 : Φ1 ∘ₗ a0 = b0 ∘ₗ Φ0) (hc1 : Φ2 ∘ₗ a1 = b1 ∘ₗ Φ1)
    (h0 : Function.Surjective Φ0) (h1 : Function.Bijective Φ1) (h2 : Function.Injective Φ2)
    (x : LinearMap.ker a1) :
    HomologyQuotientEquiv a0 a1 b0 b1 Φ0 Φ1 Φ2 hc0 hc1 h0 h1 h2 (Submodule.Quotient.mk x)
      = Submodule.Quotient.mk ⟨Φ1 x.1, by
          rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← hc1, LinearMap.comp_apply, LinearMap.mem_ker.mp x.2,
            map_zero]⟩ := rfl

end Generic

end TwistCokernelSections

namespace TwistCokernelSections

p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry.OModulePresheaf"

section Transport

variable {R : Type*} [CommRing R] {V : Scheme} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)

theorem res_irrel {U₁ U₂ U₃ : V.Opens} (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃) (h₃ : U₁ ≤ U₃) (x : F.obj U₃) :
    F.res h₁ (F.res h₂ x) = F.res h₃ x := by
  rw [← LinearMap.comp_apply, ← F.res_comp]

theorem res_eq_bijective {U₁ U₂ : V.Opens} (h : U₁ = U₂) : Function.Bijective (F.res h.le) := by
  subst h
  rw [F.res_refl]
  exact Function.bijective_id

end Transport

theorem preimage_iInf_fin {X Y : Scheme} (f : X ⟶ Y) {m : ℕ} (U : Fin (m + 1) → Y.Opens) :
    f ⁻¹ᵁ (⨅ i, U i) = ⨅ i, f ⁻¹ᵁ U i := by
  classical
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
  | empty => rfl
  | insert a s _ ih => rw [Finset.inf_insert, Finset.inf_insert, Scheme.Hom.preimage_inf, ih]

end TwistCokernelSections

namespace TwistCokernelSections

p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry.OModulePresheaf HomogeneousLocalization"

section Res

variable {X Y : Scheme.{u}}

theorem restrictFun_bijective_of_le_le {W W' : X.Opens} (h : W ≤ W') (h' : W' ≤ W) :
    Function.Bijective (restrictFun h : Γ(X, W') → Γ(X, W)) :=
  Function.bijective_iff_has_inverse.2 ⟨restrictFun h',
    fun g => by rw [restrictFun_restrictFun]; exact restrictFun_refl g,
    fun g => by rw [restrictFun_restrictFun]; exact restrictFun_refl g⟩

theorem restrictFun_injective_of_le_le {W W' : X.Opens} (h : W ≤ W') (h' : W' ≤ W) {x y : Γ(X, W')}
    (e : restrictFun h x = restrictFun h y) : x = y :=
  (restrictFun_bijective_of_le_le h h').1 e

theorem app_restrictFun (f : X ⟶ Y) {W W' : Y.Opens} (h : W ≤ W') (x : Γ(Y, W')) :
    (f.app W).hom (restrictFun h x) = restrictFun (f.preimage_mono h) ((f.app W').hom x) := by
  have := CategoryTheory.ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) x
  rw [CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.ConcreteCategory.comp_apply] at this
  exact this

end Res

section Principal

variable (n : ℕ) (k : Type u) [CommRing k]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
local notation "S" => MvPolynomial (Fin (n + 1)) k

theorem X_pow_mem (i : Fin (n + 1)) (e : ℕ) : (X i : S) ^ e ∈ 𝒜 e :=
  (MvPolynomial.mem_homogeneousSubmodule e _).mpr (MvPolynomial.isHomogeneous_X_pow i e)

noncomputable def frac (i : Fin (n + 1)) (e : ℕ) (G : 𝒜 e) : Away 𝒜 (X i : S) :=
  HomogeneousLocalization.mk { deg := e, num := G, den := ⟨X i ^ e, X_pow_mem n k i e⟩, den_mem := ⟨e, rfl⟩ }

theorem frac_mul (i : Fin (n + 1)) (a b : ℕ) (G : 𝒜 a) (H : 𝒜 b) :
    frac n k i (a + b) ⟨(G : S) * (H : S), SetLike.GradedMul.mul_mem G.2 H.2⟩ = frac n k i a G * frac n k i b H := by
  apply HomogeneousLocalization.val_injective
  simp only [frac, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk, Localization.mk_mul]
  congr 1
  exact Subtype.ext (pow_add _ _ _)

theorem frac_eq_zero (i : Fin (n + 1)) (e : ℕ) (G : 𝒜 e) (hG : (G : S) = 0) : frac n k i e G = 0 := by
  apply HomogeneousLocalization.val_injective
  simp only [frac, HomogeneousLocalization.val_zero, HomogeneousLocalization.val_mk, hG]
  exact Localization.mk_zero _

theorem frac_congr (i : Fin (n + 1)) {e : ℕ} {G H : 𝒜 e} (h : (G : S) = H) : frac n k i e G = frac n k i e H := by
  rw [Subtype.ext h]

theorem frac_mem_span (ℓ : S) (hℓ : ℓ.IsHomogeneous 1) (i : Fin (n + 1)) (d : ℕ) (G : S) (hG : G.IsHomogeneous d)
    (hGI : G ∈ Ideal.span {ℓ}) :
    Proj.awayToSection 𝒜 (X i) (frac n k i d ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩) ∈
      Ideal.span {Proj.awayToSection 𝒜 (X i) (frac n k i 1 ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩)} := by
  classical
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton'.mp hGI
  have hGd : (DirectSum.decompose 𝒜 G d : S) = G :=
    DirectSum.decompose_of_mem_same 𝒜 ((MvPolynomial.mem_homogeneousSubmodule d G).mpr hG)
  have hdec : (DirectSum.decompose 𝒜 G d : S) =
      if 1 ≤ d then (DirectSum.decompose 𝒜 H (d - 1) : S) * ℓ else 0 := by
    rw [← hH]; exact DirectSum.coe_decompose_mul_of_right_mem 𝒜 d ((MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ)
  by_cases hd : 1 ≤ d
  · rw [if_pos hd] at hdec
    have key : frac n k i d ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩ =
        frac n k i (d - 1) (DirectSum.decompose 𝒜 H (d - 1)) *
          frac n k i 1 ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩ := by
      rw [← frac_mul]
      have : ∀ (e : ℕ) (he : e = d) (K : 𝒜 e), (K : S) = G →
          frac n k i d ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩ = frac n k i e K := by
        intro e he K hK; subst he; exact frac_congr n k i hK.symm
      exact this _ (Nat.sub_add_cancel hd) _ (by rw [← hGd, hdec])
    rw [key, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [if_neg hd] at hdec
    rw [frac_eq_zero n k i d _ (hGd.symm.trans hdec), map_zero]
    exact Ideal.zero_mem _

end Principal

section Main

variable {n : ℕ} {k : Type u} [CommRing k] {Zk Z' : Scheme.{u}}
  (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) (j : Z' ⟶ Zk)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

theorem pullbackChart_comp (i : Fin (n + 1)) : pullbackChart (j ≫ ιk) i = j ⁻¹ᵁ pullbackChart ιk i := rfl

theorem frameUnit_comp (i l : Fin (n + 1)) :
    frameUnit (j ≫ ιk) i l = (j.app (pullbackChart ιk i)).hom (frameUnit ιk i l) := rfl

variable (m : ℕ)

noncomputable def resJVal (U : Zk.Opens) (g : twistObj (ιk ≫ ProjSpace.π k n) ιk m U) :
    ∀ i : Fin (n + 1), Γ(Z', (j ⁻¹ᵁ U) ⊓ pullbackChart (j ≫ ιk) i) :=
  fun i => (j.app (U ⊓ pullbackChart ιk i)).hom (g.val i)

theorem twistCompatible_resJVal (U : Zk.Opens) (g : twistObj (ιk ≫ ProjSpace.π k n) ιk m U) :
    TwistCompatible (j ≫ ιk) m (j ⁻¹ᵁ U) (resJVal ιk j m U g) := by
  intro i l
  have h := congrArg (j.app ((U ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk l)).hom (g.compat i l)
  rw [map_mul, map_pow, app_restrictFun, app_restrictFun, app_restrictFun] at h
  exact h

theorem app_algebraMap (U : Zk.Opens) (r : k) :
    (j.app U).hom ((Scheme.TwoAffineOpenCover.algebraOfHom (ιk ≫ ProjSpace.π k n) U).algebraMap r) =
      (Scheme.TwoAffineOpenCover.algebraOfHom ((j ≫ ιk) ≫ ProjSpace.π k n) (j ⁻¹ᵁ U)).algebraMap r := by
  rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom]
  have h := CategoryTheory.ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE j (ιk ≫ ProjSpace.π k n) ⊤ U (j ⁻¹ᵁ U) le_top le_rfl)
    ((Scheme.ΓSpecIso (.of k)).inv.hom r)
  rw [CategoryTheory.ConcreteCategory.comp_apply, Scheme.Hom.appLE_eq_app] at h
  exact h

noncomputable def resJ (U : Zk.Opens) :
    (twist (ιk ≫ ProjSpace.π k n) ιk m).obj U →ₗ[k] (twist ((j ≫ ιk) ≫ ProjSpace.π k n) (j ≫ ιk) m).obj (j ⁻¹ᵁ U) where
  toFun g := ⟨resJVal ιk j m U g, twistCompatible_resJVal ιk j m U g⟩
  map_add' g g' := twistObj.ext (funext fun i => by
    show (j.app _).hom (g.val i + g'.val i) = resJVal ιk j m U g i + resJVal ιk j m U g' i
    rw [map_add]; rfl)
  map_smul' r g := twistObj.ext (funext fun i => by
    show (j.app _).hom (restrictFun _ ((Scheme.TwoAffineOpenCover.algebraOfHom (ιk ≫ ProjSpace.π k n) U).algebraMap r) * g.val i)
      = restrictFun _ ((Scheme.TwoAffineOpenCover.algebraOfHom ((j ≫ ιk) ≫ ProjSpace.π k n) (j ⁻¹ᵁ U)).algebraMap r) *
          resJVal ιk j m U g i
    rw [map_mul, app_restrictFun, app_algebraMap]
    rfl)

theorem resJ_val (U : Zk.Opens) (g : (twist (ιk ≫ ProjSpace.π k n) ιk m).obj U) (i : Fin (n + 1)) :
    (resJ ιk j m U g).val i = (j.app (U ⊓ pullbackChart ιk i)).hom (g.val i) := rfl

theorem resJ_res {U U' : Zk.Opens} (h : U ≤ U') (g : (twist (ιk ≫ ProjSpace.π k n) ιk m).obj U') :
    resJ ιk j m U ((twist (ιk ≫ ProjSpace.π k n) ιk m).res h g) =
      (twist ((j ≫ ιk) ≫ ProjSpace.π k n) (j ≫ ιk) m).res (j.preimage_mono h) (resJ ιk j m U' g) := by
  refine twistObj.ext (funext fun i => ?_)
  rw [resJ_val, twist_res_val, twist_res_val, resJ_val, app_restrictFun]
  rfl

theorem resJ_smul (U : Zk.Opens) (a : Γ(Zk, U)) (g : (twist (ιk ≫ ProjSpace.π k n) ιk m).obj U) :
    resJ ιk j m U (a • g) = (j.app U).hom a • resJ ιk j m U g := by
  refine twistObj.ext (funext fun i => ?_)
  rw [resJ_val, twist_smul_val, twist_smul_val, resJ_val, map_mul, app_restrictFun]
  rfl

theorem twistCompatible_frameUnit_pow_mul_restrictFun (i₀ : Fin (n + 1)) (W : Zk.Opens) (hW : W ≤ pullbackChart ιk i₀) (y : Γ(Zk, W)) :
    TwistCompatible ιk m W (fun i =>
      restrictFun (inf_le_right : W ⊓ pullbackChart ιk i ≤ pullbackChart ιk i) (frameUnit ιk i i₀) ^ m *
        restrictFun (inf_le_left : W ⊓ pullbackChart ιk i ≤ W) y) := by
  intro i l
  simp only [map_mul, map_pow, restrictFun_restrictFun]
  have hO : (W ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk l ≤ pullbackOverlap ιk i l := by
    rw [pullbackOverlap_eq_inf]; exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
  have hc := congrArg (restrictFun hO) (frameUnit_cocycle ιk i l i₀)
  rw [map_mul, restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_restrictFun] at hc
  have e1 : restrictFun ((inf_le_left : (W ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk l ≤ _).trans inf_le_right)
      (frameUnit ιk i i₀) = restrictFun (hO.trans (pullbackOverlap_le_left ιk i l)) (frameUnit ιk i i₀) := rfl
  have e2 : restrictFun ((inf_le_left : (W ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk l ≤ _).trans inf_le_left) y =
      restrictFun ((le_inf (le_trans inf_le_left inf_le_left) inf_le_right :
        (W ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk l ≤ W ⊓ pullbackChart ιk l).trans inf_le_left) y := rfl
  have e3 : restrictFun (hO.trans (pullbackOverlap_le_left ιk i l)) (frameUnit ιk i l) =
      restrictFun (le_trans inf_le_left inf_le_right : (W ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk l ≤ pullbackChart ιk i)
        (frameUnit ιk i l) := rfl
  have e4 : restrictFun (hO.trans (pullbackOverlap_le_right ιk i l)) (frameUnit ιk l i₀) =
      restrictFun ((le_inf (le_trans inf_le_left inf_le_left) inf_le_right :
        (W ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk l ≤ W ⊓ pullbackChart ιk l).trans inf_le_right) (frameUnit ιk l i₀) := rfl
  rw [e1, ← hc, e2, e3, e4, mul_pow]
  ring

noncomputable def spread (i₀ : Fin (n + 1)) (W : Zk.Opens) (hW : W ≤ pullbackChart ιk i₀) (y : Γ(Zk, W)) :
    twistObj (ιk ≫ ProjSpace.π k n) ιk m W :=
  ⟨_, twistCompatible_frameUnit_pow_mul_restrictFun ιk m i₀ W hW y⟩

theorem spread_val (i₀ : Fin (n + 1)) (W : Zk.Opens) (hW : W ≤ pullbackChart ιk i₀) (y : Γ(Zk, W)) (i : Fin (n + 1)) :
    (spread ιk m i₀ W hW y).val i =
      restrictFun (inf_le_right : W ⊓ pullbackChart ιk i ≤ pullbackChart ιk i) (frameUnit ιk i i₀) ^ m *
        restrictFun (inf_le_left : W ⊓ pullbackChart ιk i ≤ W) y := rfl

theorem eq_spread (i₀ : Fin (n + 1)) (W : Zk.Opens) (hW : W ≤ pullbackChart ιk i₀)
    (g : twistObj (ιk ≫ ProjSpace.π k n) ιk m W) :
    g = spread ιk m i₀ W hW (restrictFun (le_inf le_rfl hW : W ≤ W ⊓ pullbackChart ιk i₀) (g.val i₀)) := by
  refine twistObj.ext (funext fun i => ?_)
  rw [spread_val, restrictFun_restrictFun]
  have hc := g.compat i i₀

  apply restrictFun_injective_of_le_le
    (inf_le_left : (W ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk i₀ ≤ W ⊓ pullbackChart ιk i)
    (le_inf le_rfl (inf_le_left.trans hW))
  rw [hc, map_mul, map_pow, restrictFun_restrictFun, restrictFun_restrictFun]

variable [IsClosedImmersion ιk] [IsClosedImmersion j]
  (ℓ : MvPolynomial (Fin (n + 1)) k) (hℓ : ℓ.IsHomogeneous 1)
  (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData)
  (h𝓘ℓ : ∀ i : Fin (n + 1),
      𝓘ℓ.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
        Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
          (ProjSpace.X_mem_one k n i) one_pos⟩ =
      Ideal.span { s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous d),
        G ∈ Ideal.span {ℓ} ∧
        s = Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
            (HomogeneousLocalization.mk
              { deg := d
                num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩
                den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                den_mem := ⟨d, rfl⟩ }) })
  (hker : (j ≫ ιk).ker = ιk.ker ⊔ 𝓘ℓ)

theorem twist_zero_val {X : Scheme.{u}} (π : X ⟶ Spec (.of k)) (φ : X ⟶ Proj 𝒜) (m : ℕ) (U : X.Opens) (i : Fin (n + 1)) :
    (0 : (twist π φ m).obj U).val i = 0 := rfl

noncomputable def tℓ (i : Fin (n + 1)) : Γ(Zk, pullbackChart ιk i) :=
  (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
    (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
      (HomogeneousLocalization.mk
        { deg := 1
          num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
          den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
          den_mem := ⟨1, rfl⟩ }))

include h𝓘ℓ hker

omit hker in

theorem ideal_𝓘ℓ_eq (i₀ : Fin (n + 1)) (V : (Proj 𝒜).affineOpens)
    (hV : (V : (Proj 𝒜).Opens) ≤ Proj.basicOpen 𝒜 (X i₀)) :
    𝓘ℓ.ideal V = Ideal.span {restrictFun hV
      (Proj.awayToSection 𝒜 (X i₀) (frac n k i₀ 1 ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩))} := by
  have hmap := 𝓘ℓ.map_ideal (U := V)
    (V := ⟨Proj.basicOpen 𝒜 (X i₀), Proj.isAffineOpen_basicOpen 𝒜 (X i₀) (ProjSpace.X_mem_one k n i₀) one_pos⟩) hV
  rw [← hmap, h𝓘ℓ i₀, Ideal.map_span]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨s, ⟨d, G, hG, hGI, rfl⟩, rfl⟩
    have hmem := frac_mem_span n k ℓ hℓ i₀ d G hG hGI
    have := Ideal.mem_map_of_mem ((Proj 𝒜).presheaf.map (homOfLE hV).op).hom hmem
    rw [Ideal.map_span, Set.image_singleton] at this
    exact this
  · refine Ideal.span_le.mpr ?_
    rintro _ rfl
    exact Ideal.subset_span ⟨_, ⟨1, ℓ, hℓ, Ideal.subset_span rfl, rfl⟩, rfl⟩

include hker in

theorem ker_app_eq_span (i₀ : Fin (n + 1)) (V : (Proj 𝒜).affineOpens)
    (hV : (V : (Proj 𝒜).Opens) ≤ Proj.basicOpen 𝒜 (X i₀)) :
    RingHom.ker (j.app (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens))).hom =
      Ideal.span {restrictFun (ιk.preimage_mono hV : ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens) ≤ pullbackChart ιk i₀) (tℓ ιk ℓ hℓ i₀)} := by

  have hsurj := ιk.app_surjective (V : (Proj 𝒜).Opens) V.2
  have hk₁ : RingHom.ker (ιk.app (V : (Proj 𝒜).Opens)).hom = ιk.ker.ideal V := (ιk.ker_apply V).symm
  have hk₂ : RingHom.ker ((j ≫ ιk).app (V : (Proj 𝒜).Opens)).hom = ιk.ker.ideal V ⊔ 𝓘ℓ.ideal V := by
    rw [← (j ≫ ιk).ker_apply V, hker]; rfl
  have hcomp : ∀ x, ((j ≫ ιk).app (V : (Proj 𝒜).Opens)).hom x =
      (j.app (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens))).hom ((ιk.app (V : (Proj 𝒜).Opens)).hom x) := fun x => rfl

  have hgen : restrictFun (ιk.preimage_mono hV : ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens) ≤ pullbackChart ιk i₀) (tℓ ιk ℓ hℓ i₀) =
      (ιk.app (V : (Proj 𝒜).Opens)).hom (restrictFun hV
        (Proj.awayToSection 𝒜 (X i₀) (frac n k i₀ 1 ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩))) := by
    rw [app_restrictFun]; rfl
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∈ RingHom.ker ((j ≫ ιk).app (V : (Proj 𝒜).Opens)).hom := by
      rw [RingHom.mem_ker, hcomp]; exact hy
    rw [hk₂] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [← hk₁] at ha
    rw [map_add, show (ιk.app (V : (Proj 𝒜).Opens)).hom a = 0 from ha, zero_add]
    rw [ideal_𝓘ℓ_eq ℓ hℓ 𝓘ℓ h𝓘ℓ i₀ V hV, Ideal.mem_span_singleton'] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [map_mul, ← hgen]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, hgen, ← hcomp]
    have hx : restrictFun hV
        (Proj.awayToSection 𝒜 (X i₀) (frac n k i₀ 1 ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩)) ∈
        RingHom.ker ((j ≫ ιk).app (V : (Proj 𝒜).Opens)).hom := by
      rw [hk₂]
      refine Submodule.mem_sup_right ?_
      rw [ideal_𝓘ℓ_eq ℓ hℓ 𝓘ℓ h𝓘ℓ i₀ V hV]
      exact Ideal.subset_span rfl
    exact hx

include hker in
theorem app_tℓ_eq_zero (i₀ : Fin (n + 1)) (V : (Proj 𝒜).affineOpens)
    (hV : (V : (Proj 𝒜).Opens) ≤ Proj.basicOpen 𝒜 (X i₀)) :
    (j.app (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens))).hom
      (restrictFun (ιk.preimage_mono hV : ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens) ≤ pullbackChart ιk i₀) (tℓ ιk ℓ hℓ i₀)) = 0 := by
  have : restrictFun (ιk.preimage_mono hV : ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens) ≤ pullbackChart ιk i₀) (tℓ ιk ℓ hℓ i₀) ∈
      RingHom.ker (j.app (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens))).hom := by
    rw [ker_app_eq_span ιk j ℓ hℓ 𝓘ℓ h𝓘ℓ hker i₀ V hV]; exact Ideal.subset_span rfl
  exact this

omit hℓ h𝓘ℓ hker in

theorem resJ_surjective (i₀ : Fin (n + 1)) (V : (Proj 𝒜).affineOpens)
    (hV : (V : (Proj 𝒜).Opens) ≤ Proj.basicOpen 𝒜 (X i₀)) :
    Function.Surjective (resJ ιk j m (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens))) := by
  intro g'
  have hW : ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens) ≤ pullbackChart ιk i₀ := ιk.preimage_mono hV
  have hWaff : IsAffineOpen (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) := V.2.preimage ιk

  obtain ⟨y, hy⟩ := j.app_surjective (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) hWaff
    (restrictFun (j.preimage_mono (le_inf le_rfl hW : ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens) ≤ _ ⊓ pullbackChart ιk i₀)) (g'.val i₀))
  refine ⟨spread ιk m i₀ _ hW y, ?_⟩

  rw [eq_spread (j ≫ ιk) m i₀ (j ⁻¹ᵁ ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) (j.preimage_mono hW) g']
  refine twistObj.ext (funext fun i => ?_)
  rw [resJ_val, spread_val, spread_val, map_mul, map_pow, app_restrictFun, app_restrictFun, frameUnit_comp,
    show (j.app (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens))).hom y = _ from hy]
  simp only [restrictFun_restrictFun]
  rfl

include hker in

theorem resJ_eq_zero_iff
    (htc : ∀ i l : Fin (n + 1),
      restrictFun (inf_le_left : pullbackChart ιk i ⊓ pullbackChart ιk l ≤ pullbackChart ιk i) (tℓ ιk ℓ hℓ i)
        = restrictFun (inf_le_left : pullbackChart ιk i ⊓ pullbackChart ιk l ≤ pullbackChart ιk i) (frameUnit ιk i l) ^ 1
          * restrictFun (inf_le_right : pullbackChart ιk i ⊓ pullbackChart ιk l ≤ pullbackChart ιk l) (tℓ ιk ℓ hℓ l))
    (i₀ : Fin (n + 1)) (V : (Proj 𝒜).affineOpens) (hV : (V : (Proj 𝒜).Opens) ≤ Proj.basicOpen 𝒜 (X i₀))
    (d : ℕ) (g : (twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).obj (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens))) :
    resJ ιk j (d + 1) (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) g = 0 ↔
      ∃ h : (twist (ιk ≫ ProjSpace.π k n) ιk d).obj (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)), ∀ i,
        g.val i = restrictFun (inf_le_right : ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens) ⊓ pullbackChart ιk i ≤ pullbackChart ιk i)
          (tℓ ιk ℓ hℓ i) * h.val i := by
  have hW : ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens) ≤ pullbackChart ιk i₀ := ιk.preimage_mono hV

  have htW : ∀ i, restrictFun (inf_le_right : (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i ≤ pullbackChart ιk i) (tℓ ιk ℓ hℓ i) =
      restrictFun (inf_le_right : (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i ≤ pullbackChart ιk i) (frameUnit ιk i i₀) *
        restrictFun (inf_le_left.trans hW : (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i ≤ pullbackChart ιk i₀) (tℓ ιk ℓ hℓ i₀) := by
    intro i
    have := congrArg (restrictFun (le_inf inf_le_right (inf_le_left.trans hW) :
      (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i ≤ pullbackChart ιk i ⊓ pullbackChart ιk i₀)) (htc i i₀)
    rw [map_mul, map_pow, pow_one, restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_restrictFun] at this
    exact this
  constructor
  · intro hg

    have h0 : (j.app (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens))).hom (restrictFun (le_inf le_rfl hW : (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ≤ (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i₀) (g.val i₀)) = 0 := by
      rw [app_restrictFun, ← resJ_val ιk j (d + 1) (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) g i₀, hg, twist_zero_val]
      exact map_zero _
    have hmem : restrictFun (le_inf le_rfl hW : (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ≤ (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i₀) (g.val i₀) ∈
        RingHom.ker (j.app (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens))).hom := h0
    rw [ker_app_eq_span ιk j ℓ hℓ 𝓘ℓ h𝓘ℓ hker i₀ V hV, Ideal.mem_span_singleton'] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨spread ιk d i₀ (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) hW c, fun i => ?_⟩
    rw [spread_val, htW i]

    have hgc := g.compat i i₀
    apply restrictFun_injective_of_le_le
      (inf_le_left : ((ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk i₀ ≤ (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i)
      (le_inf le_rfl (inf_le_left.trans hW))
    rw [hgc]

    have hg0 : restrictFun (le_inf (le_trans inf_le_left inf_le_left) inf_le_right :
        ((ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk i₀ ≤ (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i₀) (g.val i₀) =
        restrictFun (inf_le_left.trans inf_le_left : ((ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk i₀ ≤ (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)))
          (c * restrictFun hW (tℓ ιk ℓ hℓ i₀)) := by
      rw [show restrictFun (le_inf (le_trans inf_le_left inf_le_left) inf_le_right :
          ((ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk i₀ ≤ (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i₀) (g.val i₀) =
          restrictFun (inf_le_left.trans inf_le_left : ((ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i) ⊓ pullbackChart ιk i₀ ≤ (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)))
            (restrictFun (le_inf le_rfl hW : (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ≤ _ ⊓ pullbackChart ιk i₀) (g.val i₀))
          from (restrictFun_restrictFun _ _ _).symm, ← hc]
      rfl
    rw [hg0]
    simp only [map_mul, map_pow, restrictFun_restrictFun]
    ring
  · rintro ⟨h, hh⟩
    refine twistObj.ext (funext fun i => ?_)
    rw [resJ_val, hh i, htW i, map_mul, map_mul, twist_zero_val]
    have hz : (j.app ((ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i)).hom
        (restrictFun (inf_le_left.trans hW : (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i ≤ pullbackChart ιk i₀)
          (tℓ ιk ℓ hℓ i₀)) = 0 := by
      rw [← restrictFun_restrictFun (inf_le_left : (ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) ⊓ pullbackChart ιk i ≤ _) hW,
        app_restrictFun,
        show restrictFun hW (tℓ ιk ℓ hℓ i₀) =
          restrictFun (ιk.preimage_mono hV : ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens) ≤ pullbackChart ιk i₀) (tℓ ιk ℓ hℓ i₀) from rfl,
        app_tℓ_eq_zero ιk j ℓ hℓ 𝓘ℓ h𝓘ℓ hker i₀ V hV, map_zero]
    rw [hz, mul_zero, zero_mul]
    rfl

omit hℓ h𝓘ℓ hker in
theorem resJ_surjective_of_eq_preimage (W : Zk.Opens) (V : (Proj 𝒜).affineOpens) (i₀ : Fin (n + 1))
    (hV : (V : (Proj 𝒜).Opens) ≤ Proj.basicOpen 𝒜 (X i₀)) (hWV : W = ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens)) :
    Function.Surjective (resJ ιk j m W) := by
  subst hWV
  exact resJ_surjective ιk j m i₀ V hV

include hker in
theorem resJ_eq_zero_iff'
    (htc : ∀ i l : Fin (n + 1),
      restrictFun (inf_le_left : pullbackChart ιk i ⊓ pullbackChart ιk l ≤ pullbackChart ιk i) (tℓ ιk ℓ hℓ i)
        = restrictFun (inf_le_left : pullbackChart ιk i ⊓ pullbackChart ιk l ≤ pullbackChart ιk i) (frameUnit ιk i l) ^ 1
          * restrictFun (inf_le_right : pullbackChart ιk i ⊓ pullbackChart ιk l ≤ pullbackChart ιk l) (tℓ ιk ℓ hℓ l))
    (W : Zk.Opens) (V : (Proj 𝒜).affineOpens) (i₀ : Fin (n + 1))
    (hV : (V : (Proj 𝒜).Opens) ≤ Proj.basicOpen 𝒜 (X i₀)) (hWV : W = ιk ⁻¹ᵁ (V : (Proj 𝒜).Opens))
    (d : ℕ) (g : (twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).obj W) :
    resJ ιk j (d + 1) W g = 0 ↔
      ∃ h : (twist (ιk ≫ ProjSpace.π k n) ιk d).obj W, ∀ i,
        g.val i = restrictFun (inf_le_right : W ⊓ pullbackChart ιk i ≤ pullbackChart ιk i) (tℓ ιk ℓ hℓ i) * h.val i := by
  subst hWV
  exact resJ_eq_zero_iff ιk j ℓ hℓ 𝓘ℓ h𝓘ℓ hker htc i₀ V hV d g

end Main

section LinearFormCocycle

variable {n : ℕ} {k : Type u} [CommRing k] {Zk : Scheme.{u}}
  (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
  (ℓ : MvPolynomial (Fin (n + 1)) k) (hℓ : ℓ.IsHomogeneous 1)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
local notation "S" => MvPolynomial (Fin (n + 1)) k

theorem restrictFun_app_awayToSection_left (i l : Fin (n + 1)) (z : Away 𝒜 (X i : S)) :
    restrictFun (pullbackOverlap_le_left ιk i l)
        ((ιk.app (Proj.basicOpen 𝒜 (X i))).hom ((Proj.awayToSection 𝒜 (X i)).hom z))
      = (ιk.app (Proj.basicOpen 𝒜 (X i * X l))).hom
          ((Proj.awayToSection 𝒜 (X i * X l)).hom (awayMap 𝒜 (X_mem_one k n l) rfl z)) := by
  have h1 := congrArg (fun (ψ : CommRingCat.of (Away 𝒜 (X i : S)) ⟶ _) => ψ.hom z)
    (Proj.awayMap_awayToSection 𝒜 (X_mem_one k n l) (rfl : (X i * X l : S) = X i * X l))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1
  rw [h1]
  have h2 := congrArg (fun ψ => ψ.hom ((Proj.awayToSection 𝒜 (X i)).hom z))
    (ιk.naturality (homOfLE (show Proj.basicOpen 𝒜 (X i * X l : S) ≤ Proj.basicOpen 𝒜 (X i) from by
      rw [Proj.basicOpen_mul]; exact inf_le_left)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [h2]
  rfl

theorem restrictFun_app_awayToSection_right (i l : Fin (n + 1)) (z : Away 𝒜 (X l : S)) :
    restrictFun (pullbackOverlap_le_right ιk i l)
        ((ιk.app (Proj.basicOpen 𝒜 (X l))).hom ((Proj.awayToSection 𝒜 (X l)).hom z))
      = (ιk.app (Proj.basicOpen 𝒜 (X i * X l))).hom
          ((Proj.awayToSection 𝒜 (X i * X l)).hom
            (awayMap 𝒜 (X_mem_one k n i) (mul_comm (X i) (X l) : (X i * X l : S) = X l * X i) z)) := by
  have h1 := congrArg (fun (ψ : CommRingCat.of (Away 𝒜 (X l : S)) ⟶ _) => ψ.hom z)
    (Proj.awayMap_awayToSection 𝒜 (X_mem_one k n i) (mul_comm (X i) (X l) : (X i * X l : S) = X l * X i))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1
  rw [h1]
  have h2 := congrArg (fun ψ => ψ.hom ((Proj.awayToSection 𝒜 (X l)).hom z))
    (ιk.naturality (homOfLE (show Proj.basicOpen 𝒜 (X i * X l : S) ≤ Proj.basicOpen 𝒜 (X l) from by
      rw [Proj.basicOpen_mul]; exact inf_le_right)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [h2]
  rfl

theorem awayMap_linearFormFrac (i l : Fin (n + 1)) :
    awayMap 𝒜 (X_mem_one k n l) rfl (frac n k i 1 ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩)
      = awayMap 𝒜 (X_mem_one k n l) rfl (ratio k n i l)
        * awayMap 𝒜 (X_mem_one k n i) (mul_comm (X i) (X l) : (X i * X l : S) = X l * X i)
            (frac n k l 1 ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul,
    val_awayMap_ratio k n i l l (X_mem_one k n l) rfl _ ℓ (by rw [frac, HomogeneousLocalization.val_mk]),
    val_awayMap_ratio k n i l l (X_mem_one k n l) rfl _ (X l) (by rw [ratio, Away.val_mk]),
    val_awayMap_ratio k n i l l (X_mem_one k n i) (mul_comm (X i) (X l)) _ ℓ (by rw [frac, HomogeneousLocalization.val_mk]),
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  ring

theorem tℓ_cocycle (i l : Fin (n + 1)) :
    restrictFun (inf_le_left : pullbackChart ιk i ⊓ pullbackChart ιk l ≤ pullbackChart ιk i) (tℓ ιk ℓ hℓ i)
      = restrictFun (inf_le_left : pullbackChart ιk i ⊓ pullbackChart ιk l ≤ pullbackChart ιk i) (frameUnit ιk i l) ^ 1
        * restrictFun (inf_le_right : pullbackChart ιk i ⊓ pullbackChart ιk l ≤ pullbackChart ιk l) (tℓ ιk ℓ hℓ l) := by

  have hO : restrictFun (pullbackOverlap_le_left ιk i l) (tℓ ιk ℓ hℓ i)
      = restrictFun (pullbackOverlap_le_left ιk i l) (frameUnit ιk i l)
        * restrictFun (pullbackOverlap_le_right ιk i l) (tℓ ιk ℓ hℓ l) := by
    have e1 : restrictFun (pullbackOverlap_le_left ιk i l) (tℓ ιk ℓ hℓ i) =
        restrictFun (pullbackOverlap_le_left ιk i l) ((ιk.app (Proj.basicOpen 𝒜 (X i))).hom
          ((Proj.awayToSection 𝒜 (X i)).hom (frac n k i 1 ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩))) := rfl
    have e2 : restrictFun (pullbackOverlap_le_right ιk i l) (tℓ ιk ℓ hℓ l) =
        restrictFun (pullbackOverlap_le_right ιk i l) ((ιk.app (Proj.basicOpen 𝒜 (X l))).hom
          ((Proj.awayToSection 𝒜 (X l)).hom (frac n k l 1 ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩))) := rfl
    rw [e1, e2, restrictFun_frameUnit_left, restrictFun_app_awayToSection_left, restrictFun_app_awayToSection_right,
      awayMap_linearFormFrac ℓ hℓ i l, map_mul, map_mul]
    rfl
  have hle : pullbackChart ιk i ⊓ pullbackChart ιk l ≤ pullbackOverlap ιk i l := (pullbackOverlap_eq_inf ιk i l).symm.le
  have := congrArg (restrictFun hle) hO
  rw [map_mul, restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_restrictFun] at this
  rw [pow_one]
  exact this

end LinearFormCocycle

end TwistCokernelSections

namespace TwistCokernelSections

p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry.OModulePresheaf"

section Cech

variable {k : Type} [CommRing k] {n : ℕ} {Zk Z' : Scheme.{0}}
  (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
  (j : Z' ⟶ Zk) [IsClosedImmersion j] (d : ℕ)
  (μ : Hom (twist (ιk ≫ ProjSpace.π k n) ιk d) (twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)))
  (resJ : ∀ U : Zk.Opens, (twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).obj U →ₗ[k]
    (twist ((j ≫ ιk) ≫ ProjSpace.π k n) (j ≫ ιk) (d + 1)).obj (j ⁻¹ᵁ U))
  (resJ_res : ∀ {U U' : Zk.Opens} (h : U ≤ U') (g : (twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).obj U'),
    resJ U ((twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).res h g)
      = (twist ((j ≫ ιk) ≫ ProjSpace.π k n) (j ≫ ιk) (d + 1)).res (show j ⁻¹ᵁ U ≤ j ⁻¹ᵁ U' from fun _ hx => h hx)
          (resJ U' g))
  (resJ_μ : ∀ (U : Zk.Opens) (x : (twist (ιk ≫ ProjSpace.π k n) ιk d).obj U), resJ U (μ.app U x) = 0)
  (hsurj : ∀ (W : Zk.Opens) (V : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).affineOpens)
    (i₀ : Fin (n + 1)), V.1 ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i₀) →
    W = ιk ⁻¹ᵁ V.1 → Function.Surjective (resJ W))
  (hker : ∀ (W : Zk.Opens) (V : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).affineOpens)
    (i₀ : Fin (n + 1)), V.1 ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i₀) →
    W = ιk ⁻¹ᵁ V.1 → ∀ g, resJ W g = 0 → g ∈ LinearMap.range (μ.app W))

local notation "F" => twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)
local notation "F'" => twist ((j ≫ ιk) ≫ ProjSpace.π k n) (j ≫ ιk) (d + 1)
local notation "Q" => OModulePresheaf.coker μ
local notation "K" => ProjSpace.stdCoverPullback ιk
local notation "K'" => ProjSpace.stdCoverPullback (j ≫ ιk)
local notation "K₀" => ProjSpace.stdCover k n

theorem K'_inter {i : ℕ} (s : (K).Idx i) : (K').inter s = j ⁻¹ᵁ ((K).inter s) := by
  show (⨅ m, (K').U (s.1 m)) = j ⁻¹ᵁ (⨅ m, (K).U (s.1 m))
  rw [preimage_iInf_fin]
  rfl

theorem K_inter {i : ℕ} (s : (K).Idx i) : (K).inter s = ιk ⁻¹ᵁ ((K₀).inter s) := by
  show (⨅ m, (K).U (s.1 m)) = ιk ⁻¹ᵁ (⨅ m, (K₀).U (s.1 m))
  rw [preimage_iInf_fin]
  rfl

noncomputable def σ (W : Zk.Opens) : (Q).obj W →ₗ[k] (F').obj (j ⁻¹ᵁ W) :=
  (LinearMap.range (μ.app W)).liftQ (resJ W) (by
    rintro _ ⟨x, rfl⟩
    exact resJ_μ W x)

theorem σ_mk (W : Zk.Opens) (g : (F).obj W) :
    σ ιk j d μ resJ resJ_μ W (Submodule.Quotient.mk g) = resJ W g := rfl

include resJ_res in
theorem σ_res {W W' : Zk.Opens} (h : W ≤ W') (q : (Q).obj W') :
    σ ιk j d μ resJ resJ_μ W ((Q).res h q)
      = (F').res (show j ⁻¹ᵁ W ≤ j ⁻¹ᵁ W' from fun _ hx => h hx) (σ ιk j d μ resJ resJ_μ W' q) := by
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [coker_res_mk, σ_mk, σ_mk, resJ_res]

noncomputable def T {i : ℕ} (s : (K).Idx i) : (Q).obj ((K).inter s) →ₗ[k] (F').obj ((K').inter s) :=
  (F').res (K'_inter ιk j s).le ∘ₗ σ ιk j d μ resJ resJ_μ ((K).inter s)

include resJ_res in
theorem T_res {i i' : ℕ} (s : (K).Idx i) (s' : (K).Idx i') (h : (K).inter s ≤ (K).inter s')
    (h' : (K').inter s ≤ (K').inter s') (q : (Q).obj ((K).inter s')) :
    T ιk j d μ resJ resJ_μ s ((Q).res h q) = (F').res h' (T ιk j d μ resJ resJ_μ s' q) := by
  simp only [T, LinearMap.comp_apply]
  rw [σ_res ιk j d μ resJ resJ_res resJ_μ h,
    res_irrel (F') _ _ ((K'_inter ιk j s).le.trans (show j ⁻¹ᵁ (K).inter s ≤ j ⁻¹ᵁ (K).inter s' from fun _ hx => h hx)),
    res_irrel (F') _ _ ((K'_inter ιk j s).le.trans (show j ⁻¹ᵁ (K).inter s ≤ j ⁻¹ᵁ (K).inter s' from fun _ hx => h hx))]

include hsurj hker in
theorem T_bijective {i : ℕ} (s : (K).Idx i) : Function.Bijective (T ιk j d μ resJ resJ_μ s) := by
  haveI : IsSeparated (ProjSpace.π k n) := inferInstance
  have hV : IsAffineOpen ((K₀).inter s) := (K₀).isAffineOpen_inter (ProjSpace.π k n) s
  have hle : (K₀).inter s ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X (s.1 0).down) :=
    (K₀).inter_le s 0
  have hW : (K).inter s = ιk ⁻¹ᵁ ((K₀).inter s) := K_inter ιk s
  refine (res_eq_bijective (F') (K'_inter ιk j s)).comp ⟨?_, ?_⟩
  ·
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, σ_mk] at hq
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hker _ ⟨_, hV⟩ _ hle hW g hq)
  · intro y
    obtain ⟨g, hg⟩ := hsurj _ ⟨_, hV⟩ _ hle hW y
    exact ⟨Submodule.Quotient.mk g, by rw [σ_mk, hg]⟩

noncomputable def Φ (i : ℕ) : (Q).cochain (K) i →ₗ[k] (F').cochain (K') i :=
  LinearMap.pi fun s => T ιk j d μ resJ resJ_μ s ∘ₗ LinearMap.proj s

theorem Φ_apply (i : ℕ) (c : (Q).cochain (K) i) (s : (K).Idx i) :
    Φ ιk j d μ resJ resJ_μ i c s = T ιk j d μ resJ resJ_μ s (c s) := rfl

include hsurj hker in
theorem Φ_bijective (i : ℕ) : Function.Bijective (Φ ιk j d μ resJ resJ_μ i) := by
  constructor
  · intro c c' h
    funext s
    exact (T_bijective ιk j d μ resJ resJ_μ hsurj hker s).1 (by rw [← Φ_apply, ← Φ_apply, h])
  · intro c'
    refine ⟨fun s => (T_bijective ιk j d μ resJ resJ_μ hsurj hker s).2 (c' s) |>.choose, funext fun s => ?_⟩
    rw [Φ_apply]
    exact ((T_bijective ιk j d μ resJ resJ_μ hsurj hker s).2 (c' s)).choose_spec

include resJ_res in
theorem Φ_comm (i : ℕ) :
    Φ ιk j d μ resJ resJ_μ (i + 1) ∘ₗ (Q).d (K) i = (F').d (K') i ∘ₗ Φ ιk j d μ resJ resJ_μ i := by
  refine LinearMap.ext fun c => funext fun s => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Φ_apply, OModulePresheaf.d_apply, OModulePresheaf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_zsmul, Φ_apply]
  congr 1
  exact T_res ιk j d μ resJ resJ_res resJ_μ s ((K).face s m) ((K).inter_le_inter_face s m)
    ((K').inter_le_inter_face s m) (c ((K).face s m))

noncomputable def e₀ : (Q).H0 (K) ≃ₗ[k] (F').H0 (K') :=
  kerEquiv ((Q).d (K) 0) ((F').d (K') 0) (Φ ιk j d μ resJ resJ_μ 0) (Φ ιk j d μ resJ resJ_μ 1)
    (Φ_comm ιk j d μ resJ resJ_res resJ_μ 0) (Φ_bijective ιk j d μ resJ resJ_μ hsurj hker 0)
    (Φ_bijective ιk j d μ resJ resJ_μ hsurj hker 1).1

noncomputable def eS (i : ℕ) : (Q).HSucc (K) i ≃ₗ[k] (F').HSucc (K') i :=
  HomologyQuotientEquiv ((Q).d (K) i) ((Q).d (K) (i + 1)) ((F').d (K') i) ((F').d (K') (i + 1))
    (Φ ιk j d μ resJ resJ_μ i) (Φ ιk j d μ resJ resJ_μ (i + 1)) (Φ ιk j d μ resJ resJ_μ (i + 2))
    (Φ_comm ιk j d μ resJ resJ_res resJ_μ i) (Φ_comm ιk j d μ resJ resJ_res resJ_μ (i + 1))
    (Φ_bijective ιk j d μ resJ resJ_μ hsurj hker i).2 (Φ_bijective ιk j d μ resJ resJ_μ hsurj hker (i + 1))
    (Φ_bijective ιk j d μ resJ resJ_μ hsurj hker (i + 2)).1

theorem e₀_val (c : (Q).H0 (K)) (s : (K').Idx 0) :
    (e₀ ιk j d μ resJ resJ_res resJ_μ hsurj hker c).1 s = T ιk j d μ resJ resJ_μ s (c.1 s) := rfl

theorem e₀_proj_val (c : (F).cochain (K) 0) (hc : c ∈ (F).H0 (K)) (s : (K').Idx 0) (i : Fin (n + 1))
    (h : (K').inter s ⊓ pullbackChart (j ≫ ιk) i ≤ j ⁻¹ᵁ ((K).inter s) ⊓ pullbackChart (j ≫ ιk) i) :
    ((e₀ ιk j d μ resJ resJ_res resJ_μ hsurj hker
        ((OModulePresheaf.imCokerSES μ).proj.toAffHom.H0Map (K) ⟨c, hc⟩)).1 s).val i
      = ProjSpace.restrictFun h ((resJ ((K).inter s) (c s)).val i) := rfl

end Cech

end TwistCokernelSections

theorem solution
    (n : ℕ) (k : Type) [CommRing k]
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (ℓ : MvPolynomial (Fin (n + 1)) k) (hℓ : ℓ.IsHomogeneous 1)
    (hnzd : ∀ (i : Fin (n + 1)) (t : Γ(Zk, ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
      (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
          (HomogeneousLocalization.mk
            { deg := 1
              num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
              den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
              den_mem := ⟨1, rfl⟩ }))) * t = 0 → t = 0)
    (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData)
    (h𝓘ℓ : (∀ i : Fin (n + 1),
        𝓘ℓ.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) (ProjSpace.X_mem_one k n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous d),
          G ∈ Ideal.span {ℓ} ∧
          s = Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }))
    (Z' : Scheme.{0}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι']
    (hker : ι'.ker = ιk.ker ⊔ 𝓘ℓ) (d : ℕ)
    (htc : ∀ i j : Fin (n + 1),
      ProjSpace.restrictFun (inf_le_left : ProjSpace.pullbackChart ιk i ⊓ ProjSpace.pullbackChart ιk j ≤ _)
          ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := 1
                  num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
                  den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                  den_mem := ⟨1, rfl⟩ })))
        = ProjSpace.restrictFun (inf_le_left : ProjSpace.pullbackChart ιk i ⊓ ProjSpace.pullbackChart ιk j ≤ _)
            (ProjSpace.frameUnit ιk i j) ^ 1
          * ProjSpace.restrictFun (inf_le_right : ProjSpace.pullbackChart ιk i ⊓ ProjSpace.pullbackChart ιk j ≤ _)
          ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X j)))
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X j)
              (HomogeneousLocalization.mk
                { deg := 1
                  num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
                  den := ⟨MvPolynomial.X j ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow j 1)⟩
                  den_mem := ⟨1, rfl⟩ }))))
    (μ : OModulePresheaf.Hom (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d)
      (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)))
    (hμ : ∀ (U : Zk.Opens) (g : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).obj U) (i : Fin (n + 1)),
      (μ.app U g).val i
        = ProjSpace.restrictFun (inf_le_right : U ⊓ ProjSpace.pullbackChart ιk i ≤ _)
          ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := 1
                  num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
                  den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                  den_mem := ⟨1, rfl⟩ }))) * g.val i) :
    ∃ (e₀ : (OModulePresheaf.coker μ).H0 (ProjSpace.stdCoverPullback ιk) ≃ₗ[k]
        (ProjSpace.twist (ι' ≫ ProjSpace.π k n) ι' (d + 1)).H0 (ProjSpace.stdCoverPullback ι'))
      (_e : ∀ i : ℕ, (OModulePresheaf.coker μ).HSucc (ProjSpace.stdCoverPullback ιk) i ≃ₗ[k]
        (ProjSpace.twist (ι' ≫ ProjSpace.π k n) ι' (d + 1)).HSucc (ProjSpace.stdCoverPullback ι') i),
      ∀ (c : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).cochain (ProjSpace.stdCoverPullback ιk) 0)
        (hc : c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).H0 (ProjSpace.stdCoverPullback ιk))
        (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous (d + 1)),
          (∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
            (c s).val i =
              ProjSpace.restrictFun
                (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                  ProjSpace.pullbackChart ιk i)
                (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d + 1
                    num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule (d + 1) G).mpr hG⟩
                    den := ⟨MvPolynomial.X i ^ (d + 1), (MvPolynomial.mem_homogeneousSubmodule (d + 1) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (d + 1))⟩
                    den_mem := ⟨d + 1, rfl⟩ })))) →
          ∀ (s : (ProjSpace.stdCoverPullback ι').Idx 0) (i : Fin (n + 1)),
            ((e₀ ((OModulePresheaf.imCokerSES μ).proj.toAffHom.H0Map (ProjSpace.stdCoverPullback ιk) ⟨c, hc⟩)).1 s).val i =
              ProjSpace.restrictFun
                (inf_le_right : (ProjSpace.stdCoverPullback ι').inter s ⊓ ProjSpace.pullbackChart ι' i ≤
                  ProjSpace.pullbackChart ι' i)
                (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d + 1
                    num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule (d + 1) G).mpr hG⟩
                    den := ⟨MvPolynomial.X i ^ (d + 1), (MvPolynomial.mem_homogeneousSubmodule (d + 1) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (d + 1))⟩
                    den_mem := ⟨d + 1, rfl⟩ }))) := by
  classical

  obtain ⟨j, hj⟩ : ∃ j : Z' ⟶ Zk, j ≫ ιk = ι' :=
    ⟨IsClosedImmersion.lift ιk ι' (hker ▸ le_sup_left), IsClosedImmersion.lift_fac _ _ _⟩
  subst hj
  haveI : IsClosedImmersion j := IsClosedImmersion.of_comp_isClosedImmersion j ιk

  have resJ_μ : ∀ (U : Zk.Opens) (x : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).obj U),
      TwistCokernelSections.resJ ιk j (d + 1) U (μ.app U x) = 0 := by
    intro U x
    refine ProjSpace.twistObj.ext (funext fun i => ?_)
    have hV : IsAffineOpen (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)) :=
      (ProjSpace.stdCover k n).isAffineOpen ⟨i⟩
    have h0 := TwistCokernelSections.app_tℓ_eq_zero ιk j ℓ hℓ 𝓘ℓ h𝓘ℓ hker i ⟨_, hV⟩ le_rfl
    have h0' : (j.app (ProjSpace.pullbackChart ιk i)).hom
        (ProjSpace.restrictFun (le_refl (ProjSpace.pullbackChart ιk i)) (TwistCokernelSections.tℓ ιk ℓ hℓ i)) = 0 := h0
    rw [ProjSpace.restrictFun_refl] at h0'
    have h1 : (j.app (U ⊓ ProjSpace.pullbackChart ιk i)).hom
        (ProjSpace.restrictFun (inf_le_right : U ⊓ ProjSpace.pullbackChart ιk i ≤ ProjSpace.pullbackChart ιk i)
          (TwistCokernelSections.tℓ ιk ℓ hℓ i)) = 0 := by
      rw [TwistCokernelSections.app_restrictFun, h0', map_zero]
    rw [TwistCokernelSections.resJ_val, hμ, map_mul, TwistCokernelSections.twist_zero_val]
    change (j.app (U ⊓ ProjSpace.pullbackChart ιk i)).hom
        (ProjSpace.restrictFun (inf_le_right : U ⊓ ProjSpace.pullbackChart ιk i ≤ ProjSpace.pullbackChart ιk i)
          (TwistCokernelSections.tℓ ιk ℓ hℓ i)) * _ = 0
    rw [h1, zero_mul]
  have hsurj : ∀ (W : Zk.Opens) (V : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).affineOpens)
      (i₀ : Fin (n + 1)), V.1 ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i₀) →
      W = ιk ⁻¹ᵁ V.1 → Function.Surjective (TwistCokernelSections.resJ ιk j (d + 1) W) :=
    fun W V i₀ hV hW => TwistCokernelSections.resJ_surjective_of_eq_preimage ιk j (d + 1) W V i₀ hV hW
  have hker' : ∀ (W : Zk.Opens) (V : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).affineOpens)
      (i₀ : Fin (n + 1)), V.1 ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i₀) →
      W = ιk ⁻¹ᵁ V.1 → ∀ g, TwistCokernelSections.resJ ιk j (d + 1) W g = 0 → g ∈ LinearMap.range (μ.app W) := by
    intro W V i₀ hV hW g hg
    obtain ⟨h, hh⟩ := (TwistCokernelSections.resJ_eq_zero_iff' ιk j ℓ hℓ 𝓘ℓ h𝓘ℓ hker htc W V i₀ hV hW d g).mp hg
    refine ⟨h, ProjSpace.twistObj.ext (funext fun i => ?_)⟩
    rw [hμ]
    exact (hh i).symm
  refine ⟨TwistCokernelSections.e₀ ιk j d μ (TwistCokernelSections.resJ ιk j (d + 1)) (fun h g => TwistCokernelSections.resJ_res ιk j (d + 1) h g)
      resJ_μ hsurj hker',
    fun i => TwistCokernelSections.eS ιk j d μ (TwistCokernelSections.resJ ιk j (d + 1)) (fun h g => TwistCokernelSections.resJ_res ιk j (d + 1) h g)
      resJ_μ hsurj hker' i, ?_⟩
  intro c hc G hG hcG s i
  rw [TwistCokernelSections.e₀_proj_val ιk j d μ (TwistCokernelSections.resJ ιk j (d + 1)) (fun h g => TwistCokernelSections.resJ_res ιk j (d + 1) h g)
      resJ_μ hsurj hker' c hc s i (inf_le_inf_right _ (TwistCokernelSections.K'_inter ιk j s).le),
    TwistCokernelSections.resJ_val, hcG s i, TwistCokernelSections.app_restrictFun]
  refine (ProjSpace.restrictFun_restrictFun _ _ _).trans ?_
  rfl
end S_AlgebraicGeometry_ProjSpace_exists_linearEquiv_H0_HSucc_coker_twist_of_ker_eq_sup
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.exists_linearEquiv_H0_HSucc_coker_twist_of_ker_eq_sup
    (n : ℕ) (k : Type) [CommRing k]
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (ℓ : MvPolynomial (Fin (n + 1)) k) (hℓ : ℓ.IsHomogeneous 1)
    (hnzd : ∀ (i : Fin (n + 1)) (t : Γ(Zk, ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
      (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
          (HomogeneousLocalization.mk
            { deg := 1
              num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
              den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
              den_mem := ⟨1, rfl⟩ }))) * t = 0 → t = 0)
    (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData)
    (h𝓘ℓ : (∀ i : Fin (n + 1),
        𝓘ℓ.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) (ProjSpace.X_mem_one k n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous d),
          G ∈ Ideal.span {ℓ} ∧
          s = Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }))
    (Z' : Scheme.{0}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι']
    (hker : ι'.ker = ιk.ker ⊔ 𝓘ℓ) (d : ℕ)
    (htc : ∀ i j : Fin (n + 1),
      ProjSpace.restrictFun (inf_le_left : ProjSpace.pullbackChart ιk i ⊓ ProjSpace.pullbackChart ιk j ≤ _)
          ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := 1
                  num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
                  den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                  den_mem := ⟨1, rfl⟩ })))
        = ProjSpace.restrictFun (inf_le_left : ProjSpace.pullbackChart ιk i ⊓ ProjSpace.pullbackChart ιk j ≤ _)
            (ProjSpace.frameUnit ιk i j) ^ 1
          * ProjSpace.restrictFun (inf_le_right : ProjSpace.pullbackChart ιk i ⊓ ProjSpace.pullbackChart ιk j ≤ _)
          ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X j)))
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X j)
              (HomogeneousLocalization.mk
                { deg := 1
                  num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
                  den := ⟨MvPolynomial.X j ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow j 1)⟩
                  den_mem := ⟨1, rfl⟩ }))))
    (μ : OModulePresheaf.Hom (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d)
      (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)))
    (hμ : ∀ (U : Zk.Opens) (g : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).obj U) (i : Fin (n + 1)),
      (μ.app U g).val i
        = ProjSpace.restrictFun (inf_le_right : U ⊓ ProjSpace.pullbackChart ιk i ≤ _)
          ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := 1
                  num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
                  den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                  den_mem := ⟨1, rfl⟩ }))) * g.val i) :
    ∃ (e₀ : (OModulePresheaf.coker μ).H0 (ProjSpace.stdCoverPullback ιk) ≃ₗ[k]
        (ProjSpace.twist (ι' ≫ ProjSpace.π k n) ι' (d + 1)).H0 (ProjSpace.stdCoverPullback ι'))
      (_e : ∀ i : ℕ, (OModulePresheaf.coker μ).HSucc (ProjSpace.stdCoverPullback ιk) i ≃ₗ[k]
        (ProjSpace.twist (ι' ≫ ProjSpace.π k n) ι' (d + 1)).HSucc (ProjSpace.stdCoverPullback ι') i),
      ∀ (c : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).cochain (ProjSpace.stdCoverPullback ιk) 0)
        (hc : c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).H0 (ProjSpace.stdCoverPullback ιk))
        (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous (d + 1)),
          (∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
            (c s).val i =
              ProjSpace.restrictFun
                (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                  ProjSpace.pullbackChart ιk i)
                (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d + 1
                    num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule (d + 1) G).mpr hG⟩
                    den := ⟨MvPolynomial.X i ^ (d + 1), (MvPolynomial.mem_homogeneousSubmodule (d + 1) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (d + 1))⟩
                    den_mem := ⟨d + 1, rfl⟩ })))) →
          ∀ (s : (ProjSpace.stdCoverPullback ι').Idx 0) (i : Fin (n + 1)),
            ((e₀ ((OModulePresheaf.imCokerSES μ).proj.toAffHom.H0Map (ProjSpace.stdCoverPullback ιk) ⟨c, hc⟩)).1 s).val i =
              ProjSpace.restrictFun
                (inf_le_right : (ProjSpace.stdCoverPullback ι').inter s ⊓ ProjSpace.pullbackChart ι' i ≤
                  ProjSpace.pullbackChart ι' i)
                (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d + 1
                    num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule (d + 1) G).mpr hG⟩
                    den := ⟨MvPolynomial.X i ^ (d + 1), (MvPolynomial.mem_homogeneousSubmodule (d + 1) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (d + 1))⟩
                    den_mem := ⟨d + 1, rfl⟩ }))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_linearEquiv_H0_HSucc_coker_twist_of_ker_eq_sup.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_affSES_twist_succ_of_forall_mul_eq_zero_imp

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TwistShortExactSequence

open AlgebraicGeometry.ProjSpace

theorem restrictFun_injective_of_le_le {X : Scheme.{0}} {W W' : X.Opens} (h : W ≤ W') (h' : W' ≤ W) {x y : Γ(X, W')}
    (hxy : restrictFun h x = restrictFun h y) : x = y := by
  have e : W = W' := le_antisymm h h'
  subst e
  rwa [restrictFun_refl, restrictFun_refl] at hxy

end TwistShortExactSequence

theorem solution
    (n : ℕ) (k : Type) [CommRing k]
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (ℓ : MvPolynomial (Fin (n + 1)) k) (hℓ : ℓ.IsHomogeneous 1)
    (hnzd : ∀ (i : Fin (n + 1)) (t : Γ(Zk, ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
      (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
          (HomogeneousLocalization.mk
            { deg := 1
              num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
              den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
              den_mem := ⟨1, rfl⟩ }))) * t = 0 → t = 0)
    (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData)
    (h𝓘ℓ : (∀ i : Fin (n + 1),
        𝓘ℓ.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) (ProjSpace.X_mem_one k n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous d),
          G ∈ Ideal.span {ℓ} ∧
          s = Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }))
    (Z' : Scheme.{0}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι']
    (hker : ι'.ker = ιk.ker ⊔ 𝓘ℓ) (d : ℕ) :
    ∃ (F₃ : OModulePresheaf (ιk ≫ ProjSpace.π k n))
      (S : OModulePresheaf.AffSES (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d)
        (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)) F₃)
      (e₀ : F₃.H0 (ProjSpace.stdCoverPullback ιk) ≃ₗ[k]
        (ProjSpace.twist (ι' ≫ ProjSpace.π k n) ι' (d + 1)).H0 (ProjSpace.stdCoverPullback ι'))
      (_e : ∀ i : ℕ, F₃.HSucc (ProjSpace.stdCoverPullback ιk) i ≃ₗ[k]
        (ProjSpace.twist (ι' ≫ ProjSpace.π k n) ι' (d + 1)).HSucc (ProjSpace.stdCoverPullback ι') i),

      ∀ (c : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).cochain (ProjSpace.stdCoverPullback ιk) 0)
        (hc : c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).H0 (ProjSpace.stdCoverPullback ιk))
        (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous (d + 1)),
          (∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
            (c s).val i =
              ProjSpace.restrictFun
                (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                  ProjSpace.pullbackChart ιk i)
                (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d + 1
                    num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule (d + 1) G).mpr hG⟩
                    den := ⟨MvPolynomial.X i ^ (d + 1), (MvPolynomial.mem_homogeneousSubmodule (d + 1) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (d + 1))⟩
                    den_mem := ⟨d + 1, rfl⟩ })))) →
          ∀ (s : (ProjSpace.stdCoverPullback ι').Idx 0) (i : Fin (n + 1)),
            ((e₀ (S.proj.H0Map (ProjSpace.stdCoverPullback ιk) ⟨c, hc⟩)).1 s).val i =
              ProjSpace.restrictFun
                (inf_le_right : (ProjSpace.stdCoverPullback ι').inter s ⊓ ProjSpace.pullbackChart ι' i ≤
                  ProjSpace.pullbackChart ι' i)
                (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d + 1
                    num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule (d + 1) G).mpr hG⟩
                    den := ⟨MvPolynomial.X i ^ (d + 1), (MvPolynomial.mem_homogeneousSubmodule (d + 1) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (d + 1))⟩
                    den_mem := ⟨d + 1, rfl⟩ }))) := by

  set t : ∀ i : Fin (n + 1), Γ(Zk, ProjSpace.pullbackChart ιk i) := fun i => ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := 1
                  num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
                  den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                  den_mem := ⟨1, rfl⟩ }))) with ht

  have htc : ∀ i j : Fin (n + 1),
      ProjSpace.restrictFun (inf_le_left : ProjSpace.pullbackChart ιk i ⊓ ProjSpace.pullbackChart ιk j ≤ _) (t i)
        = ProjSpace.restrictFun (inf_le_left : ProjSpace.pullbackChart ιk i ⊓ ProjSpace.pullbackChart ιk j ≤ _)
            (ProjSpace.frameUnit ιk i j) ^ 1
          * ProjSpace.restrictFun (inf_le_right : ProjSpace.pullbackChart ιk i ⊓ ProjSpace.pullbackChart ιk j ≤ _) (t j) := by
    obtain ⟨θ, hθ, -⟩ := AlgebraicGeometry.ProjSpace.exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq ιk 1
    intro i j
    have hc := (θ ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩).compat i j
    rw [hθ ℓ hℓ i, hθ ℓ hℓ j] at hc

    have hle : (⊤ ⊓ ProjSpace.pullbackChart ιk i) ⊓ ProjSpace.pullbackChart ιk j
        ≤ ProjSpace.pullbackChart ιk i ⊓ ProjSpace.pullbackChart ιk j :=
      inf_le_inf_right _ inf_le_right
    have hge : ProjSpace.pullbackChart ιk i ⊓ ProjSpace.pullbackChart ιk j
        ≤ (⊤ ⊓ ProjSpace.pullbackChart ιk i) ⊓ ProjSpace.pullbackChart ιk j :=
      inf_le_inf_right _ (le_inf le_top le_rfl)
    apply TwistShortExactSequence.restrictFun_injective_of_le_le hle hge
    rw [map_mul, map_pow, ProjSpace.restrictFun_restrictFun, ProjSpace.restrictFun_restrictFun,
      ProjSpace.restrictFun_restrictFun]
    rw [ProjSpace.restrictFun_restrictFun, ProjSpace.restrictFun_restrictFun] at hc
    exact hc
  obtain ⟨μ, hμ, hμi⟩ := AlgebraicGeometry.ProjSpace.exists_hom_twist_val_eq_mul_and_injective_of_cocycle
    (ιk ≫ ProjSpace.π k n) ιk 1 t htc (fun i y h => hnzd i y h) d
  obtain ⟨e₀, e, he⟩ := AlgebraicGeometry.ProjSpace.exists_linearEquiv_H0_HSucc_coker_twist_of_ker_eq_sup
    n k Zk ιk ℓ hℓ hnzd 𝓘ℓ h𝓘ℓ Z' ι' hker d htc μ hμ
  refine ⟨OModulePresheaf.coker μ,
    { inc := μ.toAffHom
      proj := (OModulePresheaf.imCokerSES μ).proj.toAffHom
      injective := fun U => hμi U.1
      surjective := fun U => (OModulePresheaf.imCokerSES μ).surjective U.1
      exact := fun U => ?_ }, e₀, e, he⟩
  show LinearMap.range (μ.app U.1) = LinearMap.ker ((LinearMap.range (μ.app U.1)).mkQ)
  rw [Submodule.ker_mkQ]
end S_AlgebraicGeometry_ProjSpace_exists_affSES_twist_succ_of_forall_mul_eq_zero_imp
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.exists_affSES_twist_succ_of_forall_mul_eq_zero_imp
    (n : ℕ) (k : Type) [CommRing k]
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (ℓ : MvPolynomial (Fin (n + 1)) k) (hℓ : ℓ.IsHomogeneous 1)
    (hnzd : ∀ (i : Fin (n + 1)) (t : Γ(Zk, ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
      (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
          (HomogeneousLocalization.mk
            { deg := 1
              num := ⟨ℓ, (MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ⟩
              den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
              den_mem := ⟨1, rfl⟩ }))) * t = 0 → t = 0)
    (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData)
    (h𝓘ℓ : (∀ i : Fin (n + 1),
        𝓘ℓ.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) (ProjSpace.X_mem_one k n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous d),
          G ∈ Ideal.span {ℓ} ∧
          s = Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }))
    (Z' : Scheme.{0}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι']
    (hker : ι'.ker = ιk.ker ⊔ 𝓘ℓ) (d : ℕ) :
    ∃ (F₃ : OModulePresheaf (ιk ≫ ProjSpace.π k n))
      (S : OModulePresheaf.AffSES (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d)
        (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)) F₃)
      (e₀ : F₃.H0 (ProjSpace.stdCoverPullback ιk) ≃ₗ[k]
        (ProjSpace.twist (ι' ≫ ProjSpace.π k n) ι' (d + 1)).H0 (ProjSpace.stdCoverPullback ι'))
      (_e : ∀ i : ℕ, F₃.HSucc (ProjSpace.stdCoverPullback ιk) i ≃ₗ[k]
        (ProjSpace.twist (ι' ≫ ProjSpace.π k n) ι' (d + 1)).HSucc (ProjSpace.stdCoverPullback ι') i),

      ∀ (c : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).cochain (ProjSpace.stdCoverPullback ιk) 0)
        (hc : c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).H0 (ProjSpace.stdCoverPullback ιk))
        (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous (d + 1)),
          (∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
            (c s).val i =
              ProjSpace.restrictFun
                (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                  ProjSpace.pullbackChart ιk i)
                (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d + 1
                    num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule (d + 1) G).mpr hG⟩
                    den := ⟨MvPolynomial.X i ^ (d + 1), (MvPolynomial.mem_homogeneousSubmodule (d + 1) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (d + 1))⟩
                    den_mem := ⟨d + 1, rfl⟩ })))) →
          ∀ (s : (ProjSpace.stdCoverPullback ι').Idx 0) (i : Fin (n + 1)),
            ((e₀ (S.proj.H0Map (ProjSpace.stdCoverPullback ιk) ⟨c, hc⟩)).1 s).val i =
              ProjSpace.restrictFun
                (inf_le_right : (ProjSpace.stdCoverPullback ι').inter s ⊓ ProjSpace.pullbackChart ι' i ≤
                  ProjSpace.pullbackChart ι' i)
                (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d + 1
                    num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule (d + 1) G).mpr hG⟩
                    den := ⟨MvPolynomial.X i ^ (d + 1), (MvPolynomial.mem_homogeneousSubmodule (d + 1) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (d + 1))⟩
                    den_mem := ⟨d + 1, rfl⟩ }))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_affSES_twist_succ_of_forall_mul_eq_zero_imp.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_AffSES_injective_inc_HSuccMap_of_forall_subsingleton_HSucc_of_surjective_proj_H0Map

open AlgebraicGeometry

universe u

set_option autoImplicit false

namespace InjectiveCohomologyMap

open AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
  {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (K : V.OrderedAffineCover)

theorem injective_HSuccMap_succ (i : ℕ) [Subsingleton (F₃.HSucc K i)] :
    Function.Injective (S.inc.HSuccMap K (i + 1)) := by
  obtain ⟨δ₀, δ, -, -, -, h4⟩ := S.exists_connectingHom K
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := h4 i hx
  rw [Subsingleton.elim y 0, map_zero]
  exact Submodule.zero_mem _

theorem cochainMap_inc_injective (i : ℕ) : Function.Injective (S.inc.cochainMap K i) := by
  intro f g h
  funext s
  apply S.injective (K.affineInter π s)
  have := congr_fun h s
  rwa [AffHom.cochainMap_apply, AffHom.cochainMap_apply] at this

theorem cochainMap_proj_inc (i : ℕ) (f : F₁.cochain K i) :
    S.proj.cochainMap K i (S.inc.cochainMap K i f) = 0 := by
  funext s
  rw [AffHom.cochainMap_apply, AffHom.cochainMap_apply, Pi.zero_apply, ← LinearMap.mem_ker, ← S.exact]
  exact ⟨f s, rfl⟩

theorem exists_cochainMap_inc_eq (i : ℕ) (g : F₂.cochain K i) (hg : S.proj.cochainMap K i g = 0) :
    ∃ f : F₁.cochain K i, S.inc.cochainMap K i f = g := by
  have h : ∀ s : K.Idx i, ∃ x : F₁.obj (K.inter s), S.inc.app (K.affineInter π s) x = g s := by
    intro s
    have hs : g s ∈ LinearMap.ker (S.proj.app (K.affineInter π s)) := by
      rw [LinearMap.mem_ker, ← AffHom.cochainMap_apply, hg, Pi.zero_apply]
    rw [← S.exact] at hs
    exact hs
  choose f hf using h
  exact ⟨f, funext fun s => by rw [AffHom.cochainMap_apply, hf]⟩

theorem injective_HSuccMap_zero (hs : Function.Surjective (S.proj.H0Map K)) :
    Function.Injective (S.inc.HSuccMap K 0) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [LinearMap.mem_ker, Submodule.mkQ_apply, AffHom.HSuccMap_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap] at hx
  obtain ⟨y, hy⟩ := hx
  rw [Submodule.subtype_apply, AffHom.kerMap_coe] at hy

  have hp : S.proj.cochainMap K 0 y ∈ F₃.H0 K := by
    show F₃.d K 0 (S.proj.cochainMap K 0 y) = 0
    rw [← LinearMap.comp_apply, ← AffHom.cochainMap_comp_d, LinearMap.comp_apply, hy, cochainMap_proj_inc]
  obtain ⟨y', hy'⟩ := hs ⟨_, hp⟩
  have hy'v : S.proj.cochainMap K 0 (y'.1) = S.proj.cochainMap K 0 y := by
    have := congr_arg Subtype.val hy'
    rwa [AffHom.kerMap_coe] at this
  obtain ⟨w, hw⟩ := exists_cochainMap_inc_eq S K 0 (y - y'.1) (by rw [map_sub, hy'v, sub_self])
  have hdw : S.inc.cochainMap K 1 (F₁.d K 0 w) = S.inc.cochainMap K 1 z.1 := by
    rw [← LinearMap.comp_apply, AffHom.cochainMap_comp_d, LinearMap.comp_apply, hw, map_sub, hy,
      LinearMap.mem_ker.1 y'.2, sub_zero]
  have := cochainMap_inc_injective S K 1 hdw
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact ⟨w, by rw [Submodule.subtype_apply]; exact this⟩

end InjectiveCohomologyMap

theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
    {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (K : V.OrderedAffineCover)
    (h₃ : ∀ i : ℕ, Subsingleton (F₃.HSucc K i))
    (hsurj : Function.Surjective (S.proj.H0Map K)) :
    ∀ i : ℕ, Function.Injective (S.inc.HSuccMap K i) := by
  intro i
  cases i with
  | zero => exact InjectiveCohomologyMap.injective_HSuccMap_zero S K hsurj
  | succ i => haveI := h₃ i; exact InjectiveCohomologyMap.injective_HSuccMap_succ S K i
end S_AlgebraicGeometry_OModulePresheaf_AffSES_injective_inc_HSuccMap_of_forall_subsingleton_HSucc_of_surjective_proj_H0Map
end FermatProofs
end
section

open AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.AffSES.injective_inc_HSuccMap_of_forall_subsingleton_HSucc_of_surjective_proj_H0Map
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
    {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (K : V.OrderedAffineCover)
    (h₃ : ∀ i : ℕ, Subsingleton (F₃.HSucc K i))
    (hsurj : Function.Surjective (S.proj.H0Map K)) :
    ∀ i : ℕ, Function.Injective (S.inc.HSuccMap K i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_AffSES_injective_inc_HSuccMap_of_forall_subsingleton_HSucc_of_surjective_proj_H0Map.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_forall_H0_twist_exists_of_forall_subsingleton_HSucc_of_maximal_growth
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TwistSectionsMaximalGrowth

def top (d a : ℕ) : ℕ := Nat.findGreatest (fun k => k.choose (d + 1) ≤ a) (a + d + 1)

theorem macaulayPow_succ (d a : ℕ) :
    Nat.macaulayPow (d + 1) a = (top d a + 1).choose (d + 2) +
      Nat.macaulayPow d (a - (top d a).choose (d + 1)) := by
  rw [Nat.macaulayPow]; rfl

theorem sub_le_choose (d : ℕ) : ∀ k : ℕ, k - d ≤ k.choose (d + 1)
  | 0 => by simp
  | k + 1 => by
      rw [Nat.choose_succ_succ']
      have ih := sub_le_choose d k
      rcases lt_or_ge k d with h | h
      · have : k + 1 - d = 0 := by omega
        omega
      · have hpos : 1 ≤ k.choose d := Nat.choose_pos h
        omega

theorem lt_choose_of_top_lt (d a : ℕ) {k : ℕ} (hk : top d a < k) : a < k.choose (d + 1) := by
  rcases le_or_gt k (a + d + 1) with h | h
  · have := Nat.findGreatest_is_greatest (P := fun k => k.choose (d + 1) ≤ a) hk h
    simpa using this
  · have := sub_le_choose d k
    omega

theorem le_top_of_choose_le (d a k : ℕ) (h : k.choose (d + 1) ≤ a) : k ≤ top d a := by
  by_contra h'
  push Not at h'
  have := lt_choose_of_top_lt d a h'
  omega

theorem d_lt_top_of_pos (d a : ℕ) (ha : 0 < a) : d < top d a := by
  have := le_top_of_choose_le d a (d + 1) (by simp; omega)
  omega

theorem one_le_macaulayPow {e a : ℕ} (he : 1 ≤ e) (ha : 1 ≤ a) : 1 ≤ Nat.macaulayPow e a := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  rw [macaulayPow_succ]
  have h1 : d < top d a := d_lt_top_of_pos d a ha
  have h2 : 1 ≤ (top d a + 1).choose (d + 2) := Nat.choose_pos (by omega)
  omega

section Theta

variable {n : ℕ} {k : Type} [Field k] {Zk : Scheme.{0}}
  (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk] (d : ℕ)

noncomputable def chartVal (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d) (i : Fin (n + 1)) :
    Γ(Zk, ProjSpace.pullbackChart ιk i) :=
  (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
    (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
      (HomogeneousLocalization.mk
        { deg := d
          num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
          den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
            (MvPolynomial.isHomogeneous_X_pow i d)⟩
          den_mem := ⟨d, rfl⟩ }))

theorem isHomogeneous_of_mem (F : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) :
    (F : MvPolynomial (Fin (n + 1)) k).IsHomogeneous d :=
  (MvPolynomial.mem_homogeneousSubmodule d _).mp F.2

def vertex (i : Fin (n + 1)) : (ProjSpace.stdCoverPullback ιk).Idx 0 :=
  ⟨fun _ => ULift.up i, fun a b hab => absurd (Fin.lt_def.mp hab) (by have := a.isLt; have := b.isLt; omega)⟩

theorem chart_le_inter_vertex (i : Fin (n + 1)) :
    ProjSpace.pullbackChart ιk i ≤ (ProjSpace.stdCoverPullback ιk).inter (vertex ιk i) ⊓ ProjSpace.pullbackChart ιk i :=
  le_inf (le_iInf fun _ => le_rfl) le_rfl

theorem exists_theta :
    ∃ Θ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d) →ₗ[k]
        ↥((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk)),
      ∀ (F : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d))
        (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
        ((Θ F : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).cochain (ProjSpace.stdCoverPullback ιk) 0) s).val i =
          ProjSpace.restrictFun
            (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤ ProjSpace.pullbackChart ιk i)
            (chartVal ιk d F (isHomogeneous_of_mem d F) i) := by
  obtain ⟨θ, hθ, -⟩ := ProjSpace.exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq ιk d

  let T := ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d
  let K := ProjSpace.stdCoverPullback ιk
  let Θ₀ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d) →ₗ[k] T.cochain K 0 :=
    LinearMap.pi fun s => (T.res (le_top : K.inter s ≤ ⊤)).comp θ
  have hΘ₀ : ∀ F s, Θ₀ F s = T.res (le_top : K.inter s ≤ ⊤) (θ F) := fun F s => rfl
  have hcoc : ∀ F, Θ₀ F ∈ T.H0 K := by
    intro F
    rw [LinearMap.mem_ker]
    funext s
    rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, hΘ₀, OModulePresheaf.res_res]
    exact add_neg_cancel _
  refine ⟨LinearMap.codRestrict (T.H0 K) Θ₀ hcoc, fun F s i => ?_⟩
  rw [LinearMap.codRestrict_apply, hΘ₀]
  show (ProjSpace.twistRes (ιk ≫ ProjSpace.π k n) ιk d (le_top : K.inter s ≤ ⊤) (θ F)).val i = _
  rw [ProjSpace.twistRes_val]
  have hF := hθ F.1 (isHomogeneous_of_mem d F) i
  rw [show (⟨F.1, (MvPolynomial.mem_homogeneousSubmodule d F.1).mpr (isHomogeneous_of_mem d F)⟩ :
      ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) = F from Subtype.ext rfl] at hF
  rw [hF, ProjSpace.restrictFun_restrictFun]
  rfl

variable {ιk d}

theorem theta_eq_zero_iff
    (Θ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d) →ₗ[k]
        ↥((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk)))
    (hΘ : ∀ (F : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d))
        (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
        ((Θ F : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).cochain (ProjSpace.stdCoverPullback ιk) 0) s).val i =
          ProjSpace.restrictFun
            (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤ ProjSpace.pullbackChart ιk i)
            (chartVal ιk d F (isHomogeneous_of_mem d F) i))
    (F : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) :
    Θ F = 0 ↔ ∀ i : Fin (n + 1), chartVal ιk d F (isHomogeneous_of_mem d F) i = 0 := by
  constructor
  · intro h i
    have h1 := hΘ F (vertex ιk i) i
    rw [h] at h1
    have h2 : ProjSpace.restrictFun (chart_le_inter_vertex ιk i)
        (ProjSpace.restrictFun
          (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter (vertex ιk i) ⊓ ProjSpace.pullbackChart ιk i ≤
            ProjSpace.pullbackChart ιk i)
          (chartVal ιk d F (isHomogeneous_of_mem d F) i)) = chartVal ιk d F (isHomogeneous_of_mem d F) i := by
      rw [ProjSpace.restrictFun_restrictFun]; exact ProjSpace.restrictFun_refl _
    rw [← h2, ← h1]
    have hz : (((0 : ↥((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk))) :
        (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).cochain (ProjSpace.stdCoverPullback ιk) 0) (vertex ιk i)).val i
        = 0 := rfl
    rw [hz, map_zero]
  · intro h
    apply Subtype.ext
    funext s
    refine ProjSpace.twistObj.ext (funext fun i => ?_)
    rw [hΘ, h i, map_zero]
    rfl

end Theta

end TwistSectionsMaximalGrowth

theorem solution
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank k (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J m)))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)))
    (hvan : ∀ d : ℕ, m ≤ d → (∀ i : ℕ, Subsingleton
          ((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).HSucc (ProjSpace.stdCoverPullback ιk) i))) :
    ∀ d : ℕ, m ≤ d →
      (∀ c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk),
          ∃ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
            ∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
              (c s).val i =
                ProjSpace.restrictFun
                  (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                    ProjSpace.pullbackChart ιk i)
                  (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })))) := by
  classical
  intro d hd c hc

  rcases Nat.eq_zero_or_pos (Module.finrank k (piece J m)) with ha0 | hapos
  · exact ((AlgebraicGeometry.ProjSpace.subsingleton_HSucc_and_H0_exists_of_finrank_piece_eq_zero
      n m k J ha0 Zk ιk hZ) d hd).2 c hc

  have hpers := MvPolynomial.forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow n m hm k J hJ hmax
  obtain ⟨Q, hQ⟩ := Nat.exists_polynomial_forall_eval_eq_of_forall_eq_macaulayPow
    (fun e => Module.finrank k (piece J e)) m hm hpers
  have hpos : ∀ e, m ≤ e → 1 ≤ Module.finrank k (piece J e) := by
    intro e he
    induction e, he using Nat.le_induction with
    | base => exact hapos
    | succ e he ih => rw [hpers e he]; exact TwistSectionsMaximalGrowth.one_le_macaulayPow (hm.trans he) ih

  obtain ⟨P, -, hP⟩ :=
    AlgebraicGeometry.ProjSpace.exists_polynomial_finrank_H0_twist_eq_eval_of_vanishing ιk m hvan

  choose Θ hΘ using fun e => TwistSectionsMaximalGrowth.exists_theta ιk e

  have hker : ∀ e, m ≤ e → LinearMap.ker (Θ e) =
      Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k e).subtype (J.restrictScalars k) := by
    intro e he
    ext F
    rw [LinearMap.mem_ker, TwistSectionsMaximalGrowth.theta_eq_zero_iff (Θ e) (hΘ e) F, Submodule.mem_comap, Submodule.restrictScalars_mem]
    exact (hZ e he F.1 (TwistSectionsMaximalGrowth.isHomogeneous_of_mem e F)).symm
  have hrank : ∀ e, m ≤ e → Module.finrank k (LinearMap.range (Θ e)) = Module.finrank k (piece J e) := by
    intro e he
    exact ((Θ e).quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ (hker e he))).finrank_eq

  have htop_of : ∀ e, (∀ c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk e).H0 (ProjSpace.stdCoverPullback ιk),
        ∃ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous e),
          ∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
            (c s).val i =
              ProjSpace.restrictFun
                (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                  ProjSpace.pullbackChart ιk i)
                (TwistSectionsMaximalGrowth.chartVal ιk e F hF i)) → LinearMap.range (Θ e) = ⊤ := by
    intro e hsurj
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ -
    obtain ⟨F, hF, hform⟩ := hsurj y hy
    refine ⟨⟨F, (MvPolynomial.mem_homogeneousSubmodule e F).mpr hF⟩, Subtype.ext (funext fun s => ?_)⟩
    refine ProjSpace.twistObj.ext (funext fun i => ?_)
    rw [hΘ]
    exact (hform s i).symm

  obtain ⟨d₂, hd₂⟩ :=
    AlgebraicGeometry.ProjSpace.exists_forall_H0_twist_exists_isHomogeneous_forall_val_eq_of_isClosedImmersion ιk
  have hQP : Q = P := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => ((max m d₂ + j : ℕ) : ℚ))
      (fun a b h => by simpa using h) fun j => ?_
    have hm' : m ≤ max m d₂ + j := (le_max_left _ _).trans (Nat.le_add_right _ _)
    have hd' : d₂ ≤ max m d₂ + j := (le_max_right _ _).trans (Nat.le_add_right _ _)
    show Q.eval _ = P.eval _
    rw [← hQ _ hm', ← hP _ hm', ← hrank _ hm', htop_of _ (hd₂ _ hd'), finrank_top]

  have hfin : Module.finrank k (LinearMap.range (Θ d)) =
      Module.finrank k ↥((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk)) := by
    have h1 := hQ d hd
    rw [hQP, ← hP d hd] at h1
    rw [hrank d hd]
    exact_mod_cast h1
  haveI : Module.Finite k ↥((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk)) :=
    Module.finite_of_finrank_pos (by rw [← hfin, hrank d hd]; exact hpos d hd)
  have htop : LinearMap.range (Θ d) = ⊤ := Submodule.eq_top_of_finrank_eq hfin

  have hmem : (⟨c, hc⟩ : ↥((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk))) ∈
      LinearMap.range (Θ d) := htop ▸ Submodule.mem_top
  obtain ⟨F, hFc⟩ := hmem
  refine ⟨F.1, TwistSectionsMaximalGrowth.isHomogeneous_of_mem d F, fun s i => ?_⟩
  have := hΘ d F s i
  rw [hFc] at this
  exact this
end S_AlgebraicGeometry_ProjSpace_forall_H0_twist_exists_of_forall_subsingleton_HSucc_of_maximal_growth
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.forall_H0_twist_exists_of_forall_subsingleton_HSucc_of_maximal_growth
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank k (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J m)))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)))
    (hvan : ∀ d : ℕ, m ≤ d → (∀ i : ℕ, Subsingleton
          ((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).HSucc (ProjSpace.stdCoverPullback ιk) i))) :
    ∀ d : ℕ, m ≤ d →
      (∀ c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk),
          ∃ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
            ∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
              (c s).val i =
                ProjSpace.restrictFun
                  (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                    ProjSpace.pullbackChart ιk i)
                  (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_forall_H0_twist_exists_of_forall_subsingleton_HSucc_of_maximal_growth.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_maximal_growth
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

namespace RegularityOfMaximalGrowth

universe u

theorem res_top_mem_H0 {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) (g : F.obj ⊤) :
    (fun s : K.Idx 0 => F.res (le_top : K.inter s ≤ ⊤) g) ∈ F.H0 K := by
  rw [LinearMap.mem_ker]
  funext s
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two, Pi.zero_apply]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, F.res_res]
  exact add_neg_cancel _

theorem subsingleton_of_tower (T : ℕ → Type u) (m m₀ : ℕ)
    (hstep : ∀ d, m ≤ d → ∃ f : T d → T (d + 1), Function.Injective f)
    (hev : ∀ d, m₀ ≤ d → Subsingleton (T d)) :
    ∀ d, m ≤ d → Subsingleton (T d) := by
  have key : ∀ r d : ℕ, m ≤ d → m₀ ≤ d + r → Subsingleton (T d) := by
    intro r
    induction r with
    | zero => intro d _ h0; exact hev d (by omega)
    | succ r ih =>
      intro d hd h0
      obtain ⟨f, hf⟩ := hstep d hd
      haveI : Subsingleton (T (d + 1)) := ih (d + 1) (by omega) (by omega)
      exact hf.subsingleton
  intro d hd
  exact key m₀ d hd (by omega)

variable (n m : ℕ) (k : Type) [Field k]

theorem exists_H0_of_form (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d) :
    ∃ (c : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d)).cochain (ProjSpace.stdCoverPullback ιk) 0)
      (_ : c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d)).H0 (ProjSpace.stdCoverPullback ιk)),
      ∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
        (c s).val i =
          ProjSpace.restrictFun
            (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤ ProjSpace.pullbackChart ιk i)
            (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule (d) F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ (d), (MvPolynomial.mem_homogeneousSubmodule (d) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (d))⟩
                    den_mem := ⟨d, rfl⟩ }))) := by
  obtain ⟨θ, hθ, -⟩ :=
    AlgebraicGeometry.ProjSpace.exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq (k := k) (n := n) ιk d
  refine ⟨fun s => (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).res
      (le_top : (ProjSpace.stdCoverPullback ιk).inter s ≤ ⊤)
      (θ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩),
    res_top_mem_H0 _ _ _, fun s i => ?_⟩
  rw [ProjSpace.twist_res_val, hθ F hF i]
  exact ProjSpace.restrictFun_restrictFun _ _ _

theorem stepA (hm : 1 ≤ m) [Infinite k] :
    ∀ (a : ℕ) (J : Ideal (MvPolynomial (Fin (n + 1)) k))
      (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
      (hmax : Module.finrank k (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J m)))
      (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
      (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule (d) F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ (d), (MvPolynomial.mem_homogeneousSubmodule (d) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (d))⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0))),
      Module.finrank k (piece J m) = a →
      ∀ d : ℕ, m ≤ d → (∀ i : ℕ, Subsingleton ((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d)).HSucc (ProjSpace.stdCoverPullback ιk) i)) ∧ (∀ c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d)).H0 (ProjSpace.stdCoverPullback ιk),
          ∃ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous (d)),
            ∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
              (c s).val i =
                ProjSpace.restrictFun
                  (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                    ProjSpace.pullbackChart ιk i)
                  (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule (d) F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ (d), (MvPolynomial.mem_homogeneousSubmodule (d) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (d))⟩
                    den_mem := ⟨d, rfl⟩ })))) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a IH =>
  intro J hJ hmax Zk ιk _ hZ ha
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  ·
    subst h0
    exact AlgebraicGeometry.ProjSpace.subsingleton_HSucc_and_H0_exists_of_finrank_piece_eq_zero
      n m k J ha Zk ιk hZ

  obtain ⟨α, hnzd, hrest⟩ :=
    AlgebraicGeometry.ProjSpace.exists_linearForm_section_maximal_growth n m hm k J hJ hmax Zk ιk hZ

  obtain ⟨𝓘ℓ, h𝓘ℓ⟩ := AlgebraicGeometry.ProjSpace.exists_idealSheafData_ideal_basicOpen_eq_span n k
    (Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (α j) * MvPolynomial.X j)})
  let Z' : Scheme.{0} := (ιk.ker ⊔ 𝓘ℓ).subscheme
  let ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := (ιk.ker ⊔ 𝓘ℓ).subschemeι
  have hker : ι'.ker = ιk.ker ⊔ 𝓘ℓ := Scheme.IdealSheafData.ker_subschemeι _
  obtain ⟨hmax', hZ', hlt⟩ := hrest 𝓘ℓ h𝓘ℓ Z' ι' hker
  have hlt' : Module.finrank k (piece (Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (α j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}) m) < a :=
    ha ▸ hlt (ha.symm ▸ hpos)

  have IH' := IH _ hlt' _ ⟨_, fun p hp => hp.2, rfl⟩ hmax' Z' ι' hZ' rfl

  have hA : ∀ d : ℕ, m ≤ d → (∀ i : ℕ, Subsingleton ((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d)).HSucc (ProjSpace.stdCoverPullback ιk) i)) := by
    obtain ⟨m₀, hm₀⟩ := AlgebraicGeometry.ProjSpace.exists_forall_subsingleton_HSucc_twist ιk (ιk ≫ ProjSpace.π k n) rfl
    intro d hd i
    revert d hd
    refine subsingleton_of_tower (fun d => (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d)).HSucc (ProjSpace.stdCoverPullback ιk) i) m m₀ ?_ (fun d hd => hm₀ d hd i)
    intro d hd
    obtain ⟨F₃, S, e₀, e, hcompat⟩ :=
      AlgebraicGeometry.ProjSpace.exists_affSES_twist_succ_of_forall_mul_eq_zero_imp n k Zk ιk
        (∑ j : Fin (n + 1), MvPolynomial.C (α j) * MvPolynomial.X j)
        (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (α j) j)
        hnzd 𝓘ℓ h𝓘ℓ Z' ι' hker d
    have h₃ : ∀ j : ℕ, Subsingleton (F₃.HSucc (ProjSpace.stdCoverPullback ιk) j) := fun j =>
      (e j).toEquiv.subsingleton_congr.mpr ((IH' (d + 1) (by omega)).1 j)
    have hsurj : Function.Surjective (S.proj.H0Map (ProjSpace.stdCoverPullback ιk)) := by
      intro y
      obtain ⟨G, hG, hy⟩ := (IH' (d + 1) (by omega)).2 (e₀ y).1 (e₀ y).2
      obtain ⟨c, hc, hcG⟩ := exists_H0_of_form n k Zk ιk (d + 1) G hG
      refine ⟨⟨c, hc⟩, e₀.injective ?_⟩
      apply Subtype.ext
      funext s
      apply ProjSpace.twistObj.ext
      funext j
      rw [hcompat c hc G hG hcG s j, hy s j]
    exact ⟨S.inc.HSuccMap (ProjSpace.stdCoverPullback ιk) i,
      AlgebraicGeometry.OModulePresheaf.AffSES.injective_inc_HSuccMap_of_forall_subsingleton_HSucc_of_surjective_proj_H0Map
        S (ProjSpace.stdCoverPullback ιk) h₃ hsurj i⟩

  have hB := AlgebraicGeometry.ProjSpace.forall_H0_twist_exists_of_forall_subsingleton_HSucc_of_maximal_growth
    n m hm k J hJ hmax Zk ιk hZ hA
  exact fun d hd => ⟨hA d hd, hB d hd⟩

end RegularityOfMaximalGrowth

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor in

theorem solution
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k] [Infinite k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank k (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J m)))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0))) :
    ∀ d : ℕ, m ≤ d →
      (∀ i : ℕ, Subsingleton
          ((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).HSucc (ProjSpace.stdCoverPullback ιk) i)) ∧
      (∀ c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk),
          ∃ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
            ∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
              (c s).val i =
                ProjSpace.restrictFun
                  (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                    ProjSpace.pullbackChart ιk i)
                  (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })))) :=
  RegularityOfMaximalGrowth.stepA n m k hm _ J hJ hmax Zk ιk hZ rfl
end S_AlgebraicGeometry_ProjSpace_forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_maximal_growth
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app
attribute [-simp] PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_maximal_growth
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k] [Infinite k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank k (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J m)))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0))) :
    ∀ d : ℕ, m ≤ d →
      (∀ i : ℕ, Subsingleton
          ((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).HSucc (ProjSpace.stdCoverPullback ιk) i)) ∧
      (∀ c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk),
          ∃ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
            ∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
              (c s).val i =
                ProjSpace.restrictFun
                  (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                    ProjSpace.pullbackChart ιk i)
                  (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_maximal_growth.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_subsingleton_HSucc_twist_of_subsingleton_HSucc_twist_baseChange_field

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SubmoduleBaseChangeMembership

section LinAlg

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] {V : Type u} [AddCommGroup V] [Module k V]

theorem eq_zero_of_one_tmul_eq_zero (v : V) (h : (1 : K) ⊗ₜ[k] v = 0) : v = 0 := by
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K)
    (by rw [LinearMap.ker_eq_bot]; exact (algebraMap k K).injective)
  have h1 : TensorProduct.lid k V (TensorProduct.map ψ LinearMap.id ((1 : K) ⊗ₜ[k] v)) = v := by
    rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]
    have : ψ 1 = 1 := by
      have := LinearMap.congr_fun hψ (1 : k)
      simpa using this
    rw [this, one_smul]
  rw [← h1, h, map_zero, map_zero]

theorem mem_of_one_tmul_mem_baseChange (W : Submodule k V) (v : V)
    (h : (1 : K) ⊗ₜ[k] v ∈ W.baseChange K) : v ∈ W := by
  refine (Submodule.Quotient.mk_eq_zero W).mp (eq_zero_of_one_tmul_eq_zero (k := k) K (Submodule.Quotient.mk v) ?_)
  have key : ∀ x ∈ W.baseChange K, (W.mkQ.baseChange K) x = 0 := by
    intro x hx
    rw [Submodule.baseChange_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
        show (W.mkQ.baseChange K) ((1 : K) ⊗ₜ[k] w) = 0
        rw [LinearMap.baseChange_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, tmul_zero]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  have := key _ h
  rw [LinearMap.baseChange_tmul] at this
  exact this

end LinAlg

variable {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem range_baseChange_le (f : M →ₗ[R] N) :
    LinearMap.range (f.baseChange A) ≤ (LinearMap.range f).baseChange A := by
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul a m =>
      rw [LinearMap.baseChange_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem a (LinearMap.mem_range_self f m)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

end SubmoduleBaseChangeMembership

theorem solution
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsAffineHom ι]
    (K : Type u) [Field K] [Algebra k K] {Z' : Scheme.{u}}
    (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) [IsAffineHom ι']
    (e : Z' ⟶ Z)
    (hpb : IsPullback e (ι' ≫ ProjSpace.π K n) (ι ≫ ProjSpace.π k n) (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hcomp : e ≫ ι = ι' ≫ ProjSpace.map k K n) (d i : ℕ)
    (hK : Subsingleton ((ProjSpace.twist (ι' ≫ ProjSpace.π K n) ι' d).HSucc (ProjSpace.stdCoverPullback ι') i)) :
    Subsingleton ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).HSucc (ProjSpace.stdCoverPullback ι) i) := by
  classical
  obtain ⟨ε, hεd, -⟩ :=
    ProjSpace.exists_linearEquiv_baseChange_cochain_twist_of_isPullback ι K ι' e hpb hcomp d
  rw [Submodule.Quotient.subsingleton_iff] at hK ⊢
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  rw [LinearMap.mem_ker] at hz

  have hcomm : ∀ (j : ℕ) (t : K ⊗[k] (ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).cochain (ProjSpace.stdCoverPullback ι) j),
      ε (j + 1) (((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).d (ProjSpace.stdCoverPullback ι) j).baseChange K t) = (ProjSpace.twist (ι' ≫ ProjSpace.π K n) ι' d).d (ProjSpace.stdCoverPullback ι') j (ε j t) := by
    intro j t
    have := LinearMap.congr_fun (hεd j) t
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using this

  have hz' : (ProjSpace.twist (ι' ≫ ProjSpace.π K n) ι' d).d (ProjSpace.stdCoverPullback ι') (i + 1) (ε (i + 1) ((1 : K) ⊗ₜ[k] z)) = 0 := by
    rw [← hcomm, LinearMap.baseChange_tmul, hz, tmul_zero, map_zero]

  have hmem : (⟨ε (i + 1) ((1 : K) ⊗ₜ[k] z), LinearMap.mem_ker.mpr hz'⟩ : LinearMap.ker ((ProjSpace.twist (ι' ≫ ProjSpace.π K n) ι' d).d (ProjSpace.stdCoverPullback ι') (i + 1))) ∈
      (LinearMap.range ((ProjSpace.twist (ι' ≫ ProjSpace.π K n) ι' d).d (ProjSpace.stdCoverPullback ι') i)).comap (LinearMap.ker ((ProjSpace.twist (ι' ≫ ProjSpace.π K n) ι' d).d (ProjSpace.stdCoverPullback ι') (i + 1))).subtype := by
    rw [hK]; exact Submodule.mem_top
  rw [Submodule.mem_comap, LinearMap.mem_range] at hmem
  obtain ⟨w', hw'⟩ := hmem
  change (ProjSpace.twist (ι' ≫ ProjSpace.π K n) ι' d).d (ProjSpace.stdCoverPullback ι') i w' = ε (i + 1) ((1 : K) ⊗ₜ[k] z) at hw'
  obtain ⟨t, rfl⟩ := (ε i).surjective w'
  rw [← hcomm] at hw'
  have h1z : (1 : K) ⊗ₜ[k] z ∈ (LinearMap.range ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).d (ProjSpace.stdCoverPullback ι) i)).baseChange K := by
    rw [← (ε (i + 1)).injective hw']
    exact SubmoduleBaseChangeMembership.range_baseChange_le K ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).d (ProjSpace.stdCoverPullback ι) i) (LinearMap.mem_range_self _ t)
  have hzr : z ∈ LinearMap.range ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).d (ProjSpace.stdCoverPullback ι) i) := SubmoduleBaseChangeMembership.mem_of_one_tmul_mem_baseChange K _ z h1z
  exact Submodule.mem_comap.mpr hzr
end S_AlgebraicGeometry_ProjSpace_subsingleton_HSucc_twist_of_subsingleton_HSucc_twist_baseChange_field
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.subsingleton_HSucc_twist_of_subsingleton_HSucc_twist_baseChange_field
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsAffineHom ι]
    (K : Type u) [Field K] [Algebra k K] {Z' : Scheme.{u}}
    (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) [IsAffineHom ι']
    (e : Z' ⟶ Z)
    (hpb : IsPullback e (ι' ≫ ProjSpace.π K n) (ι ≫ ProjSpace.π k n) (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hcomp : e ≫ ι = ι' ≫ ProjSpace.map k K n) (d i : ℕ)
    (hK : Subsingleton ((ProjSpace.twist (ι' ≫ ProjSpace.π K n) ι' d).HSucc (ProjSpace.stdCoverPullback ι') i)) :
    Subsingleton ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).HSucc (ProjSpace.stdCoverPullback ι) i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_subsingleton_HSucc_twist_of_subsingleton_HSucc_twist_baseChange_field.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_point_hilbertFunctionOf
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app
attribute [-simp] PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RegCohAdapter

variable {n : ℕ}

theorem homogeneous_of_span {K : Type} [CommRing K] {e : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) :
    ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J := by
  obtain ⟨s, hs, rfl⟩ := hJ
  have hh : (Ideal.span s).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) := by
    apply Ideal.homogeneous_span
    intro x hx
    exact ⟨e, (mem_homogeneousSubmodule e x).mpr (hs x hx)⟩
  intro p hp i
  have := hh i hp
  rw [show ((DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) K) p i : MvPolynomial (Fin (n + 1)) K))
      = homogeneousComponent i p from decomposition.decompose'_apply p i] at this
  exact this

theorem finrank_piece_eq {K : Type} [Field K] {h : ℕ → ℕ} (p : Point K n h) (e : ℕ) :
    Module.finrank K (piece p.I e) = h e := by
  haveI := p.finite_piece e
  have h1 := p.rankAtStalk_piece e ⟨⊥, Ideal.isPrime_bot⟩
  rw [Module.rankAtStalk_eq_finrank_of_free] at h1
  exact h1

end RegCohAdapter

open RegCohAdapter in
theorem solution
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m → ∀ (k : Type) [Field k] (Zk : Scheme.{0})
      (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
      (q : Point k n (hilbertFunctionOf n P m)),
      (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ q.I ↔ ∀ i : Fin (n + 1),
          (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0)) →
      ∀ d : ℕ, m ≤ d →
        (∀ i : ℕ, Subsingleton
          ((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).HSucc (ProjSpace.stdCoverPullback ιk) i)) ∧
        (∀ c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk),
          ∃ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
            ∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
              (c s).val i =
                ProjSpace.restrictFun
                  (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                    ProjSpace.pullbackChart ιk i)
                  ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })))) := by
  classical
  obtain ⟨Dg, hDg⟩ := MvPolynomial.exists_forall_finrank_piece_succ_le_eval_and_exists_eq_eval n P hP
  obtain ⟨K₀, _, I₀, hI₀, d₁, hd₁⟩ := hP

  set H : ℕ → ℕ := fun e => Int.toNat ⌊P.eval (e : ℚ)⌋ with hH
  have hHcast : ∀ e : ℕ, d₁ ≤ e → ((H e : ℕ) : ℚ) = P.eval (e : ℚ) := by
    intro e he
    rw [hH]; dsimp only
    rw [← hd₁ e he, Int.floor_natCast, Int.toNat_natCast]

  have hMac : ∀ e, max Dg (max d₁ 1) ≤ e → H (e + 1) ≤ Nat.macaulayPow e (H e) := by
    intro e he
    have heg : Dg ≤ e := le_trans (le_max_left _ _) he
    have he1 : d₁ ≤ e := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) he
    have he2 : 1 ≤ e := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) he
    obtain ⟨K₂, _, J₂, hJ₂, hJm, hJm1⟩ := (hDg e heg).2
    have hhom := homogeneous_of_span J₂ hJ₂
    have hM := MvPolynomial.finrank_piece_succ_le_macaulayPow n e he2 K₂ J₂ hhom
    have h1 : Module.finrank K₂ (piece J₂ e) = H e := by
      exact_mod_cast (hJm.trans (hHcast e he1).symm)
    have h2 : Module.finrank K₂ (piece J₂ (e + 1)) = H (e + 1) := by
      have := hHcast (e + 1) (by omega)
      push_cast at this hJm1
      exact_mod_cast (hJm1.trans this.symm)
    rw [← h1, ← h2]; exact hM
  obtain ⟨D₁, hD₁⟩ := Nat.exists_forall_eq_macaulayPow_of_forall_le_macaulayPow H (max Dg (max d₁ 1)) (le_trans (le_max_right _ _) (le_max_right _ _)) hMac
  refine ⟨max D₁ (max Dg (max d₁ 1)), fun m hm k _ Zk ιk _ q hZ => ?_⟩
  have hmD₁ : D₁ ≤ m := le_trans (le_max_left _ _) hm
  have hmg : Dg ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm₁ : d₁ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hm
  have hm1 : 1 ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hm

  have hhH : ∀ e, m ≤ e → hilbertFunctionOf n P m e = H e := by
    intro e he; simp [hilbertFunctionOf, not_lt.mpr he, hH]
  have hcast : ∀ e : ℕ, m ≤ e → ((hilbertFunctionOf n P m e : ℕ) : ℚ) = P.eval (e : ℚ) := by
    intro e he; rw [hhH e he]; exact hHcast e (le_trans hm₁ he)

  have hgen : ∀ (K : Type) [Field K] (p : Point K n (hilbertFunctionOf n P m)),
      p.I = Ideal.span {f | f ∈ p.I ∧ f.IsHomogeneous m} := by
    intro K _ p
    refine AlgebraicGeometry.HilbertFunctor.Point.I_eq_span_of_forall_finrank_piece_succ_le n m (hilbertFunctionOf n P m) ?_ ?_ K p
    · intro d hd; simp [hilbertFunctionOf, hd]
    · intro e he K' _ J hJ hJe
      have he1 : m ≤ e + 1 := Nat.le_succ_of_le he
      have h1 := (hDg e (le_trans hmg he)).1 K' J hJ (by rw [hJe]; exact hcast e he)
      rw [show ((e : ℚ) + 1) = ((e + 1 : ℕ) : ℚ) by push_cast; ring, ← hcast (e + 1) he1] at h1
      exact_mod_cast h1
  have hmax : Nat.macaulayPow m (hilbertFunctionOf n P m m) = hilbertFunctionOf n P m (m + 1) := by
    rw [hhH m le_rfl, hhH (m + 1) (Nat.le_succ m)]; exact (hD₁ m hmD₁).symm

  have hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ f ∈ s, f.IsHomogeneous m) ∧ q.I = Ideal.span s :=
    ⟨{f | f ∈ q.I ∧ f.IsHomogeneous m}, fun f hf => hf.2, hgen k q⟩
  have hmaxk : Module.finrank k (piece q.I (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece q.I m)) := by
    rw [finrank_piece_eq, finrank_piece_eq, hmax]

  let K' : Type := AlgebraicClosure k
  obtain ⟨Zk', ιk', hcl, e, hpb, hcomp⟩ :=
    AlgebraicGeometry.ProjSpace.exists_isClosedImmersion_isPullback_comp_eq_map ιk K'
  haveI := hcl
  obtain ⟨-, hbc⟩ := AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map n k K' q.I q.homogeneous
  have hJ' : ∃ s : Set (MvPolynomial (Fin (n + 1)) K'), (∀ f ∈ s, f.IsHomogeneous m) ∧
      q.I.map (MvPolynomial.map (algebraMap k K')) = Ideal.span s := by
    obtain ⟨s, hs, hqs⟩ := hJ
    refine ⟨MvPolynomial.map (algebraMap k K') '' s, ?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩; exact (hs f hf).map _
    · rw [hqs, Ideal.map_span]
  have hfr : ∀ d : ℕ, Module.finrank K' (piece (q.I.map (MvPolynomial.map (algebraMap k K'))) d)
      = Module.finrank k (piece q.I d) := by
    intro d
    obtain ⟨ε, -⟩ := hbc d
    haveI := q.finite_piece d
    rw [← ε.finrank_eq, Module.finrank_baseChange]
  have hmax' : Module.finrank K' (piece (q.I.map (MvPolynomial.map (algebraMap k K'))) (m + 1))
      = Nat.macaulayPow m (Module.finrank K' (piece (q.I.map (MvPolynomial.map (algebraMap k K'))) m)) := by
    rw [hfr, hfr, hmaxk]
  have hZ' := AlgebraicGeometry.ProjSpace.mem_map_iff_forall_app_awayToSection_eq_zero_of_baseChange_field
    ιk K' ιk' e hpb hcomp m q.I q.homogeneous hZ
  have main' := AlgebraicGeometry.ProjSpace.forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_maximal_growth
    n m hm1 K' (q.I.map (MvPolynomial.map (algebraMap k K'))) hJ' hmax' Zk' ιk' hZ'
  intro d hd
  obtain ⟨ha', hb'⟩ := main' d hd
  exact ⟨fun i => AlgebraicGeometry.ProjSpace.subsingleton_HSucc_twist_of_subsingleton_HSucc_twist_baseChange_field
      ιk K' ιk' e hpb hcomp d i (ha' i),
    AlgebraicGeometry.ProjSpace.forall_H0_twist_exists_isHomogeneous_of_baseChange_field ιk K' ιk' e hpb hcomp d hb'⟩
end
end S_AlgebraicGeometry_HilbertFunctor_exists_forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_point_hilbertFunctionOf
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app
attribute [-simp] PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_point_hilbertFunctionOf
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m → ∀ (k : Type) [Field k] (Zk : Scheme.{0})
      (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
      (q : Point k n (hilbertFunctionOf n P m)),
      (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ q.I ↔ ∀ i : Fin (n + 1),
          (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0)) →
      ∀ d : ℕ, m ≤ d →
        (∀ i : ℕ, Subsingleton
          ((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).HSucc (ProjSpace.stdCoverPullback ιk) i)) ∧
        (∀ c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk),
          ∃ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
            ∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
              (c s).val i =
                ProjSpace.restrictFun
                  (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤
                    ProjSpace.pullbackChart ιk i)
                  ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_point_hilbertFunctionOf.solution
end
