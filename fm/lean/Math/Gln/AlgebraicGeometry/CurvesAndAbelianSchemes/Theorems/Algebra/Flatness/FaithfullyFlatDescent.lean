import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Algebra.DescentCofaces
section
namespace FermatProofs.S_Module_Invertible_of_invertible_tensorProduct_of_faithfullyFlat

set_option autoImplicit false

open TensorProduct

namespace InvertibleFaithfullyFlatDescent

section DualBaseChange

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  (M : Type*) [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

noncomputable def dualBC : S ⊗[R] Module.Dual R M →ₗ[S] Module.Dual S (S ⊗[R] M) :=
  (Module.Dual.baseChange S).liftBaseChange S

theorem dualBC_tmul (s : S) (f : Module.Dual R M) :
    dualBC S M (s ⊗ₜ f) = s • f.baseChange S :=
  LinearMap.liftBaseChange_tmul ..

variable {M} in

theorem dualBC_natural (u : M →ₗ[R] N) (z : S ⊗[R] Module.Dual R N) :
    dualBC S M (u.dualMap.lTensor S z) = (dualBC S N z) ∘ₗ u.baseChange S := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy, LinearMap.add_comp]
  | tmul s f =>
    simp only [LinearMap.lTensor_tmul, dualBC_tmul]
    apply TensorProduct.AlgebraTensorModule.ext
    intro a m
    simp [LinearMap.smul_comp]

theorem dualBC_bijective_of_free [Module.Free R M] [Module.Finite R M] :
    Function.Bijective (dualBC (R := R) S M) := by
  have ibc := TensorProduct.isBaseChange R M S
  have hd := ibc.dual
  have hsymm : ∀ (a : S) (m : M), ibc.equiv.symm (a ⊗ₜ m) = a ⊗ₜ m := fun a m =>
    (LinearEquiv.symm_apply_eq _).mpr (by
      rw [IsBaseChange.equiv_tmul, TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one])
  have heq : ⇑(dualBC (R := R) S M) = ⇑hd.equiv := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul s f =>
      rw [dualBC_tmul, IsBaseChange.equiv_tmul]
      congr 1
      apply TensorProduct.AlgebraTensorModule.ext
      intro a m
      rw [IsBaseChange.toDual_apply]
      simp [hsymm]
  rw [heq]
  exact hd.equiv.bijective

theorem dualBC_bijective_of_projective [Module.Projective R M] [Module.Finite R M] :
    Function.Bijective (dualBC (R := R) S M) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp

  have hF := dualBC_bijective_of_free (R := R) S (Fin n → R)
  have hps : ∀ m, p (s m) = m := fun m => LinearMap.congr_fun hs m
  constructor
  · intro x y hxy

    have h1 : dualBC S (Fin n → R) (p.dualMap.lTensor S x) = dualBC S (Fin n → R) (p.dualMap.lTensor S y) := by
      rw [dualBC_natural, dualBC_natural, hxy]
    have h2 := hF.1 h1
    have h3 : ∀ z : S ⊗[R] Module.Dual R M, s.dualMap.lTensor S (p.dualMap.lTensor S z) = z := by
      intro z
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.dualMap_comp_dualMap, hs,
        LinearMap.dualMap_id, LinearMap.lTensor_id, LinearMap.id_apply]
    rw [← h3 x, ← h3 y, h2]
  · intro φ

    obtain ⟨z, hz⟩ := hF.2 (φ ∘ₗ p.baseChange S)
    refine ⟨s.dualMap.lTensor S z, ?_⟩
    rw [dualBC_natural, hz, LinearMap.comp_assoc, ← LinearMap.baseChange_comp, hs,
      LinearMap.baseChange_id, LinearMap.comp_id]

end DualBaseChange

section Descent

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
  {M : Type*} [AddCommGroup M] [Module R M]

omit [Module.FaithfullyFlat R S] in

theorem bijective_of_lTensor_bijective [Module.FaithfullyFlat R S] {N P : Type*} [AddCommMonoid N]
    [Module R N] [AddCommMonoid P] [Module R P] (f : N →ₗ[R] P)
    (h : Function.Bijective (f.lTensor S)) : Function.Bijective f := by
  letI : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup P := Module.addCommMonoidToAddCommGroup R
  exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective R S f).mp h

theorem finitePresentation_of_faithfullyFlat [Module.FinitePresentation S (S ⊗[R] M)] :
    Module.FinitePresentation R M := by
  classical
  haveI : Module.Finite R M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  refine Module.finitePresentation_of_surjective f hf ?_
  let F := TensorProduct.AlgebraTensorModule.lTensor S S f
  have hFf : ⇑F = ⇑(f.lTensor S) := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => simp [F]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m => simp [F]
  have hF : Function.Surjective F := by
    rw [hFf]
    exact LinearMap.lTensor_surjective S hf
  have hK : (LinearMap.ker F).FG := Module.FinitePresentation.fg_ker F hF
  haveI : Module.Finite S (LinearMap.ker F) := Module.Finite.iff_fg.mpr hK
  haveI : Module.Finite S (S ⊗[R] LinearMap.ker f) :=
    Module.Finite.equiv (LinearMap.tensorKerEquiv S S f).symm
  haveI : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  exact Module.Finite.iff_fg.mp inferInstance

theorem projective_of_faithfullyFlat [Module.Finite S (S ⊗[R] M)]
    [Module.Projective S (S ⊗[R] M)] : Module.Projective R M := by
  haveI : Module.FinitePresentation S (S ⊗[R] M) :=
    Module.finitePresentation_of_projective S (S ⊗[R] M)
  haveI : Module.FinitePresentation R M := finitePresentation_of_faithfullyFlat S
  haveI : Module.Flat R M := Module.Flat.of_flat_tensorProduct R M S
  exact Module.Flat.projective_of_finitePresentation

theorem invertible_of_faithfullyFlat [Module.Invertible S (S ⊗[R] M)] :
    Module.Invertible R M := by
  haveI : Module.Projective R M := projective_of_faithfullyFlat S
  haveI : Module.Finite R M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  have hθ := dualBC_bijective_of_projective (R := R) S M
  let θ : S ⊗[R] Module.Dual R M ≃ₗ[S] Module.Dual S (S ⊗[R] M) := LinearEquiv.ofBijective _ hθ

  let e1 := TensorProduct.AlgebraTensorModule.distribBaseChange R S (Module.Dual R M) M
  let e2 := θ.rTensor (S ⊗[R] M)
  let e3 := (TensorProduct.AlgebraTensorModule.rid R S S).symm
  let E : S ⊗[R] (Module.Dual R M ⊗[R] M) →ₗ[S] S ⊗[R] R :=
    e3.toLinearMap ∘ₗ contractLeft S (S ⊗[R] M) ∘ₗ e2.toLinearMap ∘ₗ e1.toLinearMap
  have hc : Function.Bijective (contractLeft S (S ⊗[R] M)) := Module.Invertible.bijective
  have hE : Function.Bijective E :=
    e3.bijective.comp (hc.comp (e2.bijective.comp e1.bijective))

  let cR : Module.Dual R M ⊗[R] M →ₗ[R] R :=
    TensorProduct.lift (LinearMap.id : Module.Dual R M →ₗ[R] Module.Dual R M)
  have heq : ⇑(cR.lTensor S) = ⇑E := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul φ m =>
        simp only [E, e1, e2, e3, θ, cR, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.lTensor_tmul, TensorProduct.lift.tmul, LinearMap.id_apply]
        simp [-TensorProduct.tmul_smul, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
          dualBC_tmul, contractLeft_apply]

        rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  have key : Function.Bijective (cR.lTensor S) := by
    rw [heq]
    exact hE
  exact Module.Invertible.right (LinearEquiv.ofBijective cR (bijective_of_lTensor_bijective S cR key))

end Descent

end InvertibleFaithfullyFlatDescent

universe u v w

theorem solution
    {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    {M : Type w} [AddCommGroup M] [Module R M]
    [Module.Invertible S (TensorProduct R S M)] :
    Module.Invertible R M :=
  InvertibleFaithfullyFlatDescent.invertible_of_faithfullyFlat S
end S_Module_Invertible_of_invertible_tensorProduct_of_faithfullyFlat
end FermatProofs
end
section

universe u v w
theorem Module.Invertible.of_invertible_tensorProduct_of_faithfullyFlat
    {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    {M : Type w} [AddCommGroup M] [Module R M]
    [Module.Invertible S (TensorProduct R S M)] :
    Module.Invertible R M := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Invertible_of_invertible_tensorProduct_of_faithfullyFlat.solution
end
section
namespace FermatProofs.S_Module_FaithfullyFlat_exists_submodule_isBaseChange_of_cocycle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open TensorProduct CategoryTheory Algebra.DescentCofaces

universe u

namespace CocycleModuleDescent

section HelperE

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
  (M : ModuleCat.{u} R)

theorem inv_one_tmul_tmul (x : S) (m : M) :
    letI := f.toAlgebra; letI := g.toAlgebra; letI := (g.comp f).toAlgebra
    (ModuleCat.extendScalarsComp f g).inv.app M
      ((1 : T) ⊗ₜ[S] ((x ⊗ₜ[R] m : (ModuleCat.extendScalars f).obj M)) :
        (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) =
      ((g x) ⊗ₜ[R] m : (ModuleCat.extendScalars (g.comp f)).obj M) := by
  letI := f.toAlgebra; letI := g.toAlgebra; letI := (g.comp f).toAlgebra
  have hx : (x ⊗ₜ[R] m : (ModuleCat.extendScalars f).obj M) =
      x • ((1 : S) ⊗ₜ[R] m : (ModuleCat.extendScalars f).obj M) := by
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  have h1 : ((1 : T) ⊗ₜ[S] ((x ⊗ₜ[R] m : (ModuleCat.extendScalars f).obj M)) :
        (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) =
      (g x) • ((1 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m : (ModuleCat.extendScalars f).obj M) :
        (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) := by
    rw [hx, TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rfl
  rw [h1, map_smul]
  erw [← ModuleCat.extendScalarsComp_hom_app_one_tmul f g M m]
  change (g x) • (((ModuleCat.extendScalarsComp f g).hom.app M ≫ (ModuleCat.extendScalarsComp f g).inv.app M) _) = _
  rw [Iso.hom_inv_id_app]
  change (g x) • ((1 : T) ⊗ₜ[R] m : (ModuleCat.extendScalars (g.comp f)).obj M) = _
  rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]

theorem hom_one_tmul (m : M) :
    letI := f.toAlgebra; letI := g.toAlgebra; letI := (g.comp f).toAlgebra
    (ModuleCat.extendScalarsComp f g).hom.app M ((1 : T) ⊗ₜ[R] m : (ModuleCat.extendScalars (g.comp f)).obj M) =
      ((1 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m : (ModuleCat.extendScalars f).obj M) :
        (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) :=
  ModuleCat.extendScalarsComp_hom_app_one_tmul f g M m

theorem extendScalars_map_one_tmul {M₁ M₂ : ModuleCat.{u} S} (φ : M₁ ⟶ M₂) (e : M₁) :
    letI := g.toAlgebra
    (ModuleCat.extendScalars g).map φ ((1 : T) ⊗ₜ[S] e : (ModuleCat.extendScalars g).obj M₁) =
      ((1 : T) ⊗ₜ[S] φ e : (ModuleCat.extendScalars g).obj M₂) :=
  ModuleCat.ExtendScalars.map_tmul g φ 1 e

theorem extendScalarsComp_hom_tmul (s : T) (m : M) :
    letI := f.toAlgebra; letI := g.toAlgebra; letI := (g.comp f).toAlgebra
    (ModuleCat.extendScalarsComp f g).hom.app M ((s ⊗ₜ[R] m : (ModuleCat.extendScalars (g.comp f)).obj M)) =
      s • ((1 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m : (ModuleCat.extendScalars f).obj M) :
        (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) := by
  letI := f.toAlgebra; letI := g.toAlgebra; letI := (g.comp f).toAlgebra
  have hs : (s ⊗ₜ[R] m : (ModuleCat.extendScalars (g.comp f)).obj M) =
      s • ((1 : T) ⊗ₜ[R] m : (ModuleCat.extendScalars (g.comp f)).obj M) := by
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  rw [hs, map_smul]
  erw [ModuleCat.extendScalarsComp_hom_app_one_tmul f g M m]

theorem eqToHom_extendScalars_tmul {f f' : R →+* S} (h : f = f') (s : S) (m : M) :
    eqToHom (congrArg (fun f : R →+* S => (ModuleCat.extendScalars f).obj M) h)
      (s ⊗ₜ[R] m : (ModuleCat.extendScalars f).obj M) = (s ⊗ₜ[R] m : (ModuleCat.extendScalars f').obj M) := by
  subst h
  rfl

end HelperE

section Transport

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

noncomputable def transport (f : R →+* S) (g₁ g₂ : S →+* T) (h : g₁.comp f = g₂.comp f)
    (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars g₁).obj ((ModuleCat.extendScalars f).obj M) ⟶
      (ModuleCat.extendScalars g₂).obj ((ModuleCat.extendScalars f).obj M) :=
  (ModuleCat.extendScalarsComp f g₁).inv.app M ≫
    eqToHom (congrArg (fun φ : R →+* T => (ModuleCat.extendScalars φ).obj M) h) ≫
    (ModuleCat.extendScalarsComp f g₂).hom.app M

theorem transport_one_tmul_tmul (f : R →+* S) (g₁ g₂ : S →+* T) (h : g₁.comp f = g₂.comp f)
    (M : ModuleCat.{u} R) (x : S) (m : M) :
    transport f g₁ g₂ h M
      ((1 : T) ⊗ₜ[S] ((x ⊗ₜ[R] m : (ModuleCat.extendScalars f).obj M)) :
        (ModuleCat.extendScalars g₁).obj ((ModuleCat.extendScalars f).obj M)) =
      (g₁ x) • ((1 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m : (ModuleCat.extendScalars f).obj M) :
        (ModuleCat.extendScalars g₂).obj ((ModuleCat.extendScalars f).obj M)) := by
  change (ModuleCat.extendScalarsComp f g₂).hom.app M
    (eqToHom (congrArg (fun φ : R →+* T => (ModuleCat.extendScalars φ).obj M) h)
      ((ModuleCat.extendScalarsComp f g₁).inv.app M _)) = _
  rw [inv_one_tmul_tmul f g₁ M x m]
  rw [eqToHom_extendScalars_tmul (M := M) h (g₁ x) m]
  rw [extendScalarsComp_hom_tmul f g₂ M (g₁ x) m]

end Transport

section AutomorphicFormDictionary

open ChangeOfRings

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (N : Type u) [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

noncomputable abbrev Nc : ModuleCat.{u} B := ModuleCat.of B N

noncomputable abbrev X₁ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  ↑((ModuleCat.restrictScalars (i₁ A B).hom).obj (ModuleCat.of (R₂ A B) (R₂ A B)))
noncomputable abbrev X₂ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  ↑((ModuleCat.restrictScalars (i₂ A B).hom).obj (ModuleCat.of (R₂ A B) (R₂ A B)))
noncomputable abbrev E₁ := (ModuleCat.extendScalars (i₁ A B).hom).obj (Nc N)
noncomputable abbrev E₂ := (ModuleCat.extendScalars (i₂ A B).hom).obj (Nc N)

theorem X₁_smul_def (b : B) (x : B ⊗[A] B) :
    (b • (show X₁ A B from x) : X₁ A B) = (show X₁ A B from (b ⊗ₜ[A] (1 : B)) * x) := rfl
theorem X₂_smul_def (b : B) (x : B ⊗[A] B) :
    (b • (show X₂ A B from x) : X₂ A B) = (show X₂ A B from ((1 : B) ⊗ₜ[A] b) * x) := rfl

noncomputable def k₁ : B ⊗[A] B →ₗ[A] N →ₗ[A] N ⊗[A] B :=
  TensorProduct.lift (LinearMap.mk₂ A
    (fun (b₁ b₂ : B) => (TensorProduct.mk A N B).flip b₂ ∘ₗ DistribSMul.toLinearMap A N b₁)
    (fun _ _ _ => by ext; simp [add_smul])
    (fun _ _ _ => by ext; simp [smul_tmul'])
    (fun _ _ _ => by ext; simp)
    (fun _ _ _ => by ext; simp))

theorem k₁_tmul (b₁ b₂ : B) (n : N) : k₁ (A := A) N (b₁ ⊗ₜ b₂) n = (b₁ • n) ⊗ₜ b₂ := rfl

noncomputable def u₁ : X₁ A B ⊗[B] N →ₗ[B] N ⊗[A] B :=
  TensorProduct.lift (LinearMap.mk₂' B B (fun (x : X₁ A B) (n : N) => k₁ (A := A) N x n)
    (fun x y n => by
      exact congrArg (fun g : N →ₗ[A] N ⊗[A] B => g n) (map_add (k₁ (A := A) N) x y))
    (fun b x n => by
      change k₁ (A := A) N ((b ⊗ₜ[A] (1 : B)) * (show B ⊗[A] B from x)) n = b • k₁ (A := A) N x n
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy, smul_add]
      | tmul b₁ b₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, k₁_tmul, k₁_tmul, mul_smul,
          TensorProduct.smul_tmul'])
    (fun x n n' => by
      change k₁ (A := A) N x (n + n') = k₁ (A := A) N x n + k₁ (A := A) N x n'
      rw [map_add])
    (fun b x n => by
      change k₁ (A := A) N (show B ⊗[A] B from x) (b • n) = b • k₁ (A := A) N x n
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, smul_add]
      | tmul b₁ b₂ => rw [k₁_tmul, k₁_tmul, smul_comm, TensorProduct.smul_tmul']))

theorem u₁_tmul (b₁ b₂ : B) (n : N) :
    u₁ (A := A) N ((b₁ ⊗ₜ[A] b₂) ⊗ₜ[B, (i₁ A B).hom] n) = (b₁ • n) ⊗ₜ b₂ := by
  simp [u₁, k₁_tmul]

noncomputable def k₂ : B ⊗[A] B →ₗ[A] N →ₗ[A] N ⊗[A] B :=
  k₁ (A := A) N ∘ₗ (TensorProduct.comm A B B).toLinearMap

theorem k₂_tmul (b₁ b₂ : B) (n : N) : k₂ (A := A) N (b₁ ⊗ₜ b₂) n = (b₂ • n) ⊗ₜ b₁ := rfl

noncomputable def u₂ : X₂ A B ⊗[B] N →ₗ[B] N ⊗[A] B :=
  TensorProduct.lift (LinearMap.mk₂' B B (fun (x : X₂ A B) (n : N) => k₂ (A := A) N x n)
    (fun x y n => by
      exact congrArg (fun g : N →ₗ[A] N ⊗[A] B => g n) (map_add (k₂ (A := A) N) x y))
    (fun b x n => by
      change k₂ (A := A) N (((1 : B) ⊗ₜ[A] b) * (show B ⊗[A] B from x)) n = b • k₂ (A := A) N x n
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy, smul_add]
      | tmul b₁ b₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, k₂_tmul, k₂_tmul, mul_smul,
          TensorProduct.smul_tmul'])
    (fun x n n' => by
      change k₂ (A := A) N x (n + n') = k₂ (A := A) N x n + k₂ (A := A) N x n'
      rw [map_add])
    (fun b x n => by
      change k₂ (A := A) N (show B ⊗[A] B from x) (b • n) = b • k₂ (A := A) N x n
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, smul_add]
      | tmul b₁ b₂ => rw [k₂_tmul, k₂_tmul, smul_comm, TensorProduct.smul_tmul']))

theorem u₂_tmul (b₁ b₂ : B) (n : N) :
    u₂ (A := A) N ((b₁ ⊗ₜ[A] b₂) ⊗ₜ[B, (i₂ A B).hom] n) = (b₂ • n) ⊗ₜ b₁ := by
  simp [u₂, k₂_tmul]

noncomputable def v₂ : N ⊗[A] B →+ X₂ A B ⊗[B] N :=
  letI : Algebra B (B ⊗[A] B) := (i₂ A B).hom.toAlgebra
  TensorProduct.liftAddHom
    { toFun := fun n =>
        { toFun := fun b => ((b ⊗ₜ[A] (1 : B) : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N)
          map_zero' := by rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul]
          map_add' := fun b b' => by rw [TensorProduct.add_tmul, TensorProduct.add_tmul] }
      map_zero' := by ext b; exact TensorProduct.tmul_zero _ _
      map_add' := fun n n' => by ext b; exact TensorProduct.tmul_add _ n n' }
    (fun a n b => by
      change ((b ⊗ₜ[A] (1 : B) : B ⊗[A] B) ⊗ₜ[B] (a • n) : X₂ A B ⊗[B] N) =
        (((a • b) ⊗ₜ[A] (1 : B) : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N)
      rw [← IsScalarTower.algebraMap_smul B a n, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      change ((1 : B) ⊗ₜ[A] algebraMap A B a) * (b ⊗ₜ[A] (1 : B)) = (a • b) ⊗ₜ[A] (1 : B)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul'])

theorem v₂_tmul (n : N) (b : B) :
    letI : Algebra B (B ⊗[A] B) := (i₂ A B).hom.toAlgebra
    v₂ (A := A) N (n ⊗ₜ b) = (((b ⊗ₜ[A] (1 : B) : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N)) := rfl

theorem v₂_u₂ (e : X₂ A B ⊗[B] N) : v₂ (A := A) N (u₂ (A := A) N e) = e := by
  letI : Algebra B (B ⊗[A] B) := (i₂ A B).hom.toAlgebra
  induction e using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x n =>
    revert n
    refine TensorProduct.induction_on (motive := fun x : B ⊗[A] B => ∀ n : N,
      v₂ (A := A) N (u₂ (A := A) N (x ⊗ₜ[B] n : X₂ A B ⊗[B] N)) = (x ⊗ₜ[B] n : X₂ A B ⊗[B] N)) x ?_ ?_ ?_
    · intro n
      rw [show ((0 : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N) = 0 from TensorProduct.zero_tmul _ n]
      simp
    · intro b₁ b₂ n
      erw [u₂_tmul]
      rw [v₂_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      change ((1 : B) ⊗ₜ[A] b₂) * (b₁ ⊗ₜ[A] (1 : B)) = b₁ ⊗ₜ[A] b₂
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    · intro x y hx hy n
      rw [show ((x + y : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N) =
        (x ⊗ₜ[B] n : X₂ A B ⊗[B] N) + (y ⊗ₜ[B] n : X₂ A B ⊗[B] N) from TensorProduct.add_tmul _ _ n]
      simp only [map_add, hx, hy]

theorem u₂_injective : Function.Injective (u₂ (A := A) (B := B) N) :=
  Function.LeftInverse.injective (v₂_u₂ (A := A) N)

noncomputable abbrev X₃ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  ↑((ModuleCat.restrictScalars (i₂ A B ≫ c₂₃ A B).hom).obj (ModuleCat.of (R₃ A B) (R₃ A B)))
noncomputable abbrev F₃ := (ModuleCat.extendScalars (i₂ A B ≫ c₂₃ A B).hom).obj (Nc N)

theorem j₃_apply (b : B) : (i₂ A B ≫ c₂₃ A B).hom b = 1 ⊗ₜ (1 ⊗ₜ b) := rfl

noncomputable def act : B ⊗[A] N →ₗ[A] N :=
  TensorProduct.lift (LinearMap.mk₂ A (fun (b : B) (n : N) => b • n)
    (fun (b b' : B) (n : N) => add_smul b b' n) (fun (a : A) (b : B) (n : N) => smul_assoc a b n)
    (fun (b : B) (n n' : N) => smul_add b n n') (fun (a : A) (b : B) (n : N) => smul_comm b a n))

theorem act_tmul (b : B) (n : N) : act (A := A) N (b ⊗ₜ n) = b • n := rfl

noncomputable def K₃ : (B ⊗[A] (B ⊗[A] B)) ⊗[A] N →ₗ[A] N ⊗[A] (B ⊗[A] B) :=
  (act (A := A) N).rTensor (B ⊗[A] B) ∘ₗ
    (TensorProduct.comm A (B ⊗[A] B) (B ⊗[A] N)).toLinearMap ∘ₗ
    (TensorProduct.assoc A B B (B ⊗[A] N)).symm.toLinearMap ∘ₗ
    (TensorProduct.assoc A B B N).toLinearMap.lTensor B ∘ₗ
    (TensorProduct.assoc A B (B ⊗[A] B) N).toLinearMap

theorem K₃_tmul (b₁ b₂ b₃ : B) (n : N) :
    K₃ (A := A) N ((b₁ ⊗ₜ (b₂ ⊗ₜ b₃)) ⊗ₜ n) = (b₃ • n) ⊗ₜ (b₁ ⊗ₜ b₂) := by
  simp [K₃, act_tmul]

noncomputable def k₃ : B ⊗[A] (B ⊗[A] B) →ₗ[A] N →ₗ[A] N ⊗[A] (B ⊗[A] B) :=
  TensorProduct.curry (K₃ (A := A) N)

theorem k₃_tmul (b₁ b₂ b₃ : B) (n : N) :
    k₃ (A := A) N (b₁ ⊗ₜ (b₂ ⊗ₜ b₃)) n = (b₃ • n) ⊗ₜ (b₁ ⊗ₜ b₂) :=
  K₃_tmul (A := A) N b₁ b₂ b₃ n

noncomputable def u₃ : X₃ A B ⊗[B] N →ₗ[B] N ⊗[A] (B ⊗[A] B) :=
  TensorProduct.lift (LinearMap.mk₂' B B (fun (y : X₃ A B) (n : N) => k₃ (A := A) N y n)
    (fun x y n => by
      exact congrArg (fun g : N →ₗ[A] N ⊗[A] (B ⊗[A] B) => g n) (map_add (k₃ (A := A) N) x y))
    (fun b y n => by
      change k₃ (A := A) N (((1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] b)) * (show B ⊗[A] (B ⊗[A] B) from y)) n =
        b • k₃ (A := A) N y n
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy, smul_add]
      | tmul b₁ z =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [tmul_add, mul_add, map_add, LinearMap.add_apply, hx, hy, smul_add]
        | tmul b₂ b₃ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul,
            k₃_tmul, k₃_tmul, mul_smul, TensorProduct.smul_tmul'])
    (fun y n n' => by
      change k₃ (A := A) N y (n + n') = k₃ (A := A) N y n + k₃ (A := A) N y n'
      rw [map_add])
    (fun b y n => by
      change k₃ (A := A) N (show B ⊗[A] (B ⊗[A] B) from y) (b • n) = b • k₃ (A := A) N y n
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, smul_add]
      | tmul b₁ z =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [tmul_add, map_add, LinearMap.add_apply, hx, hy, smul_add]
        | tmul b₂ b₃ => rw [k₃_tmul, k₃_tmul, smul_comm, TensorProduct.smul_tmul']))

theorem u₃_tmul (b₁ b₂ b₃ : B) (n : N) :
    u₃ (A := A) N ((b₁ ⊗ₜ[A] (b₂ ⊗ₜ[A] b₃)) ⊗ₜ[B, (i₂ A B ≫ c₂₃ A B).hom] n) = (b₃ • n) ⊗ₜ (b₁ ⊗ₜ b₂) := by
  simp [u₃, k₃_tmul]

noncomputable abbrev Xc (c : R₂ A B ⟶ R₃ A B) :=
  ↑((ModuleCat.restrictScalars (i₂ A B ≫ c).hom).obj (ModuleCat.of (R₃ A B) (R₃ A B)))
noncomputable abbrev Fc (c : R₂ A B ⟶ R₃ A B) := (ModuleCat.extendScalars (i₂ A B ≫ c).hom).obj (Nc N)

noncomputable def push (c : R₂ A B ⟶ R₃ A B) : X₂ A B ⊗[B] N →ₗ[B] Xc c ⊗[B] N :=
  TensorProduct.lift (LinearMap.mk₂' B B
    (fun (x : X₂ A B) (n : N) => ((c.hom x : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n : Xc c ⊗[B] N))
    (fun (x y : X₂ A B) (n : N) => by
      dsimp only
      erw [map_add]
      exact TensorProduct.add_tmul _ _ _)
    (fun (b : B) (x : X₂ A B) (n : N) => by
      dsimp only
      rw [ModuleCat.restrictScalars.smul_def, smul_eq_mul, map_mul, TensorProduct.smul_tmul']
      rfl)
    (fun (x : X₂ A B) (n n' : N) => TensorProduct.tmul_add _ _ _)
    (fun (b : B) (x : X₂ A B) (n : N) => by
      dsimp only
      rw [TensorProduct.tmul_smul]))

theorem push_tmul (c : R₂ A B ⟶ R₃ A B) (x : B ⊗[A] B) (n : N) :
    push (A := A) N c (x ⊗ₜ[B] n : X₂ A B ⊗[B] N) =
      ((c.hom x : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n : Xc c ⊗[B] N) := by
  simp [push]

theorem inv_one_tmul (c : R₂ A B ⟶ R₃ A B) (e : E₂ (A := A) N) :
    letI := c.hom.toAlgebra
    (ModuleCat.extendScalarsComp (i₂ A B).hom c.hom).inv.app (Nc N)
      ((1 : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B ⊗[A] B] e :
        (ModuleCat.extendScalars c.hom).obj (E₂ (A := A) N)) = push (A := A) N c e := by
  letI := c.hom.toAlgebra
  induction e using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  | tmul x n =>
    rw [push_tmul]
    exact inv_one_tmul_tmul (i₂ A B).hom c.hom (Nc N) x n

theorem T_one_tmul (c : R₂ A B ⟶ R₃ A B) (φ' : E₁ (A := A) N ⟶ E₂ (A := A) N) (n : N) :
    T (Nc N) c φ' ((1 : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n :
        (ModuleCat.extendScalars (i₁ A B ≫ c).hom).obj (Nc N)) =
      push (A := A) N c (φ' ((1 : B ⊗[A] B) ⊗ₜ[B] n : E₁ (A := A) N)) := by
  letI := c.hom.toAlgebra
  change (ModuleCat.extendScalarsComp (i₂ A B).hom c.hom).inv.app (Nc N)
    ((ModuleCat.extendScalars c.hom).map φ'
      ((ModuleCat.extendScalarsComp (i₁ A B).hom c.hom).hom.app (Nc N) _)) = _
  erw [hom_one_tmul (i₁ A B).hom c.hom (Nc N) n]
  erw [extendScalars_map_one_tmul c.hom φ']
  exact inv_one_tmul (A := A) N c _

noncomputable def tensorInsertFst : B →ₗ[A] B ⊗[A] B := (TensorProduct.mk A B B).flip 1
noncomputable def tensorInsertSnd : B →ₗ[A] B ⊗[A] B := TensorProduct.mk A B B 1

theorem tensorInsertFst_apply (b : B) : tensorInsertFst (A := A) (B := B) b = b ⊗ₜ 1 := rfl
theorem tensorInsertSnd_apply (b : B) : tensorInsertSnd (A := A) (B := B) b = 1 ⊗ₜ b := rfl

noncomputable def σ : (N ⊗[A] B) ⊗[A] B ≃ₗ[A] N ⊗[A] (B ⊗[A] B) :=
  TensorProduct.assoc A N B B ≪≫ₗ LinearEquiv.lTensor N (TensorProduct.comm A B B)

theorem σ_tmul (m : N) (β' β : B) : σ (A := A) N ((m ⊗ₜ β') ⊗ₜ β) = m ⊗ₜ (β ⊗ₜ β') := rfl

theorem u₃_push₁₃ (e : E₂ (A := A) N) :
    u₃ (A := A) N (push (A := A) N (c₁₃ A B) e) = (tensorInsertFst (A := A) (B := B)).lTensor N (u₂ (A := A) N e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x n =>
    revert n
    refine TensorProduct.induction_on (motive := fun x : B ⊗[A] B => ∀ n : N,
      u₃ (A := A) N (push (A := A) N (c₁₃ A B) (x ⊗ₜ[B] n : X₂ A B ⊗[B] N)) =
        (tensorInsertFst (A := A) (B := B)).lTensor N (u₂ (A := A) N (x ⊗ₜ[B] n : X₂ A B ⊗[B] N))) x ?_ ?_ ?_
    · intro n
      rw [show ((0 : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N) = 0 from TensorProduct.zero_tmul _ n]
      simp
    · intro b₁ b₂ n
      rw [push_tmul, c₁₃_tmul]
      erw [u₃_tmul]
      try rfl
    · intro x y hx hy n
      rw [show ((x + y : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N) =
        (x ⊗ₜ[B] n : X₂ A B ⊗[B] N) + (y ⊗ₜ[B] n : X₂ A B ⊗[B] N) from TensorProduct.add_tmul _ _ n]
      simp only [map_add, hx, hy]

theorem u₃_push₂₃ (e : E₂ (A := A) N) :
    u₃ (A := A) N (push (A := A) N (c₂₃ A B) e) = (tensorInsertSnd (A := A) (B := B)).lTensor N (u₂ (A := A) N e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x n =>
    revert n
    refine TensorProduct.induction_on (motive := fun x : B ⊗[A] B => ∀ n : N,
      u₃ (A := A) N (push (A := A) N (c₂₃ A B) (x ⊗ₜ[B] n : X₂ A B ⊗[B] N)) =
        (tensorInsertSnd (A := A) (B := B)).lTensor N (u₂ (A := A) N (x ⊗ₜ[B] n : X₂ A B ⊗[B] N))) x ?_ ?_ ?_
    · intro n
      rw [show ((0 : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N) = 0 from TensorProduct.zero_tmul _ n]
      simp
    · intro b₁ b₂ n
      rw [push_tmul, c₂₃_tmul]
      erw [u₃_tmul]
      try rfl
    · intro x y hx hy n
      rw [show ((x + y : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N) =
        (x ⊗ₜ[B] n : X₂ A B ⊗[B] N) + (y ⊗ₜ[B] n : X₂ A B ⊗[B] N) from TensorProduct.add_tmul _ _ n]
      simp only [map_add, hx, hy]

theorem u₃_c₁₂_mul_tmul (x : B ⊗[A] B) (y : B ⊗[A] (B ⊗[A] B)) (n : N) :
    u₃ (A := A) N ((((c₁₂ A B).hom x) * y) ⊗ₜ[B] n : X₃ A B ⊗[B] N) =
      (LinearMap.mulLeft A x).lTensor N (u₃ (A := A) N (y ⊗ₜ[B] n : X₃ A B ⊗[B] N)) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, zero_mul, show ((0 : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n : X₃ A B ⊗[B] N) = 0 from
      TensorProduct.zero_tmul _ n, map_zero]
    simp
  | add x x' hx hx' =>
    rw [map_add, add_mul, show (((c₁₂ A B).hom x * y + (c₁₂ A B).hom x' * y : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n :
      X₃ A B ⊗[B] N) = (((c₁₂ A B).hom x * y) ⊗ₜ[B] n : X₃ A B ⊗[B] N) +
        (((c₁₂ A B).hom x' * y) ⊗ₜ[B] n : X₃ A B ⊗[B] N) from TensorProduct.add_tmul _ _ n,
      map_add, hx, hx']
    rw [show LinearMap.mulLeft A (x + x') = LinearMap.mulLeft A x + LinearMap.mulLeft A x' from by
      ext; simp [add_mul], LinearMap.lTensor_add, LinearMap.add_apply]
  | tmul a₁ a₂ =>
    revert n
    refine TensorProduct.induction_on (motive := fun y : B ⊗[A] (B ⊗[A] B) => ∀ n : N,
      u₃ (A := A) N ((((c₁₂ A B).hom (a₁ ⊗ₜ a₂)) * y) ⊗ₜ[B] n : X₃ A B ⊗[B] N) =
        (LinearMap.mulLeft A (a₁ ⊗ₜ[A] a₂)).lTensor N (u₃ (A := A) N (y ⊗ₜ[B] n : X₃ A B ⊗[B] N))) y
      ?_ ?_ ?_
    · intro n
      rw [mul_zero, show ((0 : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n : X₃ A B ⊗[B] N) = 0 from
        TensorProduct.zero_tmul _ n]
      simp
    · intro b₁ z n
      revert n
      refine TensorProduct.induction_on (motive := fun z : B ⊗[A] B => ∀ n : N,
        u₃ (A := A) N ((((c₁₂ A B).hom (a₁ ⊗ₜ a₂)) * (b₁ ⊗ₜ[A] z)) ⊗ₜ[B] n : X₃ A B ⊗[B] N) =
          (LinearMap.mulLeft A (a₁ ⊗ₜ[A] a₂)).lTensor N
            (u₃ (A := A) N ((b₁ ⊗ₜ[A] z) ⊗ₜ[B] n : X₃ A B ⊗[B] N))) z ?_ ?_ ?_
      · intro n
        rw [TensorProduct.tmul_zero, mul_zero, show ((0 : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n : X₃ A B ⊗[B] N) = 0
          from TensorProduct.zero_tmul _ n]
        simp
      · intro b₂ b₃ n
        rw [c₁₂_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        erw [u₃_tmul, u₃_tmul]
        rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul]
      · intro z z' hz hz' n
        rw [TensorProduct.tmul_add, mul_add,
          show ((((c₁₂ A B).hom (a₁ ⊗ₜ a₂)) * (b₁ ⊗ₜ[A] z) + ((c₁₂ A B).hom (a₁ ⊗ₜ a₂)) * (b₁ ⊗ₜ[A] z') :
              B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n : X₃ A B ⊗[B] N) =
            ((((c₁₂ A B).hom (a₁ ⊗ₜ a₂)) * (b₁ ⊗ₜ[A] z)) ⊗ₜ[B] n : X₃ A B ⊗[B] N) +
            ((((c₁₂ A B).hom (a₁ ⊗ₜ a₂)) * (b₁ ⊗ₜ[A] z')) ⊗ₜ[B] n : X₃ A B ⊗[B] N)
            from TensorProduct.add_tmul _ _ n,
          show (((b₁ ⊗ₜ[A] z + b₁ ⊗ₜ[A] z' : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n : X₃ A B ⊗[B] N)) =
            ((b₁ ⊗ₜ[A] z) ⊗ₜ[B] n : X₃ A B ⊗[B] N) + ((b₁ ⊗ₜ[A] z') ⊗ₜ[B] n : X₃ A B ⊗[B] N)
            from TensorProduct.add_tmul _ _ n]
        simp only [map_add, hz, hz']
    · intro y y' hy hy' n
      rw [mul_add, show ((((c₁₂ A B).hom (a₁ ⊗ₜ a₂)) * y + ((c₁₂ A B).hom (a₁ ⊗ₜ a₂)) * y' :
          B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n : X₃ A B ⊗[B] N) =
        ((((c₁₂ A B).hom (a₁ ⊗ₜ a₂)) * y) ⊗ₜ[B] n : X₃ A B ⊗[B] N) +
          ((((c₁₂ A B).hom (a₁ ⊗ₜ a₂)) * y') ⊗ₜ[B] n : X₃ A B ⊗[B] N) from TensorProduct.add_tmul _ _ n,
        show (((y + y' : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n : X₃ A B ⊗[B] N)) =
          (y ⊗ₜ[B] n : X₃ A B ⊗[B] N) + (y' ⊗ₜ[B] n : X₃ A B ⊗[B] N) from TensorProduct.add_tmul _ _ n]
      simp only [map_add, hy, hy']

theorem u₃_c₁₂_smul (x : B ⊗[A] B) (f : X₃ A B ⊗[B] N) :
    u₃ (A := A) N (((c₁₂ A B).hom x : B ⊗[A] (B ⊗[A] B)) • (f : F₃ (A := A) N)) =
      (LinearMap.mulLeft A x).lTensor N (u₃ (A := A) N f) := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f g hf hg => simp only [smul_add, map_add, hf, hg]
  | tmul y n =>
    have : (((c₁₂ A B).hom x : B ⊗[A] (B ⊗[A] B)) • ((y ⊗ₜ[B] n : X₃ A B ⊗[B] N) : F₃ (A := A) N)) =
        ((((c₁₂ A B).hom x) * (show B ⊗[A] (B ⊗[A] B) from y)) ⊗ₜ[B] n : X₃ A B ⊗[B] N) :=
      TensorProduct.smul_tmul' _ _ _
    rw [this]
    exact u₃_c₁₂_mul_tmul (A := A) N x y n

end AutomorphicFormDictionary

section Core

open ChangeOfRings

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (N : Type u) [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
  (φ' : E₁ (A := A) (B := B) N ⟶ E₂ (A := A) (B := B) N)

noncomputable def δ (n : N) : E₂ (A := A) (B := B) N := φ' ((1 : B ⊗[A] B) ⊗ₜ[B] n : E₁ (A := A) (B := B) N)

theorem δ_add (n n' : N) : δ N φ' (n + n') = δ N φ' n + δ N φ' n' := by
  simp only [δ]
  rw [show ((1 : B ⊗[A] B) ⊗ₜ[B] (n + n') : E₁ (A := A) (B := B) N) =
      ((1 : B ⊗[A] B) ⊗ₜ[B] n : E₁ (A := A) (B := B) N) + ((1 : B ⊗[A] B) ⊗ₜ[B] n' : E₁ (A := A) (B := B) N)
    from TensorProduct.tmul_add _ _ _, map_add]

omit [Module A N] [IsScalarTower A B N] in
theorem one_tmul_smul_E₁ (b : B) (n : N) :
    ((1 : B ⊗[A] B) ⊗ₜ[B] (b • n) : E₁ (A := A) (B := B) N) =
      ((i₁ A B).hom b) • ((1 : B ⊗[A] B) ⊗ₜ[B] n : E₁ (A := A) (B := B) N) := by
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  try rfl

omit [Module A N] [IsScalarTower A B N] in
theorem one_tmul_smul_E₂ (b : B) (n : N) :
    ((1 : B ⊗[A] B) ⊗ₜ[B] (b • n) : E₂ (A := A) (B := B) N) =
      ((i₂ A B).hom b) • ((1 : B ⊗[A] B) ⊗ₜ[B] n : E₂ (A := A) (B := B) N) := by
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  try rfl

theorem δ_smul (b : B) (n : N) : δ N φ' (b • n) = ((i₁ A B).hom b) • δ N φ' n := by
  simp only [δ]
  rw [one_tmul_smul_E₁, map_smul]

theorem u₂_i₁_smul (b : B) (e : E₂ (A := A) (B := B) N) :
    u₂ (A := A) N (((i₁ A B).hom b) • e) = (LinearMap.mulLeft A b).lTensor N (u₂ (A := A) N e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul x n =>
    revert n
    refine TensorProduct.induction_on (motive := fun x : B ⊗[A] B => ∀ n : N,
      u₂ (A := A) N (((i₁ A B).hom b) • ((x ⊗ₜ[B] n : X₂ A B ⊗[B] N) : E₂ (A := A) (B := B) N)) =
        (LinearMap.mulLeft A b).lTensor N (u₂ (A := A) N (x ⊗ₜ[B] n : X₂ A B ⊗[B] N))) x ?_ ?_ ?_
    · intro n
      rw [show ((0 : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N) = 0 from TensorProduct.zero_tmul _ n]
      simp
    · intro b₁ b₂ n
      rw [show (((i₁ A B).hom b) • (((b₁ ⊗ₜ[A] b₂) ⊗ₜ[B] n : X₂ A B ⊗[B] N) : E₂ (A := A) (B := B) N)) =
          ((((i₁ A B).hom b) * (b₁ ⊗ₜ[A] b₂)) ⊗ₜ[B] n : X₂ A B ⊗[B] N) from TensorProduct.smul_tmul' _ _ _,
        i₁_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      erw [u₂_tmul]
      try rfl
    · intro x y hx hy n
      rw [show ((x + y : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N) =
          (x ⊗ₜ[B] n : X₂ A B ⊗[B] N) + (y ⊗ₜ[B] n : X₂ A B ⊗[B] N) from TensorProduct.add_tmul _ _ n]
      simp only [smul_add, map_add, hx, hy]

theorem u₂_one_tmul (n : N) : u₂ (A := A) N ((1 : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N) = n ⊗ₜ 1 := by
  rw [Algebra.TensorProduct.one_def]
  erw [u₂_tmul]
  rw [one_smul]

theorem u₁_one_tmul (n : N) : u₁ (A := A) N ((1 : B ⊗[A] B) ⊗ₜ[B] n : X₁ A B ⊗[B] N) = n ⊗ₜ 1 := by
  rw [Algebra.TensorProduct.one_def]
  erw [u₁_tmul]
  rw [one_smul]

theorem lTensor_mulLeft_algebraMap (a : A) (z : N ⊗[A] B) :
    (LinearMap.mulLeft A (algebraMap A B a)).lTensor N z = a • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul m β => rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, ← Algebra.smul_def, TensorProduct.tmul_smul]

noncomputable def δ₂ : N →ₗ[A] N ⊗[A] B where
  toFun n := u₂ (A := A) N (δ N φ' n)
  map_add' n n' := by rw [δ_add, map_add]
  map_smul' a n := by
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul B a n, δ_smul, u₂_i₁_smul,
      lTensor_mulLeft_algebraMap]

theorem δ₂_apply (n : N) : δ₂ N φ' n = u₂ (A := A) N (δ N φ' n) := rfl

noncomputable def ι₂ : N →ₗ[A] N ⊗[A] B := (TensorProduct.mk A N B).flip 1

theorem ι₂_apply (n : N) : ι₂ (A := A) (B := B) N n = n ⊗ₜ 1 := rfl

noncomputable def Msub : Submodule A N where
  carrier := {n | δ N φ' n = ((1 : B ⊗[A] B) ⊗ₜ[B] n : E₂ (A := A) (B := B) N)}
  add_mem' {n n'} hn hn' := by
    change δ N φ' (n + n') = _
    rw [δ_add, hn, hn', ← TensorProduct.tmul_add]
  zero_mem' := by
    change δ N φ' 0 = _
    simp only [δ, TensorProduct.tmul_zero, map_zero]
  smul_mem' a n hn := by
    change δ N φ' (a • n) = ((1 : B ⊗[A] B) ⊗ₜ[B] (a • n) : E₂ (A := A) (B := B) N)
    rw [← IsScalarTower.algebraMap_smul B a n, δ_smul, hn, one_tmul_smul_E₂]
    congr 1
    exact congrArg (fun f : CommRingCat.of A ⟶ R₂ A B => f.hom a) (algebraMap_i₁_eq_i₂ A B)

theorem mem_descentSubmodule_iff (n : N) :
    n ∈ Msub N φ' ↔ φ' ((1 : B ⊗[A] B) ⊗ₜ[B] n : E₁ (A := A) (B := B) N) = ((1 : B ⊗[A] B) ⊗ₜ[B] n : E₂ (A := A) (B := B) N) :=
  Iff.rfl

theorem δ₂_of_mem {m : N} (hm : m ∈ Msub N φ') : δ₂ N φ' m = m ⊗ₜ 1 := by
  rw [δ₂_apply, show δ N φ' m = _ from hm, u₂_one_tmul]

theorem δ₂_smul_of_mem {m : N} (hm : m ∈ Msub N φ') (b : B) : δ₂ N φ' (b • m) = m ⊗ₜ b := by
  rw [δ₂_apply, δ_smul, show δ N φ' m = _ from hm, u₂_i₁_smul, u₂_one_tmul, LinearMap.lTensor_tmul,
    LinearMap.mulLeft_apply, mul_one]

theorem aux₁ (b₁ b₂ : B) (z : N ⊗[A] B) :
    (LinearMap.mulLeft A (b₁ ⊗ₜ[A] b₂) ∘ₗ tensorInsertSnd (A := A) (B := B)).lTensor N z =
      σ (A := A) N (((LinearMap.mulLeft A b₂).lTensor N z) ⊗ₜ b₁) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | tmul m β =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply, tensorInsertSnd_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, σ_tmul]

theorem aux₂ (z : N ⊗[A] B) :
    (tensorInsertFst (A := A) (B := B)).lTensor N z = σ (A := A) N ((ι₂ (A := A) (B := B) N).rTensor B z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m β => rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, tensorInsertFst_apply, ι₂_apply, σ_tmul]

theorem T_tmul (c : R₂ A B ⟶ R₃ A B) (y : B ⊗[A] (B ⊗[A] B)) (n : N) :
    T (Nc N) c φ' ((y ⊗ₜ[B] n : ↑((ModuleCat.restrictScalars (i₁ A B ≫ c).hom).obj
        (ModuleCat.of (R₃ A B) (R₃ A B))) ⊗[B] N) : (ModuleCat.extendScalars (i₁ A B ≫ c).hom).obj (Nc N)) =
      y • push (A := A) N c (φ' ((1 : B ⊗[A] B) ⊗ₜ[B] n : E₁ (A := A) (B := B) N)) := by
  rw [show ((y ⊗ₜ[B] n : ↑((ModuleCat.restrictScalars (i₁ A B ≫ c).hom).obj
        (ModuleCat.of (R₃ A B) (R₃ A B))) ⊗[B] N) : (ModuleCat.extendScalars (i₁ A B ≫ c).hom).obj (Nc N)) =
      y • ((1 : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n : (ModuleCat.extendScalars (i₁ A B ≫ c).hom).obj (Nc N)) from by
        rw [TensorProduct.smul_tmul']; exact congrArg (fun t => (t ⊗ₜ[B] n : ↑((ModuleCat.restrictScalars
          (i₁ A B ≫ c).hom).obj (ModuleCat.of (R₃ A B) (R₃ A B))) ⊗[B] N)) (mul_one y).symm,
    map_smul, T_one_tmul]

set_option maxHeartbeats 3200000 in

theorem u₃_T₂₃_push₁₂ (e : E₂ (A := A) (B := B) N) :
    u₃ (A := A) N (T (Nc N) (c₂₃ A B) φ' (push (A := A) N (c₁₂ A B) e)) =
      σ (A := A) N ((δ₂ N φ').rTensor B (u₂ (A := A) N e)) := by
  have hT0 : (T (Nc N) (c₂₃ A B) φ') (0 : Xc (A := A) (B := B) (c₁₂ A B) ⊗[B] N) = 0 := map_zero _
  induction e using TensorProduct.induction_on with
  | zero => rw [map_zero, hT0, map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x n =>
    revert n
    refine TensorProduct.induction_on (motive := fun x : B ⊗[A] B => ∀ n : N,
      u₃ (A := A) N (T (Nc N) (c₂₃ A B) φ' (push (A := A) N (c₁₂ A B) (x ⊗ₜ[B] n : X₂ A B ⊗[B] N))) =
        σ (A := A) N ((δ₂ N φ').rTensor B (u₂ (A := A) N (x ⊗ₜ[B] n : X₂ A B ⊗[B] N)))) x ?_ ?_ ?_
    · intro n
      rw [show ((0 : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N) = 0 from TensorProduct.zero_tmul _ n]
      rw [map_zero, hT0, map_zero, map_zero, map_zero, map_zero]
    · intro b₁ b₂ n
      rw [push_tmul]
      erw [T_tmul N φ' (c₂₃ A B) ((c₁₂ A B).hom (b₁ ⊗ₜ[A] b₂)) n]
      erw [u₃_c₁₂_smul (A := A) N (b₁ ⊗ₜ[A] b₂)]
      rw [u₃_push₂₃]
      erw [u₂_tmul]
      rw [LinearMap.rTensor_tmul, show δ₂ N φ' (b₂ • n) = (LinearMap.mulLeft A b₂).lTensor N (δ₂ N φ' n) from by
          rw [δ₂_apply, δ₂_apply, δ_smul, u₂_i₁_smul], ← aux₁, LinearMap.lTensor_comp, LinearMap.comp_apply]
      rfl
    · intro x y hx hy n
      rw [show ((x + y : B ⊗[A] B) ⊗ₜ[B] n : X₂ A B ⊗[B] N) =
          (x ⊗ₜ[B] n : X₂ A B ⊗[B] N) + (y ⊗ₜ[B] n : X₂ A B ⊗[B] N) from TensorProduct.add_tmul _ _ n]
      simp only [map_add, hx, hy]

theorem u₃_push₁₃' (e : E₂ (A := A) (B := B) N) :
    u₃ (A := A) N (push (A := A) N (c₁₃ A B) e) = σ (A := A) N ((ι₂ (A := A) (B := B) N).rTensor B (u₂ (A := A) N e)) := by
  rw [u₃_push₁₃, aux₂]

theorem coassoc (hcoc : T (Nc N) (c₁₂ A B) φ' ≫ T (Nc N) (c₂₃ A B) φ' = T (Nc N) (c₁₃ A B) φ') (n : N) :
    (δ₂ N φ').rTensor B (δ₂ N φ' n) = (ι₂ (A := A) (B := B) N).rTensor B (δ₂ N φ' n) := by
  apply (σ (A := A) (B := B) N).injective
  rw [δ₂_apply, ← u₃_T₂₃_push₁₂, ← u₃_push₁₃']
  unfold δ
  rw [← T_one_tmul N (c₁₂ A B) φ' n, ← T_one_tmul N (c₁₃ A B) φ' n]
  exact congrArg (fun f => u₃ (A := A) N
    (f ((1 : B ⊗[A] (B ⊗[A] B)) ⊗ₜ[B] n : (ModuleCat.extendScalars (i₁ A B ≫ c₁₂ A B).hom).obj (Nc N)))) hcoc

omit [Module B N] [IsScalarTower A B N] in

theorem tmul_one_injective [Module.FaithfullyFlat A B] :
    Function.Injective (fun n : N => n ⊗ₜ[A] (1 : B)) := by
  let g : N →ₗ[A] N ⊗[A] B := (TensorProduct.mk A N B).flip 1
  have hg : ⇑g = fun n : N => n ⊗ₜ[A] (1 : B) := rfl
  rw [← hg]
  let r : B ⊗[A] (N ⊗[A] B) →ₗ[A] B ⊗[A] N :=
    (LinearMap.mul' A B).rTensor N ∘ₗ (TensorProduct.assoc A B B N).symm.toLinearMap ∘ₗ
      (TensorProduct.comm A N B).toLinearMap.lTensor B
  have hr : ∀ z, r (g.lTensor B z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b n => simp [r, g]
  have hinj : Function.Injective (g.lTensor B) := Function.LeftInverse.injective hr
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective A B g).mp hinj

theorem lTensor_comm_comp (f : N →ₗ[A] N ⊗[A] B) (z : N ⊗[A] B) :
    ((TensorProduct.comm A N B).toLinearMap ∘ₗ f).lTensor B (TensorProduct.comm A N B z) =
      (TensorProduct.comm A N B).toLinearMap.lTensor B
        (TensorProduct.comm A (N ⊗[A] B) B (f.rTensor B z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m β => simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

noncomputable abbrev δt : N →ₗ[A] B ⊗[A] N := (TensorProduct.comm A N B).toLinearMap ∘ₗ δ₂ N φ'
noncomputable abbrev ιt : N →ₗ[A] B ⊗[A] N := (TensorProduct.comm A N B).toLinearMap ∘ₗ ι₂ (A := A) (B := B) N

theorem ιt_apply (n : N) : ιt (A := A) (B := B) N n = (1 : B) ⊗ₜ n := rfl

theorem descentSubmodule_eq_eqLocus : Msub N φ' = LinearMap.eqLocus (δt N φ') (ιt (A := A) (B := B) N) := by
  ext n
  rw [mem_descentSubmodule_iff, LinearMap.mem_eqLocus]
  change _ ↔ TensorProduct.comm A N B (u₂ (A := A) N (δ N φ' n)) =
    TensorProduct.comm A N B (ι₂ (A := A) (B := B) N n)
  rw [ι₂_apply, ← u₂_one_tmul]
  constructor
  · intro h; unfold δ; rw [h]
  · intro h; exact u₂_injective (A := A) N ((TensorProduct.comm A N B).injective h)

theorem lTensor_δt_δt (hcoc : T (Nc N) (c₁₂ A B) φ' ≫ T (Nc N) (c₂₃ A B) φ' = T (Nc N) (c₁₃ A B) φ') (n : N) :
    (δt N φ').lTensor B (δt N φ' n) = (ιt (A := A) (B := B) N).lTensor B (δt N φ' n) := by
  change (δt N φ').lTensor B (TensorProduct.comm A N B (δ₂ N φ' n)) =
    (ιt (A := A) (B := B) N).lTensor B (TensorProduct.comm A N B (δ₂ N φ' n))
  rw [lTensor_comm_comp, lTensor_comm_comp, coassoc N φ' hcoc n]

theorem δt_smul_of_mem {m : N} (hm : m ∈ Msub N φ') (b : B) : δt N φ' (b • m) = b ⊗ₜ m := by
  change TensorProduct.comm A N B (δ₂ N φ' (b • m)) = _
  rw [δ₂_smul_of_mem N φ' hm, TensorProduct.comm_tmul]

theorem δ_injective [Module.FaithfullyFlat A B] (hφ : Function.Injective φ') : Function.Injective (δ N φ') := by
  intro n n' h
  have h' := congrArg (u₁ (A := A) N) (hφ h)
  rw [u₁_one_tmul, u₁_one_tmul] at h'
  exact tmul_one_injective (A := A) (B := B) N h'

theorem δt_injective [Module.FaithfullyFlat A B] (hφ : Function.Injective φ') :
    Function.Injective (δt N φ') :=
  (TensorProduct.comm A N B).injective.comp ((u₂_injective (A := A) N).comp (δ_injective N φ' hφ))

theorem liftBaseChange_bijective [Module.FaithfullyFlat A B] (hφ : Function.Injective φ')
    (hcoc : T (Nc N) (c₁₂ A B) φ' ≫ T (Nc N) (c₂₃ A B) φ' = T (Nc N) (c₁₃ A B) φ') :
    Function.Bijective ((Msub N φ').subtype.liftBaseChange B) := by
  have hM := descentSubmodule_eq_eqLocus N φ'
  let M := Msub N φ'
  let θ : B ⊗[A] M →ₗ[B] N := M.subtype.liftBaseChange B
  let κ : B ⊗[A] M →ₗ[A] B ⊗[A] N := M.subtype.lTensor B
  have hδθ : ∀ y, δt N φ' (θ y) = κ y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      simp only [θ, κ, LinearMap.liftBaseChange_tmul, LinearMap.lTensor_tmul, Submodule.subtype_apply]
      exact δt_smul_of_mem N φ' m.2 b
  have hκ : Function.Injective κ :=
    Module.Flat.lTensor_preserves_injective_linearMap _ M.injective_subtype
  have hδ : Function.Injective (δt N φ') := δt_injective N φ' hφ
  change Function.Bijective θ
  constructor
  · intro y₁ y₂ h
    apply hκ
    rw [← hδθ, ← hδθ, h]
  · intro n
    have hmem : δt N φ' n ∈ LinearMap.eqLocus (TensorProduct.AlgebraTensorModule.lTensor A B (δt N φ'))
        (TensorProduct.AlgebraTensorModule.lTensor A B (ιt (A := A) (B := B) N)) := by
      change TensorProduct.AlgebraTensorModule.lTensor A B (δt N φ') (δt N φ' n) =
        TensorProduct.AlgebraTensorModule.lTensor A B (ιt (A := A) (B := B) N) (δt N φ' n)
      have := lTensor_δt_δt N φ' hcoc n
      convert this using 1 <;> rfl
    rw [Module.Flat.eqLocus_lTensor_eq, ← hM] at hmem
    obtain ⟨y, hy⟩ := hmem
    refine ⟨y, hδ ?_⟩
    rw [hδθ]
    convert hy using 1
    rfl

theorem isBaseChange_descentSubmodule [Module.FaithfullyFlat A B] (hφ : Function.Injective φ')
    (hcoc : T (Nc N) (c₁₂ A B) φ' ≫ T (Nc N) (c₂₃ A B) φ' = T (Nc N) (c₁₃ A B) φ') :
    IsBaseChange B (Msub N φ').subtype := by
  refine IsBaseChange.of_equiv
    (LinearEquiv.ofBijective _ (liftBaseChange_bijective N φ' hφ hcoc)) fun m => ?_
  change (Msub N φ').subtype.liftBaseChange B ((1 : B) ⊗ₜ[A] m) = (m : N)
  erw [LinearMap.liftBaseChange_tmul]
  simp

noncomputable abbrev XB (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  ↑((ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B))

noncomputable def baseExtensionIdentityEquiv (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : XB A B ≃ₗ[A] B where
  toFun x := (x : B)
  invFun b := b
  map_add' _ _ := rfl
  map_smul' a x := by
    change algebraMap A B a * (show B from x) = a • (show B from x)
    exact (Algebra.smul_def a (show B from x)).symm
  left_inv _ := rfl
  right_inv _ := rfl

variable (M : Submodule A N)

noncomputable abbrev EM := (ModuleCat.extendScalars (algebraMap A B)).obj (ModuleCat.of A M)

noncomputable def incl :
    ModuleCat.of A M ⟶ (ModuleCat.restrictScalars (algebraMap A B)).obj (Nc N) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (algebraMap A B)).obj (Nc N))
    { toFun := fun m => (m : N)
      map_add' := fun _ _ => rfl
      map_smul' := fun a m => by
        change ((a • m : M) : N) = (algebraMap A B a) • (m : N)
        rw [Submodule.coe_smul, algebraMap_smul] }

noncomputable def θh : EM (A := A) (B := B) N M ⟶ Nc N :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars (algebraMap A B) (incl N M)

theorem θh_tmul (b : B) (m : M) :
    θh N M ((b ⊗ₜ[A] m : EM (A := A) (B := B) N M)) = b • (m : N) := by
  first
  | rfl
  | (erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply]
     letI : Module A N := Module.compHom N (algebraMap A B)
     erw [TensorProduct.lift.tmul]
     rfl)

theorem θh_eq (z : EM (A := A) (B := B) N M) :
    θh N M z = M.subtype.liftBaseChange B (TensorProduct.congr (baseExtensionIdentityEquiv A B) (LinearEquiv.refl A M) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x m =>
    rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearMap.liftBaseChange_tmul]
    erw [θh_tmul]
    rfl

theorem θh_bijective [Module.FaithfullyFlat A B] (hφ : Function.Injective φ')
    (hcoc : T (Nc N) (c₁₂ A B) φ' ≫ T (Nc N) (c₂₃ A B) φ' = T (Nc N) (c₁₃ A B) φ') :
    Function.Bijective (θh (B := B) N (Msub N φ')) := by
  have h := (liftBaseChange_bijective N φ' hφ hcoc).comp
    (TensorProduct.congr (baseExtensionIdentityEquiv A B) (LinearEquiv.refl A (Msub (B := B) N φ')) :
      XB A B ⊗[A] (Msub (B := B) N φ') ≃ₗ[A] B ⊗[A] (Msub (B := B) N φ')).bijective
  have e : (θh (B := B) N (Msub N φ') : EM N (Msub N φ') → Nc N) =
      (Msub N φ').subtype.liftBaseChange B ∘
        (TensorProduct.congr (baseExtensionIdentityEquiv A B) (LinearEquiv.refl A (Msub (B := B) N φ')) :
          XB A B ⊗[A] (Msub (B := B) N φ') ≃ₗ[A] B ⊗[A] (Msub (B := B) N φ')) :=
    funext fun z => θh_eq (B := B) N (Msub N φ') z
  rw [e]
  exact h

theorem isIso_θh [Module.FaithfullyFlat A B] (hφ : Function.Injective φ')
    (hcoc : T (Nc N) (c₁₂ A B) φ' ≫ T (Nc N) (c₂₃ A B) φ' = T (Nc N) (c₁₃ A B) φ') :
    IsIso (θh (B := B) N (Msub N φ')) := by
  have : IsIso ((forget (ModuleCat.{u} B)).map (θh (B := B) N (Msub N φ'))) :=
    (isIso_iff_bijective _).mpr (θh_bijective N φ' hφ hcoc)
  exact isIso_of_reflects_iso _ (forget (ModuleCat.{u} B))

theorem canonical_eq_transport (P : ModuleCat.{u} A) :
    canonical A B P =
      transport (algebraMap A B) (i₁ A B).hom (i₂ A B).hom (i₁_comp_algebraMap_eq A B) P :=
  rfl

theorem extendScalars_map_comp_descentDatum_apply (x : B) (m : M) :
    ((ModuleCat.extendScalars (i₁ A B).hom).map (θh N M) ≫ φ')
        ((1 : B ⊗[A] B) ⊗ₜ[B] ((x ⊗ₜ[A] m : EM (A := A) (B := B) N M)) :
          (ModuleCat.extendScalars (i₁ A B).hom).obj (EM (A := A) (B := B) N M)) =
      ((i₁ A B).hom x) • δ N φ' m := by
  rw [ModuleCat.comp_apply]
  erw [ModuleCat.ExtendScalars.map_tmul]
  rw [θh_tmul]
  exact δ_smul N φ' x m

theorem canonical_comp_extendScalars_map_apply (x : B) (m : M) :
    (canonical A B (ModuleCat.of A M) ≫ (ModuleCat.extendScalars (i₂ A B).hom).map (θh N M))
        ((1 : B ⊗[A] B) ⊗ₜ[B] ((x ⊗ₜ[A] m : EM (A := A) (B := B) N M)) :
          (ModuleCat.extendScalars (i₁ A B).hom).obj (EM (A := A) (B := B) N M)) =
      ((i₁ A B).hom x) • ((1 : B ⊗[A] B) ⊗ₜ[B] (m : N) : E₂ (A := A) (B := B) N) := by

  rw [ModuleCat.comp_apply, canonical_eq_transport]
  refine (congrArg (fun z => ((ModuleCat.extendScalars (i₂ A B).hom).map (θh N M)) z)
    (transport_one_tmul_tmul (algebraMap A B) (i₁ A B).hom (i₂ A B).hom
      (i₁_comp_algebraMap_eq A B) (ModuleCat.of A M) x m)).trans ?_
  rw [map_smul]
  erw [ModuleCat.ExtendScalars.map_tmul]
  erw [θh_tmul]
  rw [one_smul]

theorem square (hM : ∀ m ∈ M, δ N φ' m = ((1 : B ⊗[A] B) ⊗ₜ[B] m : E₂ (A := A) (B := B) N)) :
    (ModuleCat.extendScalars (i₁ A B).hom).map (θh N M) ≫ φ' =
      canonical A B (ModuleCat.of A M) ≫ (ModuleCat.extendScalars (i₂ A B).hom).map (θh N M) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro e
  induction e using TensorProduct.induction_on with
  | zero =>
    rw [show ((1 : B ⊗[A] B) ⊗ₜ[B] (0 : EM (A := A) (B := B) N M) :
        (ModuleCat.extendScalars (i₁ A B).hom).obj (EM (A := A) (B := B) N M)) = 0 from
      TensorProduct.tmul_zero _ _, map_zero, map_zero]
  | add x y hx hy =>
    rw [show ((1 : B ⊗[A] B) ⊗ₜ[B] (x + y : EM (A := A) (B := B) N M) :
        (ModuleCat.extendScalars (i₁ A B).hom).obj (EM (A := A) (B := B) N M)) =
        ((1 : B ⊗[A] B) ⊗ₜ[B] x : (ModuleCat.extendScalars (i₁ A B).hom).obj (EM (A := A) (B := B) N M)) +
        ((1 : B ⊗[A] B) ⊗ₜ[B] y : (ModuleCat.extendScalars (i₁ A B).hom).obj (EM (A := A) (B := B) N M)) from
      TensorProduct.tmul_add _ _ _, map_add, map_add, hx, hy]
  | tmul x m =>
    erw [extendScalars_map_comp_descentDatum_apply N φ' M x m, canonical_comp_extendScalars_map_apply (B := B) N M x m]
    rw [hM m m.2]

end Core

end CocycleModuleDescent

open CocycleModuleDescent in
theorem solution
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (N : Type u) [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
    (φ' : (ModuleCat.extendScalars (i₁ A B).hom).obj (ModuleCat.of B N) ≅
      (ModuleCat.extendScalars (i₂ A B).hom).obj (ModuleCat.of B N))
    (hcocycle : Cocycle (ModuleCat.of B N) φ'.hom) :
    ∃ M : Submodule A N,
      (∀ n : N, n ∈ M ↔
        φ'.hom (((1 : B ⊗[A] B) ⊗ₜ[B] n : (ModuleCat.extendScalars (i₁ A B).hom).obj (ModuleCat.of B N))) =
          ((1 : B ⊗[A] B) ⊗ₜ[B] n : (ModuleCat.extendScalars (i₂ A B).hom).obj (ModuleCat.of B N))) ∧
      IsBaseChange B M.subtype ∧
      (∃ θ : (ModuleCat.extendScalars (algebraMap A B)).obj (ModuleCat.of A M) ≅ ModuleCat.of B N,
        (∀ (b : B) (m : M),
          θ.hom ((b ⊗ₜ[A] m : (ModuleCat.extendScalars (algebraMap A B)).obj (ModuleCat.of A M))) = b • (m : N)) ∧
        (ModuleCat.extendScalars (i₁ A B).hom).map θ.hom ≫ φ'.hom =
          canonical A B (ModuleCat.of A M) ≫ (ModuleCat.extendScalars (i₂ A B).hom).map θ.hom) ∧
      (Module.Invertible B N → Module.Invertible A M) := by
  have hφ : Function.Injective φ'.hom := by
    intro x y h
    have := congrArg φ'.inv h
    simpa using this
  haveI := isIso_θh N φ'.hom hφ hcocycle
  refine ⟨Msub N φ'.hom, mem_descentSubmodule_iff N φ'.hom, isBaseChange_descentSubmodule N φ'.hom hφ hcocycle,
    ⟨asIso (θh (B := B) N (Msub N φ'.hom)), fun b m => θh_tmul N (Msub N φ'.hom) b m,
      square N φ'.hom (Msub N φ'.hom) fun m hm => hm⟩, fun _ => ?_⟩
  haveI : Module.Invertible B (B ⊗[A] (Msub N φ'.hom)) :=
    Module.Invertible.congr (isBaseChange_descentSubmodule N φ'.hom hφ hcocycle).equiv.symm
  exact Module.Invertible.of_invertible_tensorProduct_of_faithfullyFlat (R := A) B (M := Msub N φ'.hom)
end S_Module_FaithfullyFlat_exists_submodule_isBaseChange_of_cocycle
end FermatProofs
end
section

universe u

open TensorProduct CategoryTheory Algebra.DescentCofaces
theorem Module.FaithfullyFlat.exists_submodule_isBaseChange_of_cocycle
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (N : Type u) [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
    (φ' : (ModuleCat.extendScalars (i₁ A B).hom).obj (ModuleCat.of B N) ≅
      (ModuleCat.extendScalars (i₂ A B).hom).obj (ModuleCat.of B N))
    (hcocycle : Cocycle (ModuleCat.of B N) φ'.hom) :
    ∃ M : Submodule A N,
      (∀ n : N, n ∈ M ↔
        φ'.hom (((1 : B ⊗[A] B) ⊗ₜ[B] n : (ModuleCat.extendScalars (i₁ A B).hom).obj (ModuleCat.of B N))) =
          ((1 : B ⊗[A] B) ⊗ₜ[B] n : (ModuleCat.extendScalars (i₂ A B).hom).obj (ModuleCat.of B N))) ∧
      IsBaseChange B M.subtype ∧
      (∃ θ : (ModuleCat.extendScalars (algebraMap A B)).obj (ModuleCat.of A M) ≅ ModuleCat.of B N,
        (∀ (b : B) (m : M),
          θ.hom ((b ⊗ₜ[A] m : (ModuleCat.extendScalars (algebraMap A B)).obj (ModuleCat.of A M))) = b • (m : N)) ∧
        (ModuleCat.extendScalars (i₁ A B).hom).map θ.hom ≫ φ'.hom =
          canonical A B (ModuleCat.of A M) ≫ (ModuleCat.extendScalars (i₂ A B).hom).map θ.hom) ∧
      (Module.Invertible B N → Module.Invertible A M) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_FaithfullyFlat_exists_submodule_isBaseChange_of_cocycle.solution
end
