import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.BottomDegreeCharacterisation

section
variable {T A0 B0 : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup A0] [Module ℂ A0] [AddCommGroup B0] [Module ℂ B0]

theorem dualTensorHom_lTensor_apply (G : A0 →ₗ[ℂ] B0) (ξ : Module.Dual ℂ T ⊗[ℂ] A0) (t : T) :
    dualTensorHom ℂ T B0 (LinearMap.lTensor (Module.Dual ℂ T) G ξ) t = G (dualTensorHom ℂ T A0 ξ t) := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | tmul f n => simp [dualTensorHom_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem dualTensorHom_map_transpose (P : T →ₗ[ℂ] T) (G : A0 →ₗ[ℂ] B0) (ξ : Module.Dual ℂ T ⊗[ℂ] A0) (t : T) :
    dualTensorHom ℂ T B0 (TensorProduct.map (Module.Dual.transpose (R := ℂ) P) G ξ) t =
      G (dualTensorHom ℂ T A0 ξ (P t)) := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | tmul f n => simp [dualTensorHom_apply, Module.Dual.transpose_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem dualTensorHom_ext [FiniteDimensional ℂ T] (ξ ξ' : Module.Dual ℂ T ⊗[ℂ] A0)
    (h : ∀ t, dualTensorHom ℂ T A0 ξ t = dualTensorHom ℂ T A0 ξ' t) : ξ = ξ' :=
  (dualTensorHomEquiv ℂ T A0).injective (LinearMap.ext h)
end

variable {T A1 A0 F : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  [AddCommGroup A1] [Module ℂ A1] [AddCommGroup A0] [Module ℂ A0] [AddCommGroup F] [Module ℂ F]

def Spec (W0 : Submodule ℂ A0) (r0 : A0 →ₗ[ℂ] F) (y : T →ₗ[ℂ] F) (ξ : Module.Dual ℂ T ⊗[ℂ] A0) : Prop :=
  ∀ t, dualTensorHom ℂ T A0 ξ t ∈ W0 ∧ r0 (dualTensorHom ℂ T A0 ξ t) = y t

theorem spec_uniq (W0 : Submodule ℂ A0) (r0 : A0 →ₗ[ℂ] F) (inj0 : ∀ x ∈ W0, r0 x = 0 → x = 0)
    (y : T →ₗ[ℂ] F) (ξ ξ' : Module.Dual ℂ T ⊗[ℂ] A0) (h : Spec W0 r0 y ξ) (h' : Spec W0 r0 y ξ') : ξ = ξ' := by
  refine dualTensorHom_ext ξ ξ' fun t => ?_
  have := inj0 _ (W0.sub_mem (h t).1 (h' t).1) (by rw [map_sub, (h t).2, (h' t).2, sub_self])
  exact sub_eq_zero.mp this

theorem exists_kappa (W1 : Submodule ℂ A1) (W0 : Submodule ℂ A0) (r0 : A0 →ₗ[ℂ] F) (r1 : A1 →ₗ[ℂ] T →ₗ[ℂ] F)
    (inj0 : ∀ x ∈ W0, r0 x = 0 → x = 0) (surj : ∀ x ∈ W1, ∀ t, ∃ y ∈ W0, r0 y = r1 x t) :
    ∃ κ : A1 →ₗ[ℂ] Module.Dual ℂ T ⊗[ℂ] A0, ∀ x ∈ W1, Spec W0 r0 (r1 x) (κ x) := by
  let f0 : W0 →ₗ[ℂ] F := r0.comp W0.subtype
  have hf0 : Function.Injective f0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact Subtype.ext (inj0 y y.2 hy)
  let R := LinearMap.range f0
  let e0 : W0 ≃ₗ[ℂ] R := LinearEquiv.ofInjective f0 hf0
  have he0 : ∀ z : R, f0 (e0.symm z) = z := fun z => by
    have h1 : ((e0 (e0.symm z) : R) : F) = f0 (e0.symm z) := LinearEquiv.ofInjective_apply f0 (e0.symm z)
    rw [← h1, e0.apply_symm_apply]
  let Ψ : W1 →ₗ[ℂ] T →ₗ[ℂ] R :=
    { toFun := fun x => LinearMap.codRestrict R (r1 x) (fun t => by
        obtain ⟨y, hy, hr⟩ := surj x x.2 t
        exact ⟨⟨y, hy⟩, hr⟩)
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  let Ψ' : W1 →ₗ[ℂ] T →ₗ[ℂ] A0 := (LinearMap.llcomp ℂ T R A0 (W0.subtype ∘ₗ e0.symm.toLinearMap)) ∘ₗ Ψ
  let κ0 : W1 →ₗ[ℂ] Module.Dual ℂ T ⊗[ℂ] A0 := (dualTensorHomEquiv ℂ T A0).symm.toLinearMap ∘ₗ Ψ'
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective W1.subtype W1.ker_subtype
  refine ⟨κ0 ∘ₗ p, fun x hx t => ?_⟩
  have hpx : p x = ⟨x, hx⟩ := congrArg (fun f => f ⟨x, hx⟩) hp
  have hd : dualTensorHom ℂ T A0 ((κ0 ∘ₗ p) x) = Ψ' ⟨x, hx⟩ := by
    simp only [LinearMap.comp_apply, hpx, κ0]
    exact (dualTensorHomEquiv ℂ T A0).apply_symm_apply (Ψ' ⟨x, hx⟩)
  rw [hd]
  refine ⟨(e0.symm (Ψ ⟨x, hx⟩ t)).2, ?_⟩
  have := he0 (Ψ ⟨x, hx⟩ t)
  simpa [Ψ', f0, Ψ] using this

theorem spec_range (W0 : Submodule ℂ A0) (r0 : A0 →ₗ[ℂ] F) (y : T →ₗ[ℂ] F) (ξ : Module.Dual ℂ T ⊗[ℂ] A0)
    (h : Spec W0 r0 y ξ) : ξ ∈ LinearMap.range (LinearMap.lTensor (Module.Dual ℂ T) W0.subtype) := by
  let φ : T →ₗ[ℂ] W0 := LinearMap.codRestrict W0 (dualTensorHom ℂ T A0 ξ) (fun t => (h t).1)
  refine ⟨(dualTensorHomEquiv ℂ T W0).symm φ, dualTensorHom_ext _ _ fun t => ?_⟩
  rw [dualTensorHom_lTensor_apply]
  have : dualTensorHom ℂ T W0 ((dualTensorHomEquiv ℂ T W0).symm φ) = φ :=
    (dualTensorHomEquiv ℂ T W0).apply_symm_apply φ
  rw [this]; rfl

theorem spec_injOn (W1 : Submodule ℂ A1) (W0 : Submodule ℂ A0) (r0 : A0 →ₗ[ℂ] F) (r1 : A1 →ₗ[ℂ] T →ₗ[ℂ] F)
    (inj1 : ∀ x ∈ W1, r1 x = 0 → x = 0) (κ : A1 →ₗ[ℂ] Module.Dual ℂ T ⊗[ℂ] A0)
    (hκ : ∀ x ∈ W1, Spec W0 r0 (r1 x) (κ x)) : Set.InjOn κ W1 := by
  intro x hx x' hx' he
  have h1 : r1 (x - x') = 0 := by
    ext t
    rw [map_sub, LinearMap.sub_apply, ← (hκ x hx t).2, ← (hκ x' hx' t).2, he, sub_self, LinearMap.zero_apply]
  exact sub_eq_zero.mp (inj1 _ (W1.sub_mem hx hx') h1)

theorem spec_lTensor (W0 : Submodule ℂ A0) (r0 : A0 →ₗ[ℂ] F) (y y' : T →ₗ[ℂ] F) (ξ : Module.Dual ℂ T ⊗[ℂ] A0)
    (G : A0 →ₗ[ℂ] A0) (hG : ∀ z ∈ W0, ∀ t, r0 z = y t → G z ∈ W0 ∧ r0 (G z) = y' t)
    (h : Spec W0 r0 y ξ) : Spec W0 r0 y' (LinearMap.lTensor (Module.Dual ℂ T) G ξ) := fun t => by
  rw [dualTensorHom_lTensor_apply]; exact hG _ (h t).1 t (h t).2

theorem spec_map (W0 : Submodule ℂ A0) (r0 : A0 →ₗ[ℂ] F) (y y' : T →ₗ[ℂ] F) (ξ : Module.Dual ℂ T ⊗[ℂ] A0)
    (P : T →ₗ[ℂ] T) (G : A0 →ₗ[ℂ] A0) (hG : ∀ z ∈ W0, ∀ t, r0 z = y (P t) → G z ∈ W0 ∧ r0 (G z) = y' t)
    (h : Spec W0 r0 y ξ) : Spec W0 r0 y' (TensorProduct.map (Module.Dual.transpose (R := ℂ) P) G ξ) := fun t => by
  rw [dualTensorHom_map_transpose]; exact hG _ (h (P t)).1 t (h (P t)).2

end ArtinGaloisProofs.BottomDegreeCharacterisation
