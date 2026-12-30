import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical TensorProduct
open Filter Topology Function IsLocalRing

namespace ArtinAllFieldsProofs.FlatBoundarySeparation

theorem tensor_eq_zero {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {M V : Type} [AddCommGroup M]
    [Module R M] [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V] {ι : Type} {N : ι → Type}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, Module.Flat R (N i)] (f : ∀ i, M →ₗ[R] N i)
    (hsep : ∀ x : M, (∀ i, f i x = 0) → x = 0) (t : M ⊗[R] V) (ht : ∀ i, (f i).rTensor V t = 0) : t = 0 := by
  obtain ⟨W, hW, hs⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite {t} (Set.finite_singleton t)
  obtain ⟨w, rfl⟩ := hs rfl
  have : Module.Free R W := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis R W
  let c : ∀ (P : Type) [AddCommGroup P] [Module R P], Module.Free.ChooseBasisIndex R W → (P ⊗[R] W →ₗ[R] P) :=
    fun P _ _ k => (TensorProduct.rid R P).toLinearMap ∘ₗ (b.coord k).lTensor P
  have hnat : ∀ i k (x : M ⊗[R] W), c (N i) k ((f i).rTensor W x) = f i (c M k x) := by
    intro i k x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m y => simp [c]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have hsum : ∀ x : M ⊗[R] W, x = ∑ k, c M k x ⊗ₜ[R] b k := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m y =>
      simp only [c, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, Module.Basis.coord_apply]
      simp_rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
      rw [Module.Basis.sum_repr]
    | add x y hx hy =>
      conv_lhs => rw [hx, hy]
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
  have hw : ∀ i, (f i).rTensor W w = 0 := by
    intro i
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := N i) W.subtype Subtype.val_injective
    apply hinj
    rw [map_zero, ← ht i, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  have hc : ∀ k, c M k w = 0 := fun k => hsep _ fun i => by rw [← hnat, hw i, map_zero]
  rw [hsum w]
  simp [hc]

end ArtinAllFieldsProofs.FlatBoundarySeparation
