import Mathlib
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

section semi
variable {K₁ K₂ : Type} [Field K₁] [Field K₂] (σ : K₁ ≃+* K₂) {M₁ M₂ : Type} [AddCommGroup M₁] [Module K₁ M₁]
  [AddCommGroup M₂] [Module K₂ M₂]

theorem semi_rank (T : M₁ →ₛₗ[σ.toRingHom] M₂) (hT : Function.Injective T) (s : Set M₁) :
    Cardinal.lift.{0} (Module.rank K₁ (Submodule.span K₁ s)) =
      Cardinal.lift.{0} (Module.rank K₂ (Submodule.span K₂ (T '' s))) := by
  haveI : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  rw [Submodule.span_image]
  set V := Submodule.span K₁ s
  let e : V ≃+ V.map T :=
    { toFun := fun v => ⟨T v, Submodule.mem_map_of_mem v.2⟩
      invFun := fun w => ⟨(w.2.choose), w.2.choose_spec.1⟩
      left_inv := fun v => by
        apply Subtype.ext
        have h := (Submodule.mem_map_of_mem (f := T) v.2).choose_spec.2
        exact hT h
      right_inv := fun w => by
        apply Subtype.ext
        exact w.2.choose_spec.2
      map_add' := fun v v' => by
        apply Subtype.ext; show T (↑v + ↑v') = T ↑v + T ↑v'; exact map_add T _ _ }
  exact lift_rank_eq_of_equiv_equiv σ e σ.bijective fun r v => by
    apply Subtype.ext; show T (r • (v : M₁)) = σ r • T v; exact map_smulₛₗ T r (v : M₁)

theorem semi_finrank (T : M₁ →ₛₗ[σ.toRingHom] M₂) (hT : Function.Injective T) (s : Set M₁) :
    Module.finrank K₂ (Submodule.span K₂ (T '' s)) = Module.finrank K₁ (Submodule.span K₁ s) := by
  have h := semi_rank σ T hT s
  unfold Module.finrank
  rw [← Cardinal.toNat_lift, ← h, Cardinal.toNat_lift]

theorem semi_fin (T : M₁ →ₛₗ[σ.toRingHom] M₂) (hT : Function.Injective T) (s : Set M₁)
    (h : FiniteDimensional K₂ (Submodule.span K₂ (T '' s))) : FiniteDimensional K₁ (Submodule.span K₁ s) := by
  have h1 := semi_rank σ T hT s
  have h2 : Module.rank K₂ (Submodule.span K₂ (T '' s)) < Cardinal.aleph0 := Module.rank_lt_aleph0 K₂ _
  have h3 : Cardinal.lift.{0} (Module.rank K₁ (Submodule.span K₁ s)) < Cardinal.aleph0 := by
    rw [h1]; simpa using h2
  exact Module.rank_lt_aleph0_iff.mp (by simpa using h3)
end semi

end ArtinGaloisProofs.UnitaryCountDimensionReduction
