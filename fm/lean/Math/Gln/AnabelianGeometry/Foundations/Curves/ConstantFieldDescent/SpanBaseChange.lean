import Mathlib

noncomputable section

namespace PadicSections.G.FixedClosureSpanImage

theorem fix_closure {F : Type} [Field F] (τ : F ≃+* F) (S : Set F) (h : ∀ x ∈ S, τ x = x) :
    ∀ x ∈ Subfield.closure S, τ x = x := by
  intro x hx
  have hle : Subfield.closure S ≤ RingHom.eqLocusField τ.toRingHom (RingHom.id F) :=
    Subfield.closure_le.2 (fun y hy => h y hy)
  exact hle hx

theorem span_image {k Ω Fk F : Type} [Field k] [Field Ω] [Field Fk] [Field F] [Algebra k Ω]
    [Algebra k Fk] [Algebra Ω F] [Algebra Fk F] [Algebra k F] [IsScalarTower k Ω F]
    [IsScalarTower k Fk F] (S : Set Fk) :
    algebraMap Fk F '' (Submodule.span k S : Set Fk) ⊆
      Submodule.span Ω (algebraMap Fk F '' S) := by
  rintro _ ⟨y, hy, rfl⟩
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k Ω F, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx

end PadicSections.G.FixedClosureSpanImage
