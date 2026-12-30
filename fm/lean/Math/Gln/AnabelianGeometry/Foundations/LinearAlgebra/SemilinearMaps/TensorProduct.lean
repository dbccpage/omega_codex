import Mathlib

open scoped TensorProduct

namespace PadicSections.G.SemilinearTensorProductMap

theorem ex {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M]
    [Module R N] (f : M → M) (g : N → N) (hf : ∀ x x', f (x + x') = f x + f x')
    (hg : ∀ y y', g (y + y') = g y + g y')
    (h : ∀ r : R, ∃ s : R, (∀ x, f (r • x) = s • f x) ∧ ∀ y, g (r • y) = s • g y) :
    ∃! c : M ⊗[R] N →+ M ⊗[R] N, ∀ (x : M) (y : N), c (x ⊗ₜ[R] y) = f x ⊗ₜ[R] g y := by
  let F : M →+ N →+ M ⊗[R] N :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => f x ⊗ₜ[R] g y)
      (by intro a b; simp only [hg, TensorProduct.tmul_add]))
      (by intro a b; refine AddMonoidHom.ext fun y => ?_; simp only [hf, TensorProduct.add_tmul, AddMonoidHom.mk'_apply,
        AddMonoidHom.add_apply])
  refine ⟨TensorProduct.liftAddHom F ?_, ?_, ?_⟩
  · intro r x y
    obtain ⟨s, h1, h2⟩ := h r
    simp only [F, AddMonoidHom.mk'_apply, h1, h2, TensorProduct.smul_tmul]
  · intro x y
    simp [F]
  · intro c hc
    refine DFunLike.ext _ _ (fun z => ?_)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [hc]; simp [F]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

end PadicSections.G.SemilinearTensorProductMap
