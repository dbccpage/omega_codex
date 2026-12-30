import Mathlib

namespace PadicSections
namespace G
namespace EchelonPivots

open Module

variable {Ω U ι : Type} [Field Ω] [AddCommGroup U] [Module Ω U] [FiniteDimensional Ω U]

theorem pivots (φ : ι → Dual Ω U) (hφ : ∀ u, (∀ i, φ i u = 0) → u = 0) :
    ∃ (T : Type) (_ : Fintype T) (a : T → ι),
      Function.Bijective (LinearMap.pi fun t => φ (a t) : U →ₗ[Ω] (T → Ω)) := by
  have htop : Submodule.span Ω (Set.range φ) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span Ω (Set.range φ))]
    have : (Submodule.span Ω (Set.range φ)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rw [Submodule.mem_dualCoannihilator] at hu
      exact hφ u fun i => hu _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [this, Submodule.dualAnnihilator_bot]
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' Ω φ
  have hfin : Finite κ := hli.finite
  letI : Fintype κ := Fintype.ofFinite κ
  refine ⟨κ, inferInstance, a, ?_⟩
  have hinj : Function.Injective (LinearMap.pi fun t => φ (a t) : U →ₗ[Ω] (κ → Ω)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h0 : ∀ t, φ (a t) u = 0 := fun t => congrFun hu t
    rw [Submodule.mem_bot]
    refine (forall_dual_apply_eq_zero_iff Ω u).1 fun ψ => ?_
    have hψ : ψ ∈ Submodule.span Ω (Set.range (φ ∘ a)) := by rw [hsp, htop]; trivial
    induction hψ using Submodule.span_induction with
    | mem x hx => obtain ⟨t, rfl⟩ := hx; exact h0 t
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  refine ⟨hinj, ?_⟩
  have hdim : finrank Ω U = finrank Ω (κ → Ω) := by
    rw [Module.finrank_fintype_fun_eq_card, ← Subspace.dual_finrank_eq, ← finrank_top Ω (Dual Ω U),
      ← htop, ← hsp, finrank_span_eq_card hli]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj

end EchelonPivots
end G
end PadicSections
