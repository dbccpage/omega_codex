import Mathlib

namespace PadicSections
namespace G
namespace EndomorphismTriangularization

open Module

theorem tri_aux (F : Type) [Field F] [IsAlgClosed F] : ∀ (d : ℕ) (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
    finrank F V = d → ∀ f : V →ₗ[F] V, ∃ (k : ℕ) (c : Basis (Fin k) F V), ∀ a b, b < a → c.repr (f (c b)) a = 0 := by
  intro d
  induction d with
  | zero =>
    intro V _ _ _ hd f
    refine ⟨0, (Module.finBasisOfFinrankEq F V hd), fun a => a.elim0⟩
  | succ d ih =>
    intro V _ _ _ hd f
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hd
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hfv : f v = μ • v := hv.apply_eq_smul
    set W : Submodule F V := F ∙ v with hW
    have hWf : W ≤ W.comap f := by
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp only [Submodule.mem_comap, map_smul, hfv]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
    have hWd : finrank F W = 1 := finrank_span_singleton hv0
    have hQd : finrank F (V ⧸ W) = d := by
      have := Submodule.finrank_quotient_add_finrank W
      omega
    obtain ⟨k, cb, hcb⟩ := ih (V ⧸ W) hQd (W.mapQ W f hWf)
    let bW : Basis (Fin 1) F W := Module.finBasisOfFinrankEq F W hWd
    let c0 := (Basis.sumQuot bW cb).reindex (finSumFinEquiv)
    refine ⟨1 + k, c0, ?_⟩
    intro a b hab
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective b
    simp only [c0, Basis.repr_reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply]
    rcases x with i | i
    · exfalso
      rcases y with j | j
      · simp only [finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd] at hab
        omega
      · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hab
        omega
    · rcases y with j | j
      · apply Basis.sumQuot_repr_inr_of_mem
        rw [Basis.sumQuot_inl]
        exact hWf (bW j).2
      · rw [Basis.sumQuot_repr_inr]
        have h1 : W.mkQ (f (Basis.sumQuot bW cb (Sum.inr j))) = W.mapQ W f hWf (cb j) := by
          rw [← Basis.sumQuot_inr bW cb j]
          rfl
        rw [h1]
        apply hcb
        simp only [finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd] at hab ⊢
        omega

theorem tri (F V : Type) [Field F] [IsAlgClosed F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (f : V →ₗ[F] V) : ∃ (k : ℕ) (c : Basis (Fin k) F V), ∀ a b, b < a → c.repr (f (c b)) a = 0 :=
  tri_aux F _ V rfl f

end EndomorphismTriangularization
end G
end PadicSections
