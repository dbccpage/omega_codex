import Mathlib

namespace PadicSections
namespace G

theorem sumExtend_apply_inl {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {v : ι → V} (hs : LinearIndependent K v) (i : ι) :
    Module.Basis.sumExtend hs (Sum.inl i) = v i := by
  classical
  simp only [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
  rfl

theorem exists_isUnit_matrix_extend_of_linearIndependent {k : Type*} [Field k] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (v : ι → (ι ⊕ κ → k)) (hv : LinearIndependent k v) :
    ∃ w : κ → (ι ⊕ κ → k),
      IsUnit (Matrix.of fun a b => Sum.elim v w b a : Matrix (ι ⊕ κ) (ι ⊕ κ) k) := by
  classical
  let B := Module.Basis.sumExtend hv
  have : Finite (ι ⊕ Module.Basis.sumExtendIndex hv) := Module.Finite.finite_basis B
  have : Finite (Module.Basis.sumExtendIndex hv) :=
    Finite.of_injective (Sum.inr : Module.Basis.sumExtendIndex hv → ι ⊕ _) Sum.inr_injective
  letI := Fintype.ofFinite (Module.Basis.sumExtendIndex hv)
  have hc : Fintype.card (ι ⊕ Module.Basis.sumExtendIndex hv) = Fintype.card (ι ⊕ κ) := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  have hc2 : Fintype.card κ = Fintype.card (Module.Basis.sumExtendIndex hv) := by
    simp only [Fintype.card_sum] at hc; omega
  let e : κ ≃ Module.Basis.sumExtendIndex hv := Fintype.equivOfCardEq hc2
  refine ⟨fun c => B (Sum.inr (e c)), ?_⟩
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  have hcol : (Matrix.of fun a b => Sum.elim v (fun c => B (Sum.inr (e c))) b a :
      Matrix (ι ⊕ κ) (ι ⊕ κ) k).col = B ∘ (Equiv.sumCongr (Equiv.refl ι) e) := by
    funext b
    rcases b with b | b
    · funext a
      simp [Matrix.col, B, sumExtend_apply_inl]
    · funext a
      simp [Matrix.col]
  rw [hcol]
  exact B.linearIndependent.comp _ (Equiv.injective _)

end G
end PadicSections
