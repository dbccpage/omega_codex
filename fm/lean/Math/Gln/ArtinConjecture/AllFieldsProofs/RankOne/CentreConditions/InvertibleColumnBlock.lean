import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Matrix
namespace ArtinAllFieldsProofs.RegularTaylorPoint

theorem exists_cols_isUnit {K m n : Type} [Field K] [Fintype m] [DecidableEq m] [Fintype n]
    (N : Matrix m n K) (W : Matrix n m K) (hW : N * W = 1) :
    ∃ s : m → n, IsUnit (Matrix.of fun i k => N i (s k)) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K N.col
  have htop : Submodule.span K (Set.range (N.col ∘ a)) = ⊤ := by
    rw [hspan]
    have hr := Matrix.range_mulVecLin N
    rw [Matrix.col] at *
    rw [← hr, LinearMap.range_eq_top]
    intro x
    exact ⟨W *ᵥ x, by simp [Matrix.mulVec_mulVec, hW]⟩
  have : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  let b := Module.Basis.mk hli (by rw [htop])
  have hcard : Fintype.card κ = Fintype.card m := by
    have := Module.finrank_eq_card_basis b
    simpa [Module.finrank_fintype_fun_eq_card] using this.symm
  let e : m ≃ κ := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ?_⟩
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  have : (Matrix.of fun i k => N i ((a ∘ e) k)).col = (N.col ∘ a) ∘ e := by
    ext k i; rfl
  rw [this]
  exact hli.comp e e.injective

end ArtinAllFieldsProofs.RegularTaylorPoint
