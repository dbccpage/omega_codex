import Mathlib

noncomputable section

namespace PadicSections.G.Mv

open Matrix

theorem exists_minor_ne_zero_of_rows_independent {Ω : Type} [Field Ω] {ι : Type} [Fintype ι] {n : ℕ} (c : Fin n → ι → Ω)
    (hli : LinearIndependent Ω c) : ∃ σ : Fin n → ι, (Matrix.of fun i j => c i (σ j)).det ≠ 0 := by
  classical
  let A : Matrix (Fin n) ι Ω := Matrix.of c
  have hr : A.rank = n := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin n)
  have htop : Submodule.span Ω (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hr, Module.finrank_fin_fun]
  obtain ⟨b, hbS, hspan, hbli⟩ := exists_linearIndependent Ω (Set.range A.col)
  have hfin : b.Finite := (Set.finite_range _).subset hbS
  let _ : Fintype b := hfin.fintype
  have hcard : Fintype.card b = n := by
    have h := finrank_span_eq_card hbli
    rw [Subtype.range_coe, hspan, htop, finrank_top, Module.finrank_fin_fun] at h
    exact h.symm
  let e : Fin n ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  choose σ' hσ' using fun y : b => hbS y.2
  refine ⟨fun j => σ' (e j), ?_⟩
  have hM : IsUnit (Matrix.of fun i j => c i (σ' (e j))) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    have h : (Matrix.of fun i j => c i (σ' (e j))).col =
        (fun j => ((e j : b) : Fin n → Ω)) := by
      funext j; rw [← hσ' (e j)]; rfl
    rw [h]
    exact hbli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hM).ne_zero

end PadicSections.G.Mv
