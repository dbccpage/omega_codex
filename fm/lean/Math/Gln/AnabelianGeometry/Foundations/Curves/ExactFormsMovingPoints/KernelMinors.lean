import Mathlib

namespace PadicSections
namespace G

theorem exists_mulVec_eq_zero_iff_minors_eq_zero {k ι : Type} [Field k] [Fintype ι] {n : ℕ} (M : Matrix ι (Fin n) k) :
    (∃ x : Fin n → k, x ≠ 0 ∧ M.mulVec x = 0) ↔
      ∀ σ : Fin n ↪ ι, (M.submatrix σ id).det = 0 := by
  constructor
  · rintro ⟨x, hx, hMx⟩ σ
    refine (Matrix.exists_mulVec_eq_zero_iff).1 ⟨x, hx, ?_⟩
    funext i
    have := congrFun hMx (σ i)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using this
  · intro h
    by_contra hne
    push Not at hne
    have hinj : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hx0
      exact hne x hx0 hx
    have hrk : M.rank = n := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    rw [Matrix.rank_eq_finrank_span_row] at hrk
    obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' k M.row
    have : Finite κ := Finite.of_injective a ha
    letI : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = n := by
      rw [← hrk, ← hsp, finrank_span_eq_card hli]
    let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
    let σ : Fin n ↪ ι := ⟨a ∘ e, ha.comp e.injective⟩
    have hli2 : LinearIndependent k (M.submatrix σ id).row := by
      have : (M.submatrix σ id).row = (M.row ∘ a) ∘ e := by
        funext i j; rfl
      rw [this]
      exact hli.comp e e.injective
    have hu := Matrix.linearIndependent_rows_iff_isUnit.1 hli2
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero (h σ)

end G
end PadicSections
