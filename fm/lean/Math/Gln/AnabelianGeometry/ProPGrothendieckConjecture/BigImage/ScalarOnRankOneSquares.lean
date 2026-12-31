import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.TransvectionIdentities

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K

section
variable {K m : Type} [Field K] [CharZero K] [Fintype m] [DecidableEq m] {Ω : Matrix m m K}

theorem smul_matrix_mulVec (c : K) (A : Matrix m m K) (u : m → K) : (c • A) *ᵥ u = c • (A *ᵥ u) := by
  ext i
  simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem smul_map_rank_one_square_eq (hΩ : Ωᵀ = -Ω) {D : (Fin 4 → m) → K} (h : IsFixedByTransvections Ω D) (v : m → K) (b : Matrix m m K) :
    alternatingFormOfMatrix Ω v (b *ᵥ v) • pr D (rankOneOfForm Ω v v) = alternatingFormOfMatrix Ω v (pr D b *ᵥ v) • rankOneOfForm Ω v v := by
  have := (map_bracket_and_sandwich_rank_one_square hΩ h v b).2
  rwa [rankOneOfForm_self_mul_mul_self, rankOneOfForm_self_mul_mul_self, map_smul] at this

theorem scalar_on_rank_one_square_of_form_ne_zero (hΩ : Ωᵀ = -Ω) {D : (Fin 4 → m) → K} (h : IsFixedByTransvections Ω D) {c : K} {u w : m → K}
    (hw : pr D (rankOneOfForm Ω w w) = c • rankOneOfForm Ω w w) (n : alternatingFormOfMatrix Ω u w ≠ 0) : pr D (rankOneOfForm Ω u u) = c • rankOneOfForm Ω u u := by
  have e := smul_map_rank_one_square_eq hΩ h u (rankOneOfForm Ω w w)
  simp only [hw, smul_matrix_mulVec, rankOneOfForm_mulVec, alternatingFormOfMatrix_smul_right] at e
  have k : alternatingFormOfMatrix Ω w u * alternatingFormOfMatrix Ω u w ≠ 0 := mul_ne_zero (by rw [alternatingFormOfMatrix_antisymm hΩ]; exact neg_ne_zero.2 n) n
  refine smul_right_injective (Matrix m m K) k ?_
  dsimp only
  rw [e, smul_smul, mul_comm c]

theorem exists_scalar_on_rank_one_squares (hΩ : Ωᵀ = -Ω) {D : (Fin 4 → m) → K} (h : IsFixedByTransvections Ω D) {x₀ y₀ : m → K} (h1 : alternatingFormOfMatrix Ω x₀ y₀ = 1) :
    ∃ c : K, ∀ u, pr D (rankOneOfForm Ω u u) = c • rankOneOfForm Ω u u := by
  have h1' : alternatingFormOfMatrix Ω y₀ x₀ = -1 := by rw [alternatingFormOfMatrix_antisymm hΩ, h1]
  obtain ⟨c, hc⟩ : ∃ c : K, c = -alternatingFormOfMatrix Ω x₀ (pr D (rankOneOfForm Ω y₀ y₀) *ᵥ x₀) := ⟨_, rfl⟩
  have hx : pr D (rankOneOfForm Ω x₀ x₀) = c • rankOneOfForm Ω x₀ x₀ := by
    have e := smul_map_rank_one_square_eq hΩ h x₀ (rankOneOfForm Ω y₀ y₀)
    rw [rankOneOfForm_mulVec, alternatingFormOfMatrix_smul_right, h1', h1, mul_one, neg_one_smul] at e
    rw [hc, neg_smul, ← e, neg_neg]
  have hy : pr D (rankOneOfForm Ω y₀ y₀) = c • rankOneOfForm Ω y₀ y₀ :=
    scalar_on_rank_one_square_of_form_ne_zero hΩ h hx (by rw [h1']; exact neg_ne_zero.2 one_ne_zero)
  have good : ∀ u, (alternatingFormOfMatrix Ω u x₀ ≠ 0 ∨ alternatingFormOfMatrix Ω u y₀ ≠ 0) → pr D (rankOneOfForm Ω u u) = c • rankOneOfForm Ω u u :=
    fun u o => o.elim (scalar_on_rank_one_square_of_form_ne_zero hΩ h hx) (scalar_on_rank_one_square_of_form_ne_zero hΩ h hy)
  refine ⟨c, fun u => ?_⟩
  by_cases o : alternatingFormOfMatrix Ω u x₀ ≠ 0 ∨ alternatingFormOfMatrix Ω u y₀ ≠ 0
  · exact good u o
  push_neg at o
  have ga := good (u + x₀) (.inr (by rw [alternatingFormOfMatrix_add_left, o.2, h1, zero_add]; exact one_ne_zero))
  have gb := good (u + (-1 : K) • x₀) (.inr (by rw [alternatingFormOfMatrix_add_left, alternatingFormOfMatrix_smul_left, o.2, h1]; norm_num))
  have par : (2:K) • rankOneOfForm Ω u u = rankOneOfForm Ω (u + x₀) (u + x₀) + rankOneOfForm Ω (u + (-1 : K) • x₀) (u + (-1 : K) • x₀) -
      (2:K) • rankOneOfForm Ω x₀ x₀ := by
    simp only [rankOneOfForm_add_left, rankOneOfForm_add_right, rankOneOfForm_smul_left, rankOneOfForm_smul_right]
    module
  refine smul_right_injective (Matrix m m K) (two_ne_zero' K) ?_
  dsimp only
  rw [← map_smul, par, map_sub, map_add, map_smul, ga, gb, hx, smul_comm (2:K) c (rankOneOfForm Ω u u), par]
  module
end
end ProPGrothendieck.BigImage₂
