import Gln.GaussianModel.FiniteCovers.IsolatedValues.Hypotheses

namespace FiniteCoverTheory.Isolation.Many
open Finset

theorem round_sub {B q : ℕ} (hq : 0 < q) {x y : ℝ} {z : ℤ} (h : |q * (x - y) - B * z| ≤ 1) :
    ∃ p ∈ Ico (0 : ℤ) q ×ˢ Icc (-2 : ℤ) 3, ((round y + ⌊(B * p.1 / q : ℝ)⌋ + p.2 : ℤ) : ZMod B) = round x := by
  refine ⟨(z % q, round x - round y - B * (z / q) - ⌊(B * (z % q : ℤ) / q : ℝ)⌋), ?_, by push_cast [ZMod.natCast_self]; ring⟩
  refine mem_product.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩
  set v : ℝ := B * (z % q : ℤ) / q
  have e : q * (x - y) - B * z = q * (x - y - B * (z / q : ℤ) - v) := by simp only [v, Int.emod_def]; push_cast; field_simp; ring
  rw [e, abs_mul, Nat.abs_cast] at h
  have a := abs_le.1 ((le_mul_of_one_le_left (abs_nonneg _) (mod_cast hq)).trans h)
  have b := abs_le.1 (abs_sub_round x)
  have c := abs_le.1 (abs_sub_round y)
  simp only [mem_Icc, ← Int.cast_le (R := ℝ)]
  push_cast
  constructor <;> linarith [Int.floor_le v, Int.lt_floor_add_one v]

theorem ncard_shift_le (k : ReadingData) {α : Type} [Fintype α] (φ : ℝ → α) {S : Set ℝ} {g : ℝ} {q : k.ι → ℕ} (hq : ∀ l, 0 < q l)
    (h : ∀ u ∈ S, ∀ v ∈ S, φ v = φ u → ∀ l, ∃ z : ℤ, |q l * (k.β l * (u * g) - k.β l * (v * g)) - k.B * z| ≤ 1) :
    ((fun u => k.shift (u * g)) '' S).ncard ≤ Fintype.card α * ∏ l, q l * 6 := by
  classical
  let T := (univ : Finset α) ×ˢ Fintype.piFinset fun l => Ico (0 : ℤ) (q l) ×ˢ Icc (-2 : ℤ) 3
  let F (p : α × (k.ι → ℤ × ℤ)) (l) : ZMod k.B := (round (k.β l * (Function.invFunOn φ S p.1 * g)) + ⌊(k.B * (p.2 l).1 / q l : ℝ)⌋ + (p.2 l).2 : ℤ)
  refine (Set.ncard_le_ncard (t := T.image F) ?_).trans ((Set.ncard_coe_finset _).trans_le (card_image_le.trans (by simp [T])))
  rintro _ ⟨u, hu, rfl⟩
  have i := Function.invFunOn_pos (f := φ) ⟨u, hu, rfl⟩
  choose z hz using h u hu _ i.1 i.2
  choose p hp e using fun l => round_sub (hq l) (hz l)
  exact mem_image.2 ⟨(φ u, p), mem_product.2 ⟨mem_univ _, Fintype.mem_piFinset.2 hp⟩, funext e⟩

end FiniteCoverTheory.Isolation.Many
