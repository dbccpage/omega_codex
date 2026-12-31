import Gln.GaussianModel.AllRanks.Code.SubspaceChoice

noncomputable section
namespace Grand.Code
open GaussianFoundations RamanujanBound Lin.Sub Finset

variable {L : Lin} [Tensor L] {c : Type} [Fintype c] {C : L.Sub c} {e : ℝ}

def rankAt (B : Finset c) (C : L.Sub c) : ℝ := exc C (axes (↑B)ᶜ)

theorem exists_tangent (even : ∀ B B' : Finset c, #B = #B' → rankAt B C = rankAt B' C) {B : Finset c} {v} (n : v ∉ B) :
    ∃ d, ∀ B', rankAt B' C ≤ rankAt B C + (#B' - #B) * d := by
  classical
  have step (B : Finset c) (v) : rankAt (insert v B) C = rankAt B C + exc (C ⊓ axes (↑B)ᶜ) (axes {v}ᶜ) := by
    simp only [rankAt, excess_eq_rank_sub_rank_inf₂]; rw [coe_insert, ← Set.union_singleton, Set.compl_union, axes_inter, inf_assoc]; ring
  have same {B : Finset c} {v w} (n : v ∉ B) (m : w ∉ B) : rankAt (insert v B) C = rankAt (insert w B) C := even _ _ (by simp [n, m])
  refine ⟨exc (C ⊓ axes (↑B)ᶜ) (axes {v}ᶜ), fun B' => ?_⟩
  obtain l | l := le_total #B #B'
  · obtain ⟨D, sub, k⟩ := exists_subset_card_eq (s := Bᶜ) (n := #B' - #B) (by grw [card_compl, card_le_univ B'])
    rw [even B' (D ∪ B) (by rw [card_union_of_disjoint (subset_compl_iff_disjoint_right.1 sub)]; omega), ← Nat.cast_sub l, ← k]; clear k
    induction D using Finset.induction with
    | empty => simp
    | insert w D m ih =>
      rw [insert_subset_iff, mem_compl] at sub
      have a := same n sub.1
      have b : exc (C ⊓ axes (↑(D ∪ B))ᶜ) (axes {w}ᶜ) ≤ exc (C ⊓ axes (↑B)ᶜ) (axes {w}ᶜ) := by gcongr; simp
      rw [step, step] at a; rw [insert_union, step, card_insert_of_notMem m, Nat.cast_succ]; linarith [ih sub.2]
  · obtain ⟨D, sub, k⟩ := exists_subset_card_eq (s := B) (n := #B - #B') (by omega)
    rw [even B' (B \ D) (by grind), ← neg_sub, ← Nat.cast_sub l, ← k]; clear k
    induction D using Finset.induction with
    | empty => simp
    | insert w D m ih =>
      rw [insert_subset_iff] at sub
      have a := same (B := B \ insert w D) (v := v) (w := w) (by grind) (by simp)
      have b : exc (C ⊓ axes (↑B)ᶜ) (axes {v}ᶜ) ≤ exc (C ⊓ axes (↑(B \ insert w D))ᶜ) (axes {v}ᶜ) := by gcongr; exact sdiff_subset
      rw [step, show insert w (B \ insert w D) = B \ D by grind] at a; rw [card_insert_of_notMem m, Nat.cast_succ]; linarith [ih sub.2]

def HasCodeGap (e : ℝ) (C : L.Sub c) : Prop := ∀ w : c → ℝ, ∑ v, |w v - univ.expect w| ≤ e * gapOf C w

variable [Nonempty c]

theorem hasCodeGap_of_sets (h : ∀ U : Set c, U.ncard * (Fintype.card c - U.ncard) ≤ e * (U.ncard * rk C - Fintype.card c * rk (C ⊓ axes U))) :
    HasCodeGap (2 * e) C := fun w => by
  classical
  have n0 : (0 : ℝ) < Fintype.card c := mod_cast Fintype.card_pos
  have mean := Fintype.card_mul_expect w
  rw [gapOf]
  generalize univ.expect w = m at *
  have := ((obs w).integrates_covOn (axes (L := L) {v | m ≤ w v})).le (((obs w).integrates_covOn C).mul (-e)) fun s => by
    have k := h {v | s ≤ w v}
    rw [← rk_axes (L := L), inf_comm] at k; rw [observable_apply, rk_top, Nat.card_eq_fintype_card]
    generalize axes (L := L) {v | s ≤ w v} = X, axes (L := L) {v | m ≤ w v} = Y at *
    have := rk_le_card X; rw [Nat.card_eq_fintype_card] at this
    nlinarith [rk_mono (inf_le_left (a := X) (b := Y)), rk_mono (inf_le_right (a := X) (b := Y)), rk_nonneg X]
  have k : ∑ v, |w v - m| + ∑ v, (w v - m) = 2 * ((obs w).meanOn (axes (L := L) {v | m ≤ w v}) - m * rk (axes (L := L) {v | m ≤ w v})) := by
    obtain ⟨G, g⟩ := exists_grading L w
    rw [← Flag.pair_ind, Flag.pair_comm, g, ← G.grades.rk_eq, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]; congr! 1 with v
    by_cases l : m ≤ w v <;> simp [Grading.level, G.piece_axes, l] <;> grind
  rw [mean_observable, rk_top, Nat.card_eq_fintype_card, ← mean] at this
  rw [sum_sub_distrib, ← mean, sum_const, card_univ, nsmul_eq_mul, sub_self, add_zero] at k
  exact le_of_mul_le_mul_left (by rw [k]; linarith) n0

theorem hasCodeGap_of_even (even : ∀ B B' : Finset c, #B = #B' → rankAt B C = rankAt B' C) (few : rk C ≤ Fintype.card c / 4) {B₀ : Finset c} (e0 : 0 ≤ e)
    (big : Fintype.card c ≤ e * #B₀) (rich : #B₀ / 2 ≤ rankAt B₀ C) : HasCodeGap (2 * (4 * e)) C := hasCodeGap_of_sets fun U => by
  classical
  obtain ⟨B, rfl⟩ : ∃ B : Finset c, (↑B)ᶜ = U := ⟨Uᶜ.toFinset, by simp⟩
  rw [show ((↑B : Set c)ᶜ.ncard : ℝ) = Fintype.card c - #B by rw [← coe_compl, Set.ncard_coe_finset, card_compl, Nat.cast_sub (card_le_univ _)],
    show rk (C ⊓ axes (↑B)ᶜ) = rk C - rankAt B C by simp [rankAt, excess_eq_rank_sub_rank_inf₂]]
  obtain rfl | ⟨v, n⟩ := (eq_or_ne B univ).imp_right fun n => not_forall.1 (mt eq_univ_of_forall n); simp [rankAt]
  obtain ⟨d, h⟩ := exists_tangent even n
  have a : 0 ≤ rankAt B C + (0 - #B) * d := by simpa [rankAt, excess_eq_zero₂.2 le_top] using h ∅
  have b : rk C ≤ rankAt B C + (Fintype.card c - #B) * d := by simpa [rankAt] using h univ
  replace h := rich.trans (h B₀)
  have n0 : (0 : ℝ) < Fintype.card c := mod_cast Fintype.card_pos
  have l (B : Finset c) : (0 : ℝ) ≤ #B ∧ (0 : ℝ) ≤ Fintype.card c - #B := ⟨by simp, by simp [card_le_univ]⟩
  obtain ⟨⟨j0, j1⟩, k0, k1⟩ := And.intro (l B) (l B₀)
  generalize (Fintype.card c : ℝ) = N, (#B : ℝ) = j, (#B₀ : ℝ) = k, rankAt B C = ρ at *
  rw [← sub_nonneg] at b
  have p : k ≤ 4 * ((ρ + (0 - j) * d) + (ρ + (N - j) * d - rk C)) := le_of_mul_le_mul_left
    (by linarith [mul_le_mul_of_nonneg_left h n0.le, mul_nonneg a k0, mul_nonneg b k1, mul_le_mul_of_nonneg_left few k0]) n0
  have q := mul_le_mul_of_nonneg_left (big.trans (mul_le_mul_of_nonneg_left p e0)) (mul_nonneg j0 j1)
  exact le_of_mul_le_mul_left (by linarith [mul_nonneg e0 (mul_nonneg a (sq_nonneg (N - j))), mul_nonneg e0 (mul_nonneg b (sq_nonneg j))]) n0

end Grand.Code
