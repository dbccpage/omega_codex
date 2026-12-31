import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.HahnSeries.Norm

namespace AbsoluteGrothendieck.WittFrames.NormedHahnSeries
noncomputable section
open HahnSeries

variable {k : Type} [Field k]

theorem hahnNorm_sub_le_of_antitone_of_succ_sub_le (x : ℕ → HahnSeries ℝ k) (r : ℕ → ℝ) (hr : Antitone r)
    (hx : ∀ n : ℕ, nv (x (n + 1) - x n) ≤ r n) (n m : ℕ) (hnm : n ≤ m) :
    nv (x m - x n) ≤ r n := by
  induction m, hnm using Nat.le_induction with
  | base => rw [sub_self, hahnNorm_zero]; exact (hahnNorm_nonneg _).trans (hx n)
  | succ m hnm ih =>
    have e : x (m + 1) - x n = (x (m + 1) - x m) + (x m - x n) := by ring
    rw [e]
    exact (hahnNorm_add_le_max _ _).trans (max_le ((hx m).trans (hr hnm)) ih)

theorem coeff_stable (x : ℕ → HahnSeries ℝ k) (r : ℕ → ℝ) (hr : Antitone r)
    (hx : ∀ n : ℕ, nv (x (n + 1) - x n) ≤ r n) (c : ℕ → ℝ) (hc : ∀ n : ℕ, r n = Real.exp (-c n))
    (γ : ℝ) (n m : ℕ) (hn : γ < c n) (hm : γ < c m) : (x n).coeff γ = (x m).coeff γ := by
  rcases le_total n m with h | h
  · have := (hahnNorm_le_exp_neg_iff_coeff_eq_zero _ _).1 ((hc n) ▸ hahnNorm_sub_le_of_antitone_of_succ_sub_le x r hr hx n m h) γ hn
    rw [coeff_sub] at this
    exact (sub_eq_zero.1 this).symm
  · have := (hahnNorm_le_exp_neg_iff_coeff_eq_zero _ _).1 ((hc m) ▸ hahnNorm_sub_le_of_antitone_of_succ_sub_le x r hr hx m n h) γ hm
    rw [coeff_sub] at this
    exact sub_eq_zero.1 this

open Classical in
def lim (x : ℕ → HahnSeries ℝ k) (c : ℕ → ℝ) (γ : ℝ) : k :=
  if h : ∃ n : ℕ, γ < c n then (x (Classical.choose h)).coeff γ else 0

theorem lim_eq (x : ℕ → HahnSeries ℝ k) (r : ℕ → ℝ) (hr : Antitone r)
    (hx : ∀ n : ℕ, nv (x (n + 1) - x n) ≤ r n) (c : ℕ → ℝ) (hc : ∀ n : ℕ, r n = Real.exp (-c n))
    (γ : ℝ) (n : ℕ) (hn : γ < c n) : lim x c γ = (x n).coeff γ := by
  have h : ∃ n : ℕ, γ < c n := ⟨n, hn⟩
  unfold lim
  rw [dif_pos h]
  exact coeff_stable x r hr hx c hc γ _ n (Classical.choose_spec h) hn

theorem lim_wf (x : ℕ → HahnSeries ℝ k) (r : ℕ → ℝ) (hr : Antitone r)
    (hx : ∀ n : ℕ, nv (x (n + 1) - x n) ≤ r n) (c : ℕ → ℝ) (hc : ∀ n : ℕ, r n = Real.exp (-c n)) :
    (Function.support (lim x c)).IsPWO := by
  refine Set.IsWF.isPWO (Set.isWF_iff_no_descending_seq.2 ?_)
  intro f hf hall
  have h0 : ∃ n : ℕ, f 0 < c n := by
    by_contra hne
    apply hall 0
    unfold lim
    rw [dif_neg hne]
  obtain ⟨n, hn⟩ := h0
  have hlt : ∀ j : ℕ, f j < c n := fun j => lt_of_le_of_lt (hf.antitone (Nat.zero_le j)) hn
  refine Set.isWF_iff_no_descending_seq.1 (x n).isWF_support f hf ?_
  intro j
  have hj := hall j
  rw [Function.mem_support, lim_eq x r hr hx c hc _ n (hlt j)] at hj
  exact hj

theorem sph (x : ℕ → HahnSeries ℝ k) (r : ℕ → ℝ) (hr : Antitone r)
    (hx : ∀ n : ℕ, nv (x (n + 1) - x n) ≤ r n) : ∃ y : HahnSeries ℝ k, ∀ n : ℕ, nv (y - x n) ≤ r n := by
  by_cases h0 : ∃ N : ℕ, r N ≤ 0
  · obtain ⟨N, hN⟩ := h0
    refine ⟨x N, fun n => ?_⟩
    rcases le_total n N with h | h
    · exact hahnNorm_sub_le_of_antitone_of_succ_sub_le x r hr hx n N h
    · have h1 := hahnNorm_sub_le_of_antitone_of_succ_sub_le x r hr hx N n h
      have h2 : x n - x N = 0 := hahnNorm_eq_zero_iff.1 (le_antisymm (h1.trans hN) (hahnNorm_nonneg _))
      rw [hahnNorm_sub_comm, h2, hahnNorm_zero]
      exact (hahnNorm_nonneg _).trans (hx n)
  · push Not at h0
    let c : ℕ → ℝ := fun n => -Real.log (r n)
    have hc : ∀ n : ℕ, r n = Real.exp (-c n) := fun n => by
      simp only [c, neg_neg]; rw [Real.exp_log (h0 n)]
    let y : HahnSeries ℝ k := ⟨lim x c, lim_wf x r hr hx c hc⟩
    refine ⟨y, fun n => ?_⟩
    rw [hc n, hahnNorm_le_exp_neg_iff_coeff_eq_zero]
    intro γ hγ
    rw [coeff_sub]
    exact sub_eq_zero.2 (lim_eq x r hr hx c hc γ n hγ)

end
end AbsoluteGrothendieck.WittFrames.NormedHahnSeries
