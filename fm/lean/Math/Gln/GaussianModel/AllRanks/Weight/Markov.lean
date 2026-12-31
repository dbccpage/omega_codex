import Gln.GaussianModel.AllRanks.Weight.Quotient
import Gln.GaussianModel.AllRanks.Weight.Points.Reduction

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Finset

theorem exists_greedy {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (X : α) (U : ℕ → α) (n i : ℕ) {δ : ℝ} (p : 0 ≤ δ) :
    ∃ t ⊆ range n, #t * δ ≤ rk (⊤ : α) - rk X ∧ (i + 1) * exc (sorted U n (i + 1)) (X ⊔ t.sup U) ≤ n * δ := by
  obtain ⟨t, m, h⟩ := exists_max_image (range n).powerset (fun t => rk (X ⊔ t.sup U) - #t * δ) ⟨∅, by simp⟩
  simp only [mem_powerset] at m h
  refine ⟨t, m, by have := h ∅ (by simp); simp at this; linarith [rk_mono (le_top (a := X ⊔ t.sup U))], ?_⟩
  have k a (l : a ∈ range n) : exc (U a) (X ⊔ t.sup U) ≤ δ := by
    have := h _ (insert_subset l m)
    rw [sup_insert, sup_left_comm] at this
    have c : (#(insert a t) : ℝ) ≤ #t + 1 := mod_cast card_insert_le ..
    rw [exc]; nlinarith
  obtain l | l := lt_or_ge n (i + 1)
  · rw [sorted_eq_bot U l, excess_eq_zero₂.2 bot_le, mul_zero]; positivity
  refine le_trans ?_ ((sum_excess_sorted_le₂ U (fun _ => X ⊔ t.sup U) n).trans (by simpa using sum_le_sum k))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono l) fun _ _ _ => exc_nonneg ..)
  simpa using sum_le_sum fun r (m : r ∈ range (i + 1)) =>
    excess_mono₃ (sorted_antitone U n (mem_range.1 m)) (sorted_le (X := fun _ => X ⊔ t.sup U) (j := n) (fun _ _ => le_rfl) r.succ_pos)

variable {E : Type} [VField E]

theorem excess_reduction_le_rksQuot (X : (lin E).Sub Unit) (a : 𝒪 E) : exc (ran (red a)) (linPoint red X) ≤ rksQuot 0 X a := by
  obtain ⟨p, h⟩ := exists_projAlong X
  lift p to 𝒪 E using h.int
  have e : red a = red (p * a) * 1 + red (1 - p) * red a := by rw [map_mul, map_sub, map_one]; noncomm_ring
  have := (ran_le_sup.2 ⟨_, _, e⟩).trans (sup_le_sup_left (ran_le_linPoint red (a := 1 - p) (X := X) (by simp [h.ker])) _)
  rw [h.rksQuot, ← 𝒪.coe_mul, ← rank_red, ← rk_ran]
  exact sub_le_iff_le_add.2 ((rk_mono (sup_le this le_sup_right)).trans (rk_sup_le ..))

theorem exists_expansion {k : ℕ → 𝒪 E} (c : Pairwise fun a b => Commute (k a) (k b)) (n : ℕ) : ∀ t u, t + u ≤ n + 1 → ∃ K : 𝒪 E,
    (∀ a ≥ n, Commute K (k a)) ∧ ran (K : E) ≤ sorted (fun a => ran (k a : E)) n t ∧ ran (red (1 - K)) ≤ sorted (fun a => ran (red (1 - k a))) n u := by
  induction n with
  | zero => rintro (_ | t) (_ | u) l; exacts [⟨1, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, by omega]
  | succ n ih =>
    rintro (_ | t) (_ | u) l
    iterate 2 exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    obtain ⟨A, a, p, p'⟩ := ih t (u + 1) (by omega)
    obtain ⟨B, b, q, q'⟩ := ih (t + 1) u (by omega)
    refine ⟨A * k n + B * (1 - k n), fun m l => ?_, ?_, ?_⟩
    · have := c (Nat.ne_of_lt l)
      exact ((a m (by omega)).mul_left this).add_left ((b m (by omega)).mul_left (.sub_left (.one_left _) this))
    · exact ran_add_le (le_sup_of_le_right (le_inf ((ran_mul_le ..).trans p) ((congrArg (fun x : 𝒪 E => ran (x : E)) (a n le_rfl)).trans_le (ran_mul_le ..))))
        (le_sup_of_le_left ((ran_mul_le ..).trans q))
    rw [show 1 - (A * k n + B * (1 - k n)) = (1 - A) * k n + (1 - B) * (1 - k n) by noncomm_ring, map_add, map_mul, map_mul]
    refine ran_add_le (le_sup_of_le_left ((ran_mul_le ..).trans p')) (le_sup_of_le_right (le_inf ((ran_mul_le ..).trans q') ?_))
    rw [((Commute.sub_left (.one_left _) (.sub_right (.one_right _) (b n le_rfl))).map red).eq]; exact ran_mul_le ..

theorem exists_positions {k : ℕ → 𝒪 E} (c : Pairwise fun a b => Commute (k a) (k b)) (X : (lin E).Sub Unit) {n i : ℕ} (l : i ≤ n) {δ : ℝ} (p : 0 ≤ δ) :
    ∃ t ⊆ range n, #t * δ ≤ 1 - rk X ∧ ∀ f : 𝒪 E, (∀ a ∈ t, f ∣ 1 - k a) →
      1 - rk X - rksQuot 0 X f ≤ exc (sorted (fun a => ran (k a : E)) n (n - i)) X + n * δ / (i + 1) := by
  obtain ⟨t, s, a, b⟩ := exists_greedy (linPoint red X) (fun a => ran (red (1 - k a))) n i p
  obtain ⟨K, -, y, u⟩ := exists_expansion c n (n - i) (i + 1) (by omega)
  refine ⟨t, s, by simpa using a, fun f d => ?_⟩
  have m : (t.sup fun a => ran (red (1 - k a))) ≤ ran (red f) := Finset.sup_le fun a m => ran_le_ran.2 (map_dvd red (d a m))
  have h := excess_sup_le₂ (ran (red K)) (ran (red (1 - K))) (linPoint red X ⊔ ran (red f))
  rw [top_unique (ran_one (E := Res E) ▸ ran_le_sup.2 ⟨1, 1, by simp⟩ : ⊤ ≤ ran (red K) ⊔ ran (red (1 - K))), excess_of_ge₂ le_top] at h
  replace h := h.trans (add_le_add ((excess_mono₃ (ran_le_linPoint red y) le_sup_left).trans ((linPoint red).toSpec.excess_spec_le ..))
    ((excess_mono₃ u (sup_le_sup_left m _)).trans ((le_div_iff₀' (by positivity)).2 b)))
  have := excess_reduction_le_rksQuot X f
  rw [exc, sup_comm] at this
  simp only [Spec.rk_eq, rk_top, Nat.card_unique, Nat.cast_one] at this h
  linarith

end Grand.Weight
