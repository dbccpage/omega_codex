import Gln.GaussianModel.Arakelov.GradedModules.KoszulEstimates

namespace Arakelov.Graded.Mod
open Finset Function Layers
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal
variable {G A Λ σ τ υ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} [LinearOrder σ] [Fintype σ] [LinearOrder τ] [Fintype τ]
  [LinearOrder υ] [Fintype υ] {n : ℕ} {a u v : G} {ε : ℝ≥0∞} (T : 𝒜.Mod Λ) (μ : Gauge Λ)

theorem divides_self (z : τ → 𝒜.Central) (i) : T.Divides z (z i) a :=
  ⟨Pi.single i 1, fun k => by by_cases e : k = i <;> simp [e, 𝒜.one_mem], fun _ _ _ _ _ _ => by simp [Pi.single_apply]⟩

theorem along_mul (z : σ → 𝒜.Central) (j s t) : T.along μ (update z j (s * t)) a ≤ T.along μ (update z j t) (a + s.deg) + T.along μ (update z j s) a := by
  simp only [← kosLength_eq, apply_update fun _ => T.ops, apply_update fun _ => Central.deg, map_mul]
  exact kosLength_mul μ _ (fun _ _ => commute ..) (fun _ => commute ..) (fun _ => commute ..) (commute ..) (T.acts.raises s) (T.acts.raises t) _ j a

theorem along_segre {x : σ → 𝒜.Central} {y : τ → 𝒜.Central} (hx : ∀ j, (x j).deg = u) (hy : ∀ j, (y j).deg = v) {s : υ → σ × τ} (onto : Surjective s)
    (l : card σ ≤ n ∧ card τ ≤ n ∧ 0 < n) (small : ∀ p ≤ card υ + n * n, ∀ q ≤ card υ + n * n, T.along μ x (a + p • u + q • v) ≤ ε ∧ T.along μ y (a + p • u + q • v) ≤ ε) :
    T.along μ (fun i => x (s i).1 * y (s i).2) a ≤ ((n + 1) * 2 ^ (n * n + 2 * card υ) : ℕ) * ε := by
  let z (B Y : Finset υ) (i) := if i ∈ B then x (s i).1 * y (s i).2 else if i ∈ Y then y (s i).2 else x (s i).1
  suffices ∀ B Y, Disjoint B Y → T.along μ (z B Y) (a + #Y • u) ≤ 2 ^ #B * ((n + 1) * (2 ^ (n * n) * (2 ^ card υ * ε))) from
    (le_of_eq_of_le (congrArg₂ (T.along μ) (by simp [z]) (by simp)) (this univ ∅ (by simp))).trans_eq (by rw [card_univ]; push_cast; ring)
  intro B
  induction B using Finset.induction with
  | empty =>
    intro Y _
    have box (V : Finset υ) : ∃ p ≤ card υ, ∃ q ≤ card υ, a + #Y • u + ∑ i ∈ V, (z ∅ Y i).deg = a + p • u + q • v :=
      ⟨#(V ∪ Y), card_le_univ _, #(V ∩ Y), card_le_univ _, by
        simp only [z, notMem_empty, ite_false, apply_ite Central.deg, hx, hy, sum_ite, sum_const, filter_mem_eq_inter, ← sdiff_eq_filter, ← card_sdiff_add_card]; module⟩
    have sum {σ : Type} [Fintype σ] {k : σ → ℕ} (c : card σ ≤ n) (h : ∀ j, k j ≤ n) : ∑ j, k j ≤ n * n := (sum_le_card_nsmul _ _ n (by simpa)).trans (Nat.mul_le_mul_right _ c)
    rw [card_empty, pow_zero, one_mul]
    by_cases! h : ∀ j, ∃ i ∉ Y, (s i).1 = j
    · refine (T.along_le (ε := ε) μ x _ l.1 l.2.2 (fun _ _ _ j => ?_) fun V k c => ?_).trans (by gcongr; exacts [one_le_two, l.1])
      · obtain ⟨i, n, rfl⟩ := h j
        convert T.divides_self _ i; simp [z, n]
      · obtain ⟨p, _, q, _, e⟩ := box V
        have := sum l.1 c
        exact le_of_eq_of_le (congrArg _ (by simp only [e, hx, ← sum_smul]; module)) (small (p + ∑ j, k j) (by omega) q (by omega)).1
    · obtain ⟨j, h⟩ := h
      refine (T.along_le (ε := ε) μ y _ l.2.1 l.2.2 (fun _ _ _ k => ?_) fun V k c => ?_).trans (by gcongr; exacts [one_le_two, l.2.1])
      · obtain ⟨i, e⟩ := onto (j, k)
        have n : i ∈ Y := by_contra fun n => h i n (by rw [e])
        convert T.divides_self _ i; simp [z, n, e]
      · obtain ⟨p, _, q, _, e⟩ := box V
        have := sum l.2.1 c
        exact le_of_eq_of_le (congrArg _ (by simp only [e, hy, ← sum_smul]; module)) (small p (by omega) (q + ∑ j, k j) (by omega)).2
  | insert j B n ih =>
    intro Y d
    obtain ⟨m, d⟩ := disjoint_insert_left.1 d
    rw [card_insert_of_notMem n, pow_succ', mul_assoc, two_mul]
    refine le_trans ?_ (add_le_add (ih (insert j Y) (disjoint_insert_right.2 ⟨n, d⟩)) (ih Y d))
    refine (congrArg (T.along μ · _) ?_).trans_le ((T.along_mul μ (z B Y) j (x (s j).1) (y (s j).2)).trans_eq
      (congrArg₂ _ (congrArg₂ (T.along μ) ?_ (by rw [card_insert_of_notMem m, hx]; module)) (congrArg (T.along μ · _) ?_)))
    all_goals funext i; by_cases h : i = j <;> simp [z, h, n, m]

end Arakelov.Graded.Mod
