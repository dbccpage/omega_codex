import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.IntegralFlags

noncomputable section
namespace FiniteCoverTheory.Shadows.Fit
open GaussianFoundations Finset
variable {α : Type*} [Lattice α] [BoundedOrder α] {n j : ℕ} {B N μ : ℕ → α}

def lift (B : ℕ → α) (j : ℕ) (X : α) : α := X ⊓ B j ⊔ B (j + 1)

def graded (n : ℕ) (B N X : ℕ → α) : α := (range (n + 1)).sup fun j => lift B j (X j) ⊓ N j

def rest (n : ℕ) (B N μ : ℕ → α) (u : ℕ) : α := graded n B N fun j => μ (u + j - n)

theorem graded_mono {X Y : ℕ → α} (l : ∀ j, X j ≤ Y j) : graded n B N X ≤ graded n B N Y := sup_mono_fun fun j _ => by unfold lift; grw [l j]

theorem sum_shift {φ : ℕ → ℝ} (z : ∀ s > n, φ s = 0) (l : j ≤ n) : ∑ u ∈ Icc 1 (2 * n), φ (u + j - n) = (n - j) * φ 0 + ∑ s ∈ Icc 1 n, φ s := by
  simp only [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  rw [show 2 * n = n - j + n + j by omega, sum_range_add, sum_range_add, sum_eq_zero (s := range j) fun _ _ => z _ (by omega), add_zero]; congr 1
  · rw [sum_congr rfl (g := fun _ => φ 0) (by grind)]; simp [l]
  · exact sum_congr rfl (by grind)

variable [RankLattice α]

def net (n : ℕ) (μ B : ℕ → α) : ℝ := ∑ j ∈ range n, (score n μ (B (j + 1)) - (j + 1) * rk (B (j + 1)))

variable (b : Steps n B)
include b

theorem rk_lift (j X) : rk (lift B j X) - rk (B (j + 1)) = rk (X ⊓ B j) - rk (X ⊓ B (j + 1)) := by
  have := rk_sup_add_inf (X ⊓ B j) (B (j + 1))
  rw [inf_assoc, inf_eq_right.2 (b.anti j.le_succ)] at this; unfold lift; linarith

theorem sum_lift (X) : ∑ j ∈ range (n + 1), (rk (lift B j X) - rk (B (j + 1))) = rk X := by
  simp only [rk_lift b, sum_range_sub' fun j => rk (X ⊓ B j)]; simp [b.top, b.bot n.lt_succ_self]

theorem sum_mul_lift (X) : ∑ j ∈ range (n + 1), j * (rk (lift B j X) - rk (B (j + 1))) = score n B X := by
  have (m : ℕ) : ∑ j ∈ range (m + 1), j * (rk (lift B j X) - rk (B (j + 1))) = score m B X - m * rk (B (m + 1) ⊓ X) := by
    induction m with
    | zero => simp [score]
    | succ m ih => rw [sum_range_succ, ih, rk_lift b, score, score, sum_Icc_succ_top (by omega)]; simp only [inf_comm X]; push_cast; ring
  simp [this, b.bot n.lt_succ_self]

theorem mean_le (best : ∀ B', Steps n B' → (∀ j, B' j = ⊤ ∨ B' j = B (j + 1)) → net n μ B' ≤ net n μ B + 1) : score n B ⊤ ≤ score n μ ⊤ + 1 := by
  have h := best (fun j => if j = 0 then ⊤ else B (j + 1)) ⟨fun i j l => by
    split_ifs; exacts [le_rfl, by omega, le_top, b.anti (by omega)], rfl, fun l => by simp [Nat.ne_zero_of_lt l, b.bot (Nat.lt_succ_of_lt l)]⟩ (by grind)
  have e := sum_range_sub (fun j => score n μ (B (j + 1)) - j * rk (B (j + 1))) n
  have s : score n B ⊤ = ∑ j ∈ range n, rk (B (j + 1)) := by simp [score, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, add_comm]
  simp [net, b.bot n.lt_succ_self, add_mul, sum_add_distrib] at h e
  linarith [monotone_score n μ (le_top : B 1 ≤ ⊤)]

variable (c : ∀ j, IsCompl (B (j + 1)) (N j))
include c

theorem lift_graded (X : ℕ → α) (l : j ≤ n) : lift B j (graded n B N X) = lift B j (X j) := by
  have := RankLattice.isModular (α := α)
  have le (j X) : lift B j X ≤ B j := sup_le inf_le_right (b.anti j.le_succ)
  let R j := (Icc j n).sup fun j => lift B j (X j) ⊓ N j
  have r j : R j ≤ B j := Finset.sup_le fun i m => inf_le_left.trans ((le ..).trans (b.anti (mem_Icc.1 m).1))
  have e {j} (l : j ≤ n) : R j = R (j + 1) ⊔ lift B j (X j) ⊓ N j := by simp only [R]; rw [← insert_Icc_add_one_left_eq_Icc l, sup_insert, sup_comm]
  have k : graded n B N X ⊓ B j = R j := by
    induction j with
    | zero => simp [b.top, graded, R, Nat.range_succ_eq_Icc_zero]
    | succ j ih =>
      rw [← inf_eq_right.2 (b.anti j.le_succ), ← inf_assoc, ih (by omega), e (by omega), sup_inf_assoc_of_le _ (r _), inf_assoc, (c j).symm.inf_eq_bot]; simp
  rw [lift, k, e l, sup_right_comm, sup_eq_right.2 (r _), inf_comm, ← sup_inf_assoc_of_le _ (show B (j + 1) ≤ lift B j (X j) from le_sup_right), (c j).sup_eq_top, top_inf_eq]

theorem rk_graded (X : ℕ → α) : rk (graded n B N X) = ∑ j ∈ range (n + 1), (rk (lift B j (X j)) - rk (B (j + 1))) := by
  rw [← sum_lift b]; exact sum_congr rfl fun j m => by rw [lift_graded b c _ (by grind)]

theorem steps_graded {m} {X : ℕ → ℕ → α} (h : ∀ j, Antitone (X · j)) (t : ∀ j ≤ n, X 0 j = ⊤) (z : ∀ u > m, ∀ j, X u j = ⊥) :
    Steps m fun u => graded n B N (X u) :=
  ⟨fun _ _ l => graded_mono fun j => h j l, eq_of_le_of_rk_le le_top (by
    rw [rk_graded b c, ← sum_lift b ⊤]; exact sum_le_sum fun j m => by rw [t j (by grind)]),
    fun l => rk_eq_zero.1 (by simp [rk_graded b c, z _ l, lift])⟩

variable (m : Steps n μ)
include m

theorem steps_rest : Steps (2 * n) (rest n B N μ) :=
  steps_graded b c (fun _ _ _ l => m.anti (by omega)) (fun j l => by simp [Nat.sub_eq_zero_of_le l, m.top]) fun _ _ _ => m.bot (by omega)

theorem le_score_rest_graded (Y) : score n μ Y - score n B Y + n * rk Y ≤ score (2 * n) (rest n B N μ) (graded n B N fun _ => Y) := by
  refine le_trans (le_of_eq ?_) (sum_le_sum (f := fun u => rk (graded n B N fun j => μ (u + j - n) ⊓ Y)) fun u _ =>
    rk_mono (le_inf (graded_mono fun _ => inf_le_left) (graded_mono fun _ => inf_le_right)))
  simp only [rk_graded b c]
  rw [sum_comm, sum_congr rfl fun j l => sum_shift (φ := fun s => rk (lift B j (μ s ⊓ Y)) - rk (B (j + 1))) (fun s l => by simp [m.bot l, lift])
    (mem_range_succ_iff.1 l), sum_add_distrib, sum_comm]
  simp only [sum_lift b, sub_mul, m.top, top_inf_eq]; rw [sum_sub_distrib, sum_mul_lift b, ← mul_sum, sum_lift b, score]; ring

theorem score_rest_le_add_net_sub (Y) : score (2 * n) (rest n B N μ) Y ≤ (n + 1) * rk Y + (net n μ (cumulativeSteps n fun j => lift B (j - 1) Y) - net n μ B) := by
  have := RankLattice.isModular (α := α)
  have le (j) : lift B j Y ≤ B j := sup_le inf_le_right (b.anti j.le_succ)
  have ge (j) : B (j + 1) ≤ lift B j Y := le_sup_right
  have h u : rk (rest n B N μ u ⊓ Y) ≤ ∑ j ∈ range (n + 1), (rk (μ (u + j - n) ⊓ lift B j Y) - rk (μ (u + j - n) ⊓ B (j + 1))) := by
    rw [← sum_lift b]; refine sum_le_sum fun j l => ?_
    have e := rk_lift b j (μ (u + j - n) ⊓ lift B j Y)
    rw [inf_assoc, inf_assoc, inf_eq_left.2 (le j), inf_eq_right.2 (ge j)] at e
    rw [← e]; gcongr
    refine (le_inf (sup_le_sup_right (inf_le_inf_right _ inf_le_left) _) (sup_le_sup_right (inf_le_inf_right _ inf_le_right) _) :
      _ ≤ lift B j (rest n B N μ u) ⊓ lift B j Y).trans ?_
    rw [rest, lift_graded b c _ (by grind), lift, sup_comm, sup_inf_assoc_of_le _ (ge j), sup_comm, inf_right_comm]; rfl
  grw [score, h, sum_comm, sum_congr rfl fun j l => sum_shift (φ := fun s => rk (μ s ⊓ lift B j Y) - rk (μ s ⊓ B (j + 1))) (fun s l => by simp [m.bot l])
    (mem_range_succ_iff.1 l)]
  rw [← sum_lift b Y, mul_sum, net, net, ← sum_sub_distrib, sum_range_succ, sum_range_succ, add_right_comm, ← sum_add_distrib]
  refine add_le_add (sum_le_sum fun j l => ?_) ?_
  · rw [cumulativeSteps_eq (X := fun j => lift B (j - 1) Y) (fun _ _ _ => sup_le_sup (inf_le_inf_left _ (b.anti (by omega))) (b.anti (by omega))) (by simp) (mem_range.1 l)]
    simp only [m.top, top_inf_eq, score, sum_sub_distrib, Nat.succ_sub_one]; linarith
  · simpa [b.bot n.lt_succ_self, add_mul, score] using (score_le_mul_rank n μ (lift B n Y)).trans (le_add_of_nonneg_right (rk_nonneg (lift B n Y)))

end FiniteCoverTheory.Shadows.Fit
