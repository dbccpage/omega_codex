import Gln.GaussianModel.FiniteCovers.Shadows.Grading.BoundedSteps
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Lattice

noncomputable section
namespace FiniteCoverTheory.Shadows.Grading
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Finset
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : GaussianFoundations.Flag α} {η R e : ℝ} {m n i : ℕ} {A B X : α} {W N Y Y' : ℕ → α}
  {s : ℕ → ℝ} {t : ℕ → ℕ → ℝ} {P : α → Prop}

theorem induce_val (Q : Between A B) : induce A B Q.1 = Q := by ext; simp [inf_eq_left.2 Q.le, Q.ge]

theorem induce_inf_of_le (h : A ⊓ B ≤ X) (Y : α) : induce A B (X ⊓ Y) = induce A B X ⊓ induce A B Y := by
  have := RankLattice.isModular (α := α)
  have l : A ⊓ B ≤ X ⊓ B := le_inf h inf_le_right
  ext
  simp only [val_induce, Between.val_inf]
  rw [sup_eq_left.2 l, ← inf_sup_assoc_of_le _ l, inf_inf_distrib_right X Y B]

theorem meanOn_induce (l : A ≤ B) (y : GaussianFoundations.Flag α) (Q : Between A B) : (y.map (induce A B)).meanOn Q = y.meanOn Q.1 - y.meanOn A :=
  (integrates_meanOn _ Q).unique ((y.integrates_meanOn Q.1).sub (y.integrates_meanOn A)) fun t => by
    have k := congrArg rk (induce_inf_of_le Q.ge (y t))
    rw [induce_val, rk_induce l, inf_comm Q.1, inf_assoc, inf_assoc, inf_eq_left.2 Q.le, inf_eq_right.2 ((le_inf le_rfl l).trans Q.ge)] at k
    rw [map_apply, inf_comm, ← k, Between.rk_def, inf_eq_left.2 l]; split <;> ring

abbrev piece (W : ℕ → α) (i : ℕ) := induce (W i) (W (i + 1))

def gr (W N : ℕ → α) (n : ℕ) (Y : ℕ → α) : α := (range n).sup fun i => (piece W i (Y i)).1 ⊓ N i

def defect (W N : ℕ → α) (n : ℕ) : ℝ := ∑ i ∈ range n, (rk (W i ⊓ N i) + (rk (⊤ : α) - rk (W i ⊔ N i)))

def common (W : ℕ → α) (n : ℕ) (Y : ℕ → α) (X : α) : ℝ := ∑ i ∈ range n, rk (piece W i (Y i) ⊓ piece W i X)

theorem gr_mono (l : Y ≤ Y') : gr W N n Y ≤ gr W N n Y' := sup_mono_fun fun i _ => inf_le_inf_right _ ((piece W i).mono (l i))

theorem defect_nonneg : 0 ≤ defect W N n := sum_nonneg fun _ _ => add_nonneg (rk_nonneg _) (sub_nonneg.2 (rk_le_top _))

theorem common_top : common W n Y ⊤ = ∑ i ∈ range n, rk (piece W i (Y i)) := by simp [common]

theorem rk_gr_le : rk (gr W N n Y) ≤ common W n Y ⊤ + defect W N n := by
  rw [common_top]
  induction n with
  | zero => simp [gr, defect]
  | succ n ih =>
    simp only [gr, defect, sum_range_succ] at ih ⊢
    rw [range_add_one, sup_insert]
    have k := rectangle (piece W n (Y n)).ge (le_top (a := N n))
    simp only [inf_top_eq] at k
    refine (rk_sup_le _ _).trans ?_
    linarith [rk_le_top (W n ⊔ N n), Between.rk_def (piece W n (Y n)), rk_mono (inf_le_inf_right (N n) (inf_le_left (a := W n) (b := W (n + 1))))]

theorem excess_piece_le₃ (l : W i ≤ W (i + 1)) (m : i ∈ range n) : exc (piece W i (Y i)) (piece W i (gr W N n Y)) ≤ rk (⊤ : α) - rk (W i ⊔ N i) := by
  have k : (piece W i (Y i)).1 ⊓ N i ≤ gr W N n Y := Finset.le_sup (f := fun i => (piece W i (Y i)).1 ⊓ N i) m
  generalize piece W i (Y i) = Q at k
  have k := rk_mono (le_inf (((piece W i).mono inf_le_left).trans (induce_val Q).le) ((piece W i).mono k))
  rw [rk_induce l, inf_eq_left.2 (inf_le_of_left_le Q.le), inf_right_comm, inf_eq_right.2 ((le_inf le_rfl l).trans Q.ge)] at k
  rw [excess_eq_rank_sub_rank_inf₂, Between.rk_def Q, inf_eq_left.2 l]
  linarith [rk_sup_add_inf Q.1 (N i), rk_sup_add_inf (W i) (N i), rk_le_top (Q.1 ⊔ N i)]

section
variable (h : Flag.Chain P W n)
include h

theorem sum_rk (X : α) : ∑ i ∈ range n, rk (piece W i X) = rk X := by simpa using h.grades.rk_eq X

theorem sum_excess_le_defect : ∑ i ∈ range n, exc (piece W i (Y i)) (piece W i (gr W N n Y)) ≤ defect W N n :=
  sum_le_sum fun i m => (excess_piece_le₃ (h.mono i.le_succ) m).trans (le_add_of_nonneg_left (rk_nonneg _))

theorem le_rk_gr : common W n Y ⊤ ≤ rk (gr W N n Y) + defect W N n := by
  grw [common_top, ← sum_excess_le_defect h (Y := Y), ← sum_rk h (gr W N n Y), ← sum_add_distrib]
  exact sum_le_sum fun i _ => rk_le_rk_add_excess ..

theorem rk_gr_inf_le (X : α) : rk (gr W N n Y ⊓ X) ≤ common W n Y X + 2 * defect W N n := by
  have k (G : α) (i) : rk (piece W i (G ⊓ X)) ≤
      rk (piece W i (Y i) ⊓ piece W i X) + (exc (piece W i (Y i)) (piece W i G) + rk (piece W i G) - rk (piece W i (Y i))) := by
    rw [← excess_swap₂]
    exact (rk_mono ((piece W i).inf_le G X)).trans ((rk_le_rk_add_excess ..).trans (add_le_add le_rfl (excess_inf_right_le ..)))
  have k := sum_le_sum (s := range n) fun i _ => k (gr W N n Y) i
  simp only [sum_add_distrib, sum_sub_distrib, sum_rk h, ← common_top] at k
  rw [common]; linarith [sum_excess_le_defect h (N := N) (Y := Y), rk_gr_le (W := W) (N := N) (n := n) (Y := Y)]

theorem common_le (X : α) : common W n Y X ≤ rk (gr W N n Y ⊓ gr W N n fun _ => X) + defect W N n := by
  have k := le_rk_gr h (N := N) (Y := fun i => (piece W i (Y i) ⊓ piece W i X).1)
  simp only [common_top, gr, induce_val] at k
  exact k.trans (add_le_add (rk_mono (le_inf (sup_mono_fun fun _ _ => inf_le_inf_right _ inf_le_left)
    (sup_mono_fun fun _ _ => inf_le_inf_right _ inf_le_right))) le_rfl)

end

structure Cuts (η R : ℝ) (m n : ℕ) (s : ℕ → ℝ) (t : ℕ → ℕ → ℝ) (z : GaussianFoundations.Flag α) (W : ℕ → α) : Prop where
  pos : 0 < η
  big : 0 < R
  length : m * η = 2 * R
  near (i : ℕ) : ∃ c, c - η ≤ s (i + 1) ∧ s i ≤ c + η ∧ ∀ u : ℕ, t u i ∈ Set.Icc (c - R + u * η) (c - R + (u + 1) * η)
  eq (i : ℕ) : W i = z (s i)
  chain : Flag.Chain (fun _ => True) W n

def gain (y z : GaussianFoundations.Flag α) (W : ℕ → α) (n : ℕ) (X : α) : ℝ :=
  ∑ i ∈ range n, ((y.map (piece W i)).meanOn (piece W i X) - (z.map (piece W i)).meanOn (piece W i X))

namespace Cuts
variable (h : Cuts η R m n s t z W)
include h

theorem map {β : Type*} [Lattice β] [BoundedOrder β] [RankLattice β] (f : Map α β) : Cuts η R m n s t (z.map f) fun i => f (W i) :=
  ⟨h.pos, h.big, h.length, h.near, fun i => congrArg f (h.eq i), fun _ _ l => f.mono (h.chain.mono l), by simp [h.chain.bot],
    by simp [h.chain.top], fun _ => trivial⟩

theorem mono (i) : Monotone (t · i) :=
  let ⟨_, _, _, k⟩ := h.near i; monotone_nat_of_le_succ fun u => (k u).2.trans (by simpa using (k (u + 1)).1)

theorem le_gain (y : GaussianFoundations.Flag α) (X : α) : y.meanOn X - z.meanOn X ≤ gain y z W n X := by
  have a := h.chain.grades.meanOn_le y X
  have b := (h.chain.grades.integrates_meanOn z X).unique .zero fun τ => by
    rw [sub_eq_zero, ← sum_rk h.chain (z τ ⊓ X)]
    refine sum_congr rfl fun i _ => ?_
    obtain l | l := le_total τ (s i)
    · rw [one_mul, induce_inf_of_le (inf_le_of_left_le ((h.eq i).trans_le (z.antitone l)))]
    · rw [one_mul, induce_inf (h.chain.mono i.le_succ) (.inl ((z.antitone l).trans (h.eq i).ge))]
  simp only [one_mul] at a b
  rw [gain, sum_sub_distrib]; linarith

theorem gain_top (y : GaussianFoundations.Flag α) : gain y z W n ⊤ = y.mean - z.mean := by
  simp [gain, ← h.chain.grades.mean y, ← h.chain.grades.mean z, meanOn_top]

theorem gain_nonpos (k : Nullstellensatz.IsShadow P y.meanOn z) (lat : IsLat P) (x : P X) : gain y z W n X ≤ 0 := by
  have w (i) : P (W i) := h.eq i ▸ k.mem _
  refine sum_nonpos fun i _ => ?_
  have l := h.chain.mono i.le_succ
  rw [meanOn_induce l, meanOn_induce l, sub_nonpos]
  exact sub_le_sub (k.le (lat.sup (lat.inf x (w _)) (lat.inf (w _) (w _)))) (by rw [h.eq, k.eq])

variable (top : rk (⊤ : α) = 1) (error : 3 * η + d2 y z ^ 2 / (4 * R) ≤ e)
include top error

theorem abs_gain (X : α) : |gain y z W n X - (η * ∑ u ∈ range m, common W n (fun i => y (t u i)) X - R * rk X)| ≤ e := by
  simp only [gain, common]
  rw [sum_comm, ← sum_rk h.chain X, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun i => 3 * η * rk (piece W i ⊤) + d2 (y.map (piece W i)) (z.map (piece W i)) ^ 2 / (4 * R))
    fun i _ => ?_).trans (le_trans ?_ error))
  · obtain ⟨c, lo, hi, k⟩ := h.near i
    rw [Map.top]
    refine abs_sub_sum_le (y.map (piece W i)) (lawSupportedIn_Icc_iff.2 ⟨Between.ext ?_, fun τ l => Between.ext ?_⟩) h.pos.le h.big h.length k _
    · simp [inf_eq_right.2 ((h.eq _).trans_le (z.antitone lo))]
    · exact sup_eq_right.2 (inf_le_inf_right _ ((z.antitone (hi.trans l.le)).trans (h.eq i).ge))
  · have := h.big
    rw [sum_add_distrib, ← mul_sum, sum_rk h.chain, top, mul_one, ← sum_div]; gcongr
    simpa using h.chain.grades.d2_sq_le y z

theorem shadow (k : Nullstellensatz.IsShadow P y.meanOn z) (lat : IsLat P) (c : ∀ i, IsCompl (W i) (N i)) (x : P X) :
    η * ∑ u ∈ range m, (rk (gr W N n (fun i => y (t u i)) ⊓ X) - rk (gr W N n fun i => y (t u i)) * rk X) ≤ 2 * e := by
  have d : defect W N n = 0 := sum_eq_zero fun i _ => by simp [(c i).inf_eq_bot, (c i).sup_eq_top]
  have a := mul_le_mul_of_nonneg_left (sum_le_sum (s := range m) fun u _ => rk_gr_inf_le h.chain (N := N) (Y := fun i => y (t u i)) X) h.pos.le
  have b := mul_le_mul_of_nonneg_left (sum_le_sum (s := range m) fun u _ => le_rk_gr h.chain (N := N) (Y := fun i => y (t u i))) h.pos.le
  simp only [d, mul_zero, add_zero] at a b
  have f := h.abs_gain top error ⊤
  rw [h.gain_top, k.mean, meanOn_top, top] at f
  rw [sum_sub_distrib, ← sum_mul]
  linarith [h.gain_nonpos k lat x, neg_le_of_abs_le (h.abs_gain top error X), mul_le_mul_of_nonneg_right b (rk_nonneg X),
    mul_le_mul_of_nonneg_right (le_of_abs_le f) (rk_nonneg X), mul_le_mul_of_nonneg_left ((rk_le_top X).trans top.le) ((abs_nonneg _).trans f)]

theorem le_sum (k : z.mean = y.mean) (N : ℕ → α) (X : α) : y.meanOn X - z.meanOn X ≤
    η * ∑ u ∈ range m, (rk (gr W N n (fun i => y (t u i)) ⊓ gr W N n fun _ => X) - rk (gr W N n fun i => y (t u i)) * rk (gr W N n fun _ => X)) +
      2 * e + 5 * R * defect W N n := by
  have a := mul_le_mul_of_nonneg_left (sum_le_sum (s := range m) fun u _ => common_le h.chain (N := N) (Y := fun i => y (t u i)) X) h.pos.le
  have b := mul_le_mul_of_nonneg_left (sum_le_sum (s := range m) fun u _ => rk_gr_le (W := W) (N := N) (n := n) (Y := fun i => y (t u i))) h.pos.le
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at a b
  have f := h.abs_gain top error ⊤
  rw [h.gain_top, k, top] at f
  have l : m * η * defect W N n = 2 * R * defect W N n := by rw [h.length]
  have b : η * ∑ u ∈ range m, rk (gr W N n fun i => y (t u i)) ≤ R + (e + 2 * R * defect W N n) := by linarith [neg_le_of_abs_le f]
  have c := rk_gr_le (W := W) (N := N) (n := n) (Y := fun _ => X)
  rw [common_top, sum_rk h.chain] at c
  have p : 0 ≤ e + 2 * R * defect W N n := add_nonneg ((abs_nonneg _).trans f) (mul_nonneg (by linarith [h.big]) defect_nonneg)
  rw [sum_sub_distrib, ← sum_mul]
  generalize (gr W N n fun _ => X) = G at *
  linarith [h.le_gain y X, le_of_abs_le (h.abs_gain top error X), mul_le_mul_of_nonneg_right b (rk_nonneg G), mul_le_mul_of_nonneg_left c h.big.le,
    mul_le_mul_of_nonneg_left ((rk_le_top G).trans top.le) p]

end Cuts
end FiniteCoverTheory.Shadows.Grading
