import Gln.GaussianModel.FiniteCovers.Probes.Flags

noncomputable section
namespace FiniteCoverTheory.Probes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules MeasureTheory Set Filter

variable {Z : Flow} {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {W : ℕ → α} {n : ℕ} {X Y : α} {f g : ℕ → ℝ}

def piece (W : ℕ → α) (X : α) (i : ℕ) : ℝ := rk (X ⊓ W (i + 1)) - rk (X ⊓ W i)

def surplus (n : ℕ) (f g : ℕ → ℝ) : ℝ := ∑ i ∈ .range n, max (f i - g i) 0

theorem surplus_triangle (n) (f g h : ℕ → ℝ) : surplus n f h ≤ surplus n f g + surplus n g h := by
  simp only [surplus, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => by grind

theorem surplus_le {e : ℕ → ℝ} (p : ∀ i, 0 ≤ e i) (l : ∀ i, f i - g i ≤ e i) : surplus n f g ≤ ∑ i ∈ .range n, e i :=
  Finset.sum_le_sum fun i _ => max_le (l i) (p i)

theorem sum_abs_sub (e : ∑ i ∈ .range n, f i = ∑ i ∈ .range n, g i) : ∑ i ∈ .range n, |g i - f i| = 2 * surplus n f g := by
  have a (i) : |g i - f i| = 2 * max (f i - g i) 0 + (g i - f i) := by grind
  simp only [a, Finset.sum_add_distrib, Finset.sum_sub_distrib, e, sub_self, add_zero, surplus, Finset.mul_sum]

theorem sum_piece (a : W 0 = ⊥) (b : W n = ⊤) (X : α) : ∑ i ∈ .range n, piece W X i = rk X :=
  (Finset.sum_range_sub (fun i => rk (X ⊓ W i)) n).trans (by simp [a, b])

theorem piece_mono (m : Monotone W) (l : X ≤ Y) (i) : piece W X i ≤ piece W Y i := by
  simp only [piece]; linarith [rectangle l (m i.le_succ)]

theorem piece_eq (m : Monotone W) (X i) : piece W X i = exc (X ⊓ W (i + 1)) (W i) := by rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (m i.le_succ)]; rfl

theorem surplus_piece_le (m : Monotone W) (a : W 0 = ⊥) (b : W n = ⊤) (X Y : α) : surplus n (piece W X) (piece W Y) ≤ exc X Y :=
  (surplus_le (e := fun i => piece W (X ⊔ Y) i - piece W Y i) (fun i => sub_nonneg.2 (piece_mono m le_sup_right i))
    fun i => sub_le_sub_right (piece_mono m le_sup_left i) _).trans_eq (by rw [Finset.sum_sub_distrib, sum_piece a b, sum_piece a b, exc])

theorem sum_abs_le {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {u : ι → ℝ} {g : ℝ → ℝ} {v : ℝ} (h : ∀ i, Integrates (f i) (u i)) (k : Integrates g v)
    (l : ∀ t, ∑ i ∈ s, |f i t| ≤ g t) : ∑ i ∈ s, |u i| ≤ v :=
  (Finset.sum_le_sum fun i _ => (h i).2 ▸ abs_integral_le_integral_abs).trans ((Integrates.sum s fun i => ⟨(h i).1.abs, rfl⟩).le k l)

theorem integrates_Ioc {a b : ℝ} (l : a ≤ b) (c : ℝ) : Integrates ((Ioc a b).indicator fun _ => c) ((b - a) * c) :=
  ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc, by simp [l]⟩

theorem integrates_rk_shift (y : GaussianFoundations.Flag α) (c : ℝ) : Integrates (fun t => rk (y t) - rk (y (t + c))) (rk (⊤ : α) * c) :=
  (integrates_rk_sub y (y.shift (-c))).congr (by simp) (by simp)

theorem dist_const (y : GaussianFoundations.Flag α) (c : ℝ) : dist y (const c) = (y.comp _ (.max c)).mean - (y.comp _ (.min c)).mean := by
  rw [Flag.dist_def, integral_joint_const y c fun p => |p.1 - p.2|, mean_comp, mean_comp,
    ← integral_sub (((Score.max c).memLp y).integrable one_le_two) (((Score.min c).memLp y).integrable one_le_two)]
  congr 1 with x; grind

theorem dist_induce_const {A B : α} (l : A ≤ B) (y : GaussianFoundations.Flag α) (c : ℝ) : dist (y.map (induce A B)) (const c) =
    (y.comp _ (.max c)).meanOn B - (y.comp _ (.max c)).meanOn A - ((y.comp _ (.min c)).meanOn B - (y.comp _ (.min c)).meanOn A) := by
  rw [dist_const, ← Flag.map_comp, ← Flag.map_comp, mean_induce l, mean_induce l]

theorem pair_le_graded (m : Monotone W) (a : W 0 = ⊥) (b : W n = ⊤) {V : GaussianFoundations.Flag α} {c : ℝ} (s : V.LawSupportedIn (Icc (-c) c)) (y : GaussianFoundations.Flag α) (x : ℕ → ℝ) :
    pair V y ≤ ∑ i ∈ .range n, x i * (V.meanOn (W (i + 1)) - V.meanOn (W i)) + c * ∑ i ∈ .range n, dist (y.map (induce (W i) (W (i + 1)))) (const (x i)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ((grades_chain m a b).pair_le V y).trans (Finset.sum_le_sum fun i _ => ?_)
  have := le_of_abs_le (abs_pair_sub (s.map (induce (W i) (W (i + 1)))) (y.map (induce _ _)) (const (x i)))
  rw [pair_const_right, mean_induce (m i.le_succ)] at this; linarith

variable {K : (Z → ℝ) → α} {ψ : Z → ℝ} {w : ℝ} {P : α → Prop} {τ : Z → GaussianFoundations.Flag α}

theorem sum_dist_induce (h : Fibred K ψ w P) (c : CellIn P τ) (m : Monotone W) (p : ∀ i, P (W i)) (x : ℕ → ℝ) (n) :
    ∑ i ∈ .range n, dist ((cellFlag K ψ τ).map (induce (jet _ (W i)) (jet _ (W (i + 1))))) (const (x i)) =
      meanOver ψ fun z => ∑ i ∈ .range n, dist ((τ z).map (induce (W i) (W (i + 1)))) (const (x i)) := by
  have e {φ} (s : Score φ) (i) : ((cellFlag K ψ τ).comp φ s).meanOn (jet _ (W i)) = meanOver ψ fun z => ((τ z).comp φ s).meanOn (W i) := by
    rw [← h.cellFlag_comp c, ← h.meanOn_cellFlag ⟨c.stepwise.comp (·.comp φ s), fun z => (c.isIn z).comp h.lat s⟩ (.const (W i)) fun _ => p i, h.cellwise_const]
    congr 1; ext; simp
  have sub (F G : GaussianFoundations.Flag α → ℝ) := meanOver_sub h.profile (c.stepwise.comp F) (c.stepwise.comp G)
  rw [meanOver]; simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => (c.stepwise.comp fun y => dist (y.map (induce (W i) (W (i + 1)))) (const (x i))).integrable h.profile.profile.integrable,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have d {φ} (s : Score φ) := sub (fun y => (y.comp φ s).meanOn (W (i + 1))) fun y => (y.comp φ s).meanOn (W i)
  rw [← meanOver, dist_induce_const ((jet _).mono (m i.le_succ))]; simp only [dist_induce_const (m i.le_succ), e, ← d]
  exact (sub (fun y => (y.comp _ (.max (x i))).meanOn (W (i + 1)) - (y.comp _ (.max (x i))).meanOn (W i))
    fun y => (y.comp _ (.min (x i))).meanOn (W (i + 1)) - (y.comp _ (.min (x i))).meanOn (W i)).symm

end FiniteCoverTheory.Probes
