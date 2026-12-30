import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.Basic
import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.RandomPoint
import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.Compactness

open Filter Topology Finset Function

theorem IsClosed.zero_mem_of_update_mem {α : Type} [DecidableEq α] {S : Set (α → ℝ)} {d : α → α}
    (closed : IsClosed S) {c : ℝ} (hc : 0 ≤ c) (top : (fun _ => c) ∈ S)
    (half : ∀ x ∈ S, 0 ≤ x → ∀ v, update x v (x (d v) / 2) ∈ S) : 0 ∈ S := by
  obtain ⟨x, -, minimal⟩ := ((isCompact_Icc (a := 0)).inter_right closed).exists_le_minimal
    (x := fun _ => c) ⟨⟨fun _ => hc, le_rfl⟩, top⟩
  obtain ⟨⟨nonneg, le_top⟩, mem⟩ := minimal.prop
  have halved (v) : x v ≤ x (d v) / 2 := by
    by_contra! lt
    let y := update x v (x (d v) / 2)
    have le : y ≤ x := update_le_self_iff.2 lt.le
    have pos : 0 ≤ y := le_update_iff.2 ⟨div_nonneg (nonneg _) zero_le_two, fun w _ => nonneg w⟩
    have ge : x ≤ y := minimal.le_of_le ⟨⟨pos, le.trans le_top⟩, half x mem nonneg v⟩ le
    exact lt.not_ge (by simpa [y] using ge v)
  have small (n : ℕ) (v) : x v ≤ c / 2 ^ n := by
    induction n generalizing v with
    | zero => simpa using le_top v
    | succ n ih => grw [halved, ih, div_div, pow_succ]
  have limit := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop c
  exact le_antisymm (fun v => ge_of_tendsto' limit (small · v)) nonneg ▸ mem

namespace Tensor.Functional

open RandomPoint

variable {O : Type} [NormedDomain O] {ν : Seminorm ℝ Plane} {e C : Plane → ℝ} {c : ℝ}
  {U : Set (Classes O Plane × ℝ)}

theorem exists_dist_le_half {f : Functional O Plane} {v : Plane}
    (near : ∀ p, f.dist p (p + v) ≤ c) :
    ∃ g : Functional O Plane, (∀ T y, f T ≤ y → f.comap (· + v) T ≤ y → g T ≤ y) ∧
      (∀ p q, g.dist p q ≤ (f.dist p q + f.dist (p + v) (q + v)) / 2) ∧
      (∀ p q, f.dist p q ≤ g.dist p q + c) ∧
      ∀ p, g.dist p (p + v) ≤ f.dist p (p + (2 : ℝ) • v) / 2 := by
  obtain ⟨E, rfl, segment⟩ := f.exists_isGeodesic
  have half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  let m (p : Plane) := along p (p + v) (1 / 2)
  have middle (p) : E.IsBetween (1 / 2) (of p) (m p) (of (p + v)) := by
    simpa only [along_zero, along_one] using (segment _ _).isBetween half
  have moved (p) : E.dist (of p) (m p) ≤ 1 / 2 * c := by grw [(middle p).left, ← dist_comap, near]
  refine ⟨E.comap m, fun T y start stop => ?value, fun p q => ?mean, fun p q => ?long,
    fun p => ?halved⟩
  case value =>
    rw [comap_comap] at stop
    grw [E.comap_le_of_isBetween T half middle,
      Real.geom_mean_le_arith_mean2_weighted (by norm_num) half.1 (nonneg ..) (nonneg ..) (by simp)]
    linarith!
  case mean =>
    grw [dist_comap, E.dist_le_of_isBetween half (middle p) (middle q)]
    simp only [dist_comap]
    linarith
  case long =>
    grw [dist_comap, dist_comap, E.dist_triangle _ (m q), E.dist_triangle _ (m p), moved,
      E.dist_comm _ (of q), moved]
    linarith
  case halved =>
    have backwards : E.IsBetween (1 / 2) (of (p + v)) (m p) (of p) := by
      constructor <;> rw [E.dist_comm, E.dist_comm (of (p + v))] <;>
        linarith [(middle p).left, (middle p).right]
    grw [dist_comap, E.dist_le_of_isBetween half backwards (middle (p + v)), dist_self, dist_comap,
      two_smul, add_assoc]
    linarith

variable (ν U e C) in
def IsLong : Prop := ∀ (B : Type) [Fintype B] [Nonempty B] (p w : B → Plane),
  ∃ f : Functional O Plane, U ⊆ f.logBounds ∧ (∀ v q, f.dist q (q + v) ≤ ν v + e v) ∧
    ∑ b, (ν (w b) - C (w b)) ≤ ∑ b, f.dist (p b) (p b + w b)

theorem isClosed_setOf_isLong (compact : IsCompact {f : Functional O Plane | U ⊆ f.logBounds}) :
    IsClosed {x : (Plane → ℝ) × (Plane → ℝ) | IsLong ν x.1 x.2 U} := by
  simp only [IsLong, Set.ofPred_forall]
  refine isClosed_iInter fun B => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun p => isClosed_iInter fun w => ?_
  refine IsClosed.relPreimage_of_isCompact (α := (Plane → ℝ) × (Plane → ℝ))
    (s := {y | (∀ v q, y.2.dist q (q + v) ≤ ν v + y.1.1 v) ∧
      ∑ b, (ν (w b) - y.1.2 (w b)) ≤ ∑ b, y.2.dist (p b) (p b + w b)}) ?_ compact
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun v => isClosed_iInter fun q =>
    isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

section Moves

variable (invariant : ∀ q ∈ U, ∀ a, (.push (· + a) q.1, q.2) ∈ U)
include invariant

theorem IsLong.update_loss (h : IsLong ν e C U) (v) :
    IsLong ν e (update C v (C ((2 : ℝ) • v) / 2)) U := by
  intro B _ _ p w
  classical
  let w' (b) := if w b = v then (2 : ℝ) • v else w b
  let others := univ.filter (w · ≠ v)
  obtain ⟨f, below, upper, total⟩ :=
    h (B ⊕ others) (Sum.elim p fun b => p b + v) (Sum.elim w' fun b => w b)
  let g := f.comap (· + v)
  let L := ∑ b, (ν (w b) - update C v (C ((2 : ℝ) • v) / 2) (w b))
  have both := calc L + L
    _ = ∑ b, (ν (w' b) - C (w' b)) + ∑ b ∈ others, (ν (w b) - C (w b)) := by
        simp only [L, others, sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun b _ => ?_
        by_cases eq : w b = v <;> simp [w', eq, map_smul_eq_mul]
        ring
    _ ≤ ∑ b, f.dist (p b) (p b + w' b) + ∑ b ∈ others, f.dist (p b + v) (p b + v + w b) := by
        simpa only [Fintype.sum_sum_type, ← sum_coe_sort others] using! total
    _ ≤ ∑ b, f.dist (p b) (p b + w b) + ∑ b, g.dist (p b) (p b + w b) := by
        simp only [others, sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun b _ => ?_
        by_cases eq : w b = v <;>
          simp [w', g, eq, add_right_comm, two_smul, ← add_assoc, f.dist_triangle]
  obtain long | long := le_or_le_of_add_le_add both
  · exact ⟨f, below, upper, long⟩
  · exact ⟨g, fun q hq => (below (invariant q hq v) :),
      fun w q => by simpa [g, add_right_comm] using upper w (q + v), long⟩

theorem IsLong.update_excess (h : IsLong ν e 0 U) (v) :
    IsLong ν (update e v (e ((2 : ℝ) • v) / 2)) (fun _ => ν v + e v) U := by
  intro B _ _ p w
  obtain ⟨f, below, upper, total⟩ := h B p w
  obtain ⟨g, kept, mean, near, half⟩ := exists_dist_le_half (upper v)
  refine ⟨g, fun q hq => kept _ _ (below hq) (below (invariant q hq v)), fun u q => ?_, ?_⟩
  · obtain rfl | ne := eq_or_ne u v
    · grw [half, upper, map_smul_eq_mul]
      simp [add_div]
    · grw [mean, add_right_comm, upper, upper]
      simp [ne]
  · grw [near, sum_add_distrib] at total
    simpa using total

end Moves

theorem exists_le_logBounds_dist_eq (invariant : ∀ q ∈ U, ∀ a, (.push (· + a) q.1, q.2) ∈ U)
    (short : ∀ f : Functional O Plane, U ⊆ f.logBounds → ∀ v p, f.dist p (p + v) ≤ ν v + c)
    (long : ∀ (B : Type) [Fintype B] [Nonempty B] (p v : B → Plane), ∃ f : Functional O Plane,
      U ⊆ f.logBounds ∧ ∑ b, (ν (v b) - 1) ≤ ∑ b, f.dist (p b) (p b + v b)) :
    ∃ H : Functional O Plane, U ⊆ H.logBounds ∧ ∀ p q, H.dist p q = ν (q - p) := by
  let X := {g : Functional O Plane | U ⊆ g.logBounds}
  have closed : IsClosed X := by
    simp only [X, Set.subset_def, SetLike.mem_coe, mem_logBounds, Set.ofPred_forall]
    repeat refine isClosed_iInter fun _ => ?_
    exact isClosed_le (Functional.continuous_apply _) continuous_const
  have compact := isCompact_of_dist_le closed 0 fun p =>
    ⟨_, fun g below => by simpa using short g below p 0⟩
  have limits := isClosed_setOf_isLong (ν := ν) compact
  have lossless {e c} (hc : 0 ≤ c) (h : IsLong ν e (fun _ => c) U) : IsLong ν e 0 U :=
    have closed : IsClosed {C | IsLong ν e C U} := limits.preimage (.prodMk_right e)
    closed.zero_mem_of_update_mem hc h fun _ h _ => h.update_loss invariant
  have start : IsLong ν (fun _ => |c|) (fun _ => 1) U := fun B _ _ p w => (long B p w).imp
    fun f ⟨below, total⟩ => ⟨below, fun v q => by grw [short f below, le_abs_self c], total⟩
  have exact : IsLong ν 0 0 U :=
    have closed : IsClosed {e | IsLong ν e 0 U} := limits.preimage (.prodMk_left 0)
    closed.zero_mem_of_update_mem (abs_nonneg c) (lossless zero_le_one start) fun e h nonneg v =>
      lossless (add_nonneg (apply_nonneg ν v) (nonneg v)) (h.update_excess invariant v)
  let right (s : Plane × Plane) := {g : Functional O Plane | g.dist s.1 (s.1 + s.2) = ν s.2}
  have finite (J : Finset _) : (X ∩ ⋂ s ∈ J, right s).Nonempty := by
    obtain ⟨g, below, upper, total⟩ := exact (Option J) (·.elim 0 (·.1.1)) (·.elim 0 (·.1.2))
    have each := (sum_eq_sum_iff_of_le fun s _ => by simpa using upper _ _).1
      (total.antisymm' (sum_le_sum fun s _ => by simpa using upper _ _))
    exact ⟨g, below, Set.mem_iInter₂.2 fun s hs => by simpa using! each (some ⟨s, hs⟩) (mem_univ _)⟩
  obtain ⟨H, below, all⟩ := compact.inter_iInter_nonempty right
    (fun _ => isClosed_eq (by fun_prop) continuous_const) finite
  exact ⟨H, below, fun p q => by simpa [right] using Set.mem_iInter.1 all (p, q - p)⟩

end Tensor.Functional
