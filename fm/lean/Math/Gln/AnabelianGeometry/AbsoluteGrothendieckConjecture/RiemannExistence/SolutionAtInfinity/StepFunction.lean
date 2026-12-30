import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Basic

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.SolutionAtInfinity
open Filter Topology
noncomputable section
variable {G : Type} [Group G]

def stp {m : ℕ} (x : Fin m → ℝ) (g : Fin m → G) (t : ℝ) : G :=
  (List.ofFn fun i : Fin m => if x i < t then (g i)⁻¹ else 1).prod

theorem prod_le : ∀ (m : ℕ) (h : Fin m → G) (i : Fin m),
    (List.ofFn fun j : Fin m => if j ≤ i then h j else 1).prod =
      (List.ofFn fun j : Fin m => if j < i then h j else 1).prod * h i
  | 0, _, i => i.elim0
  | m + 1, h, i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [List.ofFn_succ, Fin.succ_ne_zero]
    · have := prod_le m (fun j => h j.succ) k
      simp only [List.ofFn_succ, List.prod_cons, Fin.succ_le_succ_iff, Fin.succ_lt_succ_iff, Fin.zero_le,
        Fin.succ_pos, if_true, this, mul_assoc]

variable {m : ℕ} {x : Fin m → ℝ}

theorem stepFunction_congr (g : Fin m → G) {t t0 : ℝ} (h : ∀ i : Fin m, x i < t ↔ x i < t0) : stp x g t = stp x g t0 := by
  unfold stp
  simp only [h]

theorem stp_eq_one_of_le (g : Fin m → G) {t : ℝ} (h : ∀ i : Fin m, t ≤ x i) : stp x g t = 1 := by
  unfold stp
  simp [fun i => not_lt.2 (h i)]

theorem stp_eq_prod_inv_of_lt (g : Fin m → G) {t : ℝ} (h : ∀ i : Fin m, x i < t) :
    stp x g t = (List.ofFn fun i : Fin m => (g i)⁻¹).prod := by
  unfold stp
  simp only [h, if_true]

theorem ev_iff (x : Fin m → ℝ) (t0 : ℝ) : ∀ᶠ t in 𝓝 t0, ∀ i : Fin m, x i ≠ t0 → (x i < t ↔ x i < t0) := by
  rw [eventually_all]
  intro i
  rcases lt_trichotomy (x i) t0 with h | h | h
  · filter_upwards [lt_mem_nhds h] with t ht _ using iff_of_true ht h
  · exact Eventually.of_forall fun t hn => absurd h hn
  · filter_upwards [gt_mem_nhds h] with t ht _ using iff_of_false (not_lt.2 ht.le) (not_lt.2 h.le)

theorem stp_eventually_eq_of_ne (g : Fin m → G) {t0 : ℝ} (h : ∀ i : Fin m, x i ≠ t0) : ∀ᶠ t in 𝓝 t0, stp x g t = stp x g t0 := by
  filter_upwards [ev_iff x t0] with t ht using stepFunction_congr g fun i => ht i (h i)

theorem stp_eventually_jump_at (hx : StrictMono x) (g : Fin m → G) (i : Fin m) :
    ∀ᶠ t in 𝓝 (x i), (if t ≤ x i then stp x g t else stp x g t * g i) = stp x g (x i) := by
  filter_upwards [ev_iff x (x i)] with t ht
  split_ifs with hc
  · refine stepFunction_congr g fun j => ?_
    by_cases hj : x j = x i
    · rw [hj]
      exact iff_of_false (not_lt.2 hc) (lt_irrefl _)
    · exact ht j hj
  · have h1 : ∀ j : Fin m, x j < t ↔ j ≤ i := fun j => by
      by_cases hj : j = i
      · subst hj
        exact iff_of_true (not_le.1 hc) le_rfl
      · rw [ht j (fun e => hj (hx.injective e)), hx.lt_iff_lt]
        exact ⟨le_of_lt, fun e => lt_of_le_of_ne e hj⟩
    unfold stp
    simp only [h1, hx.lt_iff_lt]
    rw [prod_le, inv_mul_cancel_right]

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.SolutionAtInfinity
