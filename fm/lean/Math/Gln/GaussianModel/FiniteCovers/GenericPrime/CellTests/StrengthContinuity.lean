import Gln.GaussianModel.FiniteCovers.IsolatedValues.MarkedCombs

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Isolation Set Real Filter Topology Function
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z}

theorem tendsto_mul_tolerance {i : ℕ} (l : i < 8) : Tendsto (fun b : ℕ => (b : ℝ) ^ i * toleranceBound b) atTop (𝓝 0) :=
  (tendsto_pow_div_pow_atTop_zero l).comp tendsto_natCast_atTop_atTop

namespace Strength
variable (c : Comb) {m : Fin c.J → Mark P} {i : Fin c.J} {x x' : Mark P} {ε : ℝ}

def total (m : Fin c.J → Mark P) : ℝ := 𝔼 t : c.Thresholds, (c.marking m t).var

def rounded (i : Fin c.J) (x : Mark P) := cellFlag (P.K (2 * c.b + 2)) (c.tooth i) fun z => bar c.b (x.y z)

theorem cellIn_bar (x : Mark P) : CellIn P.IsSubspaceOfW fun z => bar c.b (x.y z) := ⟨x.stepwise.comp _, fun z => Flag.In.comp (x.inW z) (isLat_class _) _⟩

theorem exists_centred (e : m i = c.free) (t) : ∃ V : GaussianFoundations.Flag _, ‖V‖ ≤ ((c.marking m t).var + 49) / 14 ∧
    ∀ x, c.lean (2 * c.b + 2) (c.marking m t) i x = pair (rounded c i x) V := by
  have f := c.free_tooth (t := t) e le_rfl
  set M := c.marking m t
  refine ⟨(M.on (2 * c.b + 2) (c.tooth i)).shift (-M.mean), ?_, fun x => ?_⟩
  · have : ‖(M.on (2 * c.b + 2) (c.tooth i)).shift (-M.mean)‖ ^ 2 = M.var := by
      rw [Flag.norm_sq, Flag.shift, Flag.integral_comp (f := (· ^ 2)), f.law_on (c.mass_tooth_pos i)]; rfl
    rw [← this]; linarith [sq_nonneg (‖(M.on (2 * c.b + 2) (c.tooth i)).shift (-M.mean)‖ - 7)]
  · have : rounded c i x = bar c.b (cellFlag _ (c.tooth i) x.y) := (c.fibred_tooth P i (by omega)).cellFlag_comp x.cellIn _
    rw [Flag.pair_comm, pair_shift_left, Comb.lean, this]; ring

theorem total_update (x : Mark P) :
    total c (update m i x) = 𝔼 t : c.Thresholds, 𝔼 s, (c.marking (update m i x) (update t i s)).var :=
  (Entropy.Lens.apply (A := fun _ : Fin c.J => Fin (2 * c.b ^ 9)) i).expect_eq _

variable {c}

theorem expect_le (l : total c m ≤ 49) {f g : c.Thresholds → ℝ} {a e : ℝ} (p : 0 ≤ a)
    (h : ∀ t, f t - g t ≤ a * (((c.marking m t).var + 49) / 14) + e) : 𝔼 t, f t - 𝔼 t, g t ≤ 7 * a + e := by
  rw [← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun t _ => h t).trans ?_
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.expect_div, Fintype.expect_const]
  unfold total at l; nlinarith

theorem mass_pos (i) : 0 < c.h i * c.ℓ := mul_pos (c.h_pos i) c.ℓ_pos

theorem sq_le (i) : (c.h i * c.ℓ) ^ 2 ≤ c.h i * c.ℓ / c.b * (2 * (c.b ^ 2 * toleranceBound c.b)) := by
  have b := c.b_pos
  rw [sq]; exact (mul_le_mul_of_nonneg_left (c.mass_le i) (mass_pos i).le).trans_eq (by field_simp)

theorem sum_mass : ∑ i, c.h i * c.ℓ / c.b = 2 := by rw [← Finset.sum_div, c.total, mul_div_cancel_right₀ _ c.b_pos.ne']

theorem total_le (b : c.b ^ 2 * toleranceBound c.b ≤ 1) (h : ∀ i, m i ≠ c.free → ∀ z, c.profile z ≠ 0 → ‖bar c.b ((m i).y z)‖ ≤ 3) : total c m ≤ 49 := by
  have p (i) := (div_pos (mass_pos (c := c) i) c.b_pos).le
  have two (s) : ∑ i ∈ s, c.h i * c.ℓ / c.b ≤ 2 := (Finset.sum_le_univ_sum_of_nonneg p).trans sum_mass.le
  suffices k : ∀ s : Finset (Fin c.J), total c (s.piecewise m fun _ => c.free) ≤ 23 * ∑ i ∈ s, c.h i * c.ℓ / c.b by
    have := k .univ; rw [Finset.piecewise_univ] at this; linarith [two .univ]
  intro s
  induction s using Finset.induction with
  | empty => simpa [total, Comb.strength] using (Comb.strength_free (c := c) (P := P)).le
  | insert i s n ih =>
    rw [Finset.piecewise_insert, Finset.sum_insert n]
    have e : s.piecewise m (fun _ => c.free) i = c.free := by simp [n]
    generalize s.piecewise m _ = k at *
    by_cases f : m i = c.free
    · rw [f, ← e, update_eq_self]; linarith [p i]
    have F := c.fibred_tooth P i (w := 2 * c.b + 2) (by omega)
    have norm : ‖rounded c i (m i)‖ ≤ 3 := le_of_sq_le_sq ((F.norm_cellFlag (cellIn_bar c _)).trans_le (meanOver_le F.profile (c.mass_tooth_pos i)
      ((m i).stepwise.comp (‖bar c.b ·‖ ^ 2)) (.of_forall fun z a => pow_le_pow_left₀ (by simp) (h i f z (Comb.profile_ne (Comb.mem_of_tooth a))) 2))) (by simp)
    have := expect_le (m := k) (by linarith [two s]) (mul_nonneg (p i) zero_le_three) (g := fun t => (c.marking k t).var)
      (f := fun t => 𝔼 s, (c.marking (update k i (m i)) (update t i s)).var) (e := (c.h i * c.ℓ) ^ 2) fun t => by
        obtain ⟨V, l, q⟩ := exists_centred c e t
        have a := (abs_le.1 (c.expect_update (t := t) e le_rfl (m i))).2
        have := (q (m i)).trans_le ((le_abs_self _).trans ((abs_pair_le ..).trans (mul_le_mul norm l (by simp) zero_le_three)))
        linarith [mul_le_mul_of_nonneg_left this (p i)]
    rw [total_update]; unfold total at ih
    linarith [sq_le (c := c) i, mul_le_mul_of_nonneg_left b (p i)]

theorem total_sub_le (e : m i = c.free) (l : total c m ≤ 49) (n : 0 ≤ ε) (h : ∀ z, c.profile z ≠ 0 → d2 (bar c.b (x.y z)) (bar c.b (x'.y z)) ≤ ε) :
    total c (update m i x) - total c (update m i x') ≤ c.h i * c.ℓ / c.b * (7 * ε + 4 * (c.b ^ 2 * toleranceBound c.b)) := by
  have p := (div_pos (mass_pos (c := c) i) c.b_pos).le
  have d : d2 (rounded c i x) (rounded c i x') ≤ ε := (c.fibred_tooth P i (by omega)).d2_cellFlag_le (cellIn_bar c _) (cellIn_bar c _) n
    (.of_forall fun z a => h z (Comb.profile_ne (Comb.mem_of_tooth a)))
  rw [total_update, total_update]
  refine (expect_le l (mul_nonneg p n) (e := 2 * (c.h i * c.ℓ) ^ 2) fun t => ?_).trans (by linarith [sq_le (c := c) i])
  obtain ⟨V, l, q⟩ := exists_centred c e t
  have a (x) := abs_le.1 (c.expect_update (t := t) e le_rfl x)
  simp only [q] at a
  have := (le_abs_self _).trans ((Flag.abs_pair_sub_le _ _ V).trans (mul_le_mul d l (by simp) n))
  linarith [mul_le_mul_of_nonneg_left this p, (a x).2, (a x').1]

end Strength

variable (P)

theorem strength_zero (c : Comb) {m : Mark P} (h : ∀ z, c.profile z ≠ 0 → m.y z = 0) : c.strength m ≤ 8 * c.b ^ 2 * toleranceBound c.b := by
  have key {k : Fin c.J → Mark P} {i} (e : k i = c.free) (t) {x : Mark P} (a : ℝ) (h : ∀ z, c.profile z ≠ 0 → x.y z = Flag.const a) :
      c.lean (2 * c.b + 2) (c.marking k t) i x = 0 := by
    have F := c.fibred_tooth P i (w := 2 * c.b + 2) (by simp)
    rw [Comb.lean, F.cellFlag_congr x.cellIn (Mark.const (P := P) a).cellIn (.of_forall fun z a => h z (Comb.profile_ne (Comb.mem_of_tooth a))), Mark.const,
      F.cellFlag_const, Flag.map_const, bar, Flag.const_comp, pair_const_right, mean_const, F.rk_jets_top (c.mass_tooth_pos i),
      (c.free_tooth e le_rfl).mean_on (c.mass_tooth_pos i)]
    ring
  simpa using c.strength_sub_le 1 m c.free le_rfl (κ := 0) fun i t => by
    rw [key (by simp) t 0 h, key (by simp) t c.b fun _ _ => rfl, sub_self]

open Strength in
theorem strength_near {η : ℝ} (e : 0 < η) : ∃ ε > 0, ∀ᶠ b in atTop, ∀ (c : Comb) (m m' : Mark P), c.b = b →
    (∀ z, c.profile z ≠ 0 → ‖bar b (m.y z)‖ ≤ 2 ∧ d2 (bar b (m.y z)) (bar b (m'.y z)) ≤ ε) → c.strength m ≤ c.strength m' + η := by
  refine ⟨min (η / 22) 1, by positivity, ?_⟩
  have T := tendsto_mul_tolerance (i := 2) (by simp)
  filter_upwards [T.eventually_le_const one_pos, T.eventually_le_const (show 0 < η / 22 by positivity)]
  rintro _ one small c m m' rfl h
  suffices k : ∀ s : Finset (Fin c.J), total c (s.piecewise (fun _ => m) fun _ => m') ≤ c.strength m' + (∑ i ∈ s, c.h i * c.ℓ / c.b) * (η / 2) by
    have := k .univ; rw [Finset.piecewise_univ, sum_mass] at this; exact this.trans_eq (by ring)
  intro s
  induction s using Finset.induction with
  | empty => simp [total, Comb.strength]
  | insert i s n ih =>
    rw [Finset.piecewise_insert, Finset.sum_insert n]
    set k := s.piecewise (fun _ => m) fun _ => m'
    have := total_sub_le (m := update k i c.free) (i := i) (by simp) (total_le one fun j f z p => by
      have ne : j ≠ i := by rintro rfl; simp at f
      rw [update_of_ne ne]
      by_cases a : j ∈ s <;> simp only [k, Finset.piecewise, a, ↓reduceIte]
      · linarith [(h z p).1]
      · linarith [neg_le_of_abs_le (Flag.abs_norm_sub_le (bar c.b (m.y z)) (bar c.b (m'.y z))), h z p, min_le_right (η / 22) 1]) (by positivity) fun z p => (h z p).2
    rw [update_idem, update_idem, show update k i m' = k by simp [k, n]] at this
    nlinarith [div_pos (mass_pos (c := c) i) c.b_pos, min_le_left (η / 22) 1]

end FiniteCoverTheory.Generic
