import Gln.GaussianModel.FiniteCovers.Cells.Defs
import Gln.GaussianModel.FiniteCovers.Cells.LinearFlows
import Mathlib.MeasureTheory.Covering.Vitali

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations MeasureTheory Metric Set
variable {Z : Flow}

namespace Cells

theorem exists_level {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (m : Measurable f) (a : ℝ) {r : ℝ} (p : 0 < r) :
    ∃ s ∈ Ioo a (a + r), ∀ η > 0, μ.real {x | |f x - s| ≤ η} ≤ 10 * μ.real univ / r * η := by
  by_contra! h
  choose! η pos big using h
  have lt (s) (k : s ∈ Ioo a (a + r)) := (big s k).trans_le (measureReal_mono (subset_univ _))
  have M : 0 < μ.real univ :=
    have ⟨s, k⟩ := nonempty_Ioo.2 (lt_add_of_pos_right a p)
    have := pos s k
    lt_of_le_of_lt (by positivity) (lt s k)
  obtain ⟨u, sub, dis, cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (Ioo a (a + r)) id η _
    (fun s k => (le_div_iff₀' (by positivity)).2 (lt s k).le) 4 (by norm_num)
  have c : u.Countable := dis.countable_of_nonempty_interior fun s k => (nonempty_ball.2 (pos s (sub k))).mono ball_subset_interior_closedBall
  have : .ofReal (5 / 4 * μ.real univ / r) * volume (Ioo a (a + r)) ≤ μ univ := calc
    _ ≤ .ofReal (5 / 4 * μ.real univ / r) * ∑' s : u, volume (closedBall s.1 (4 * η s)) := by
      gcongr
      refine (measure_mono fun x k => ?_).trans (measure_biUnion_le _ c fun s => closedBall s (4 * η s))
      obtain ⟨s, m, l⟩ := cov x k
      exact mem_biUnion m (l (mem_closedBall_self (pos x k).le))
    _ ≤ ∑' s : u, μ (f ⁻¹' closedBall s.1 (η s)) := by
      rw [← ENNReal.tsum_mul_left]
      gcongr with s
      rw [Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_of_le_toReal (le_of_eq_of_le (by ring) (big s (sub s.2)).le)
    _ ≤ _ := (measure_biUnion (f := fun s => f ⁻¹' closedBall s (η s)) c (fun _ a _ b n => (dis a b n).preimage f)
      fun _ _ => m measurableSet_closedBall).ge.trans (measure_mono (subset_univ _))
  rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_iff_le_toReal (by finiteness), add_sub_cancel_left,
    div_mul_cancel₀ _ p.ne', ← measureReal_def] at this
  linarith

theorem volume_colours {U : Set Z} (h : ∀ z t, z * Z.real t ∈ U ↔ z ∈ U) (s : Set ℝ) :
    volume (Z.pos ⁻¹' s ∩ U) = volume s * Zeros.haar Z {g | g.1 ∈ U} := by
  rw [← (Zeros.measurePreserving_split Z).measure_preimage_emb (Zeros.split Z).measurableEmbedding, ← Measure.prod_prod]
  congr 1; ext ⟨t, g⟩; simp [Z.real_comm, h]

variable (Z) in
theorem exists_coords [l : Linear Z] : ∃ (J : Type) (_ : Fintype J) (φ : J → Z → ℝ), (∀ j z t, φ j (z * Z.real t) = φ j z) ∧
    (∀ j x y, |φ j x - φ j y| ≤ dist x y) ∧ (∀ j z, |φ j z| ≤ 1) ∧
      ∃ K ≥ 1, ∀ x y, ∀ r ≥ 0, (∀ j, |φ j x - φ j y| ≤ r) → dist (Z.phase x) (Z.phase y) ≤ K * r := by
  have le (b : Bool) (c : ℂ) : |bif b then c.re else c.im| ≤ ‖c‖ := by cases b; exacts [c.abs_im_le_norm, c.abs_re_le_norm]
  refine ⟨Bool × Fin l.d × Fin l.d, inferInstance, fun j z => bif j.1 then ((l.π z).1 j.2.1 j.2.2).re else ((l.π z).1 j.2.1 j.2.2).im,
    fun _ _ _ => by simp [l.π_real], fun ⟨b, i, j⟩ x y => le_of_eq_of_le (by cases b <;> rfl) ((le b _).trans (Linear.norm_sub_le x y i j)),
    fun j z => (le ..).trans (entry_norm_bound_of_unitary (l.π z).2 ..), 2 * l.d + 1, by simp, fun x y r n h => ?_⟩
  have e (z) : l.π (Z.phase z) = l.π z := by simp [Z.phase_apply, l.π_real]
  rw [l.dist_eq, e, e]
  refine max_le (by simp; positivity) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  calc _ ≤ ∑ _ : Fin l.d, ∑ _ : Fin l.d, (r + r) ^ 2 := by
        gcongr with i _ j; exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h (true, i, j)) (h (false, i, j)))
    _ = (2 * l.d * r) ^ 2 := by simp; ring
    _ ≤ _ := by gcongr; simp

theorem volume_ball_eq (x y : Z) (r : ℝ) : volume (ball x r) = volume (ball y r) := by
  rw [← measure_preimage_mul volume (y * x⁻¹) (ball y r)]; simp

theorem volume_le_of_coords {J : Type} [Fintype J] (φ : J → Z → ℝ) {S : Set Z} {k : ℕ} {r : ℝ} (h : ∀ z ∈ S, ∀ j, φ j z ∈ Ico (0 : ℝ) k)
    (near : ∀ x y, (∀ j, |φ j x - φ j y| < 1) → dist x y < r) (y : Z) : volume S ≤ k ^ Fintype.card J * volume (ball y r) := by
  classical
  calc _ ≤ volume (⋃ f : J → Fin k, {z | ∀ j, ⌊φ j z⌋ = (f j).1}) := measure_mono fun z m =>
        mem_iUnion.2 ⟨fun j => ⟨_, (Nat.floor_lt (h z m j).1).2 (h z m j).2⟩, fun j => (Int.natCast_floor_eq_floor (h z m j).1).symm⟩
    _ ≤ ∑ _ : J → Fin k, volume (ball y r) := by
      refine (measure_iUnion_fintype_le ..).trans (Finset.sum_le_sum fun f _ => ?_)
      obtain e | ⟨x, m⟩ := eq_empty_or_nonempty {z | ∀ j, ⌊φ j z⌋ = (f j).1}
      · simp [e]
      · exact volume_ball_eq x y r ▸ measure_mono fun z n => near _ _ fun j => Int.abs_sub_lt_one_of_floor_eq_floor ((n j).trans (m j).symm)
    _ = _ := by simp

end Cells

namespace Linear
open Cells
variable (Z) [Linear Z]

theorem doubling : ∃ n : ℕ, ∀ (x y : Z) (r t : ℝ), 0 < r → 2 ≤ t → volume.real (ball x (t * r)) ≤ t ^ n * volume.real (ball y r) := by
  obtain ⟨J, _, φ, -, lip, -, K, k, near⟩ := exists_coords Z
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt (4 * K + 1) one_lt_two
  refine ⟨(n + 1) * Fintype.card (Option J), fun x y r t p l => ?_⟩
  let ψ (j : Option J) : Z → ℝ := j.elim Z.pos φ
  have q : 0 < r / (2 * K) := by positivity
  have := volume_le_of_coords (fun j z => (ψ j z - ψ j x + t * r) / (r / (2 * K))) (S := ball x (t * r)) (k := ⌈4 * K * t⌉₊) (r := r) (fun z m j => by
    have : |ψ j z - ψ j x| < t * r := lt_of_le_of_lt (by cases j; exacts [Z.abs_pos_sub_le .., lip ..]) m
    rw [abs_lt] at this
    refine ⟨div_nonneg (by linarith) q.le, lt_of_lt_of_le ((div_lt_iff₀ q).2 ?_) (Nat.le_ceil _)⟩
    field_simp; linarith) (fun a b h => by
    have h (j) : |ψ j a - ψ j b| ≤ r / (2 * K) := by simpa [← sub_div, abs_div _ (r / _), abs_of_pos q, div_le_one q] using (h j).le
    rw [dist_eq_max]
    exact max_lt ((h none).trans_lt (div_lt_self p (by linarith))) ((near a b _ q.le fun j => h (some j)).trans_lt (by field_simp; norm_num))) y
  refine (ENNReal.toReal_mono (by have := measure_ball_lt_top (μ := volume) (x := y) (r := r); finiteness) this).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, pow_mul, measureReal_def]
  gcongr
  have : 4 * K + 1 ≤ t ^ n := big.le.trans (by gcongr)
  rw [pow_succ]
  nlinarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * K * t by positivity)]

theorem le_volume_ball : ∃ n : ℕ, ∀ (x : Z) (r : ℝ), 0 < r → r ≤ 2⁻¹ → r ^ n ≤ volume.real (ball x r) := by
  obtain ⟨n, h⟩ := doubling Z
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (ENNReal.toReal_pos (measure_ball_pos volume (1 : Z) one_pos).ne' measure_ball_lt_top.ne)
    (show (2⁻¹ : ℝ) < 1 by norm_num)
  refine ⟨n + k, fun x r p l => ?_⟩
  have := h 1 x r r⁻¹ p (le_inv_of_le_inv₀ p l)
  rw [inv_mul_cancel₀ p.ne', inv_pow] at this
  rw [pow_add, ← le_inv_mul_iff₀ (by positivity)]
  exact le_trans (le_trans (by gcongr) small.le) this

theorem le_volume_colours : ∃ n : ℕ, ∀ (x : Z) (r : ℝ), 0 < r → r ≤ 2⁻¹ → ∀ s : Set ℝ, MeasurableSet s →
    .ofReal (r ^ n) * volume s ≤ volume {z | Z.pos z ∈ s ∧ dist (Z.phase z) (Z.phase x) < r} := by
  refine (le_volume_ball Z).imp fun n h x r p l s _ => ?_
  have e := volume_colours (U := {z | dist (Z.phase z) (Z.phase x) < r}) fun z t => by
    simp [show Z.phase (Z.real t) = 1 by simp [Z.phase_apply, ← Z.real_add]]
  refine le_of_le_of_eq ?_ (e s).symm
  rw [mul_comm]
  gcongr
  calc _ ≤ volume (ball x r) := ENNReal.ofReal_le_of_le_toReal (h x r p l)
    _ ≤ _ := (e (ball (Z.pos x) r)).le.trans' (measure_mono fun z m => ⟨(Z.abs_pos_sub_le z x).trans_lt m, (dist_phase_le z x).trans_lt m⟩)
    _ ≤ _ := mul_le_of_le_one_left' (by rw [Real.volume_ball, ENNReal.ofReal_le_one]; linarith)

theorem exists_radius : ∃ C : ℝ, ∀ r > 0, ∃ s ∈ Ioo r (2 * r), ∀ η > 0,
    volume.real {z : Z | dist z 1 < 3 * r ∧ |dist z 1 - s| ≤ η} ≤ C * (η / r) * volume.real (ball (1 : Z) r) := by
  obtain ⟨n, h⟩ := doubling Z
  refine ⟨10 * 3 ^ n, fun r p => ?_⟩
  have := Fact.mk (measure_ball_lt_top (μ := volume) (x := (1 : Z)) (r := 3 * r))
  obtain ⟨s, m, k⟩ := exists_level (volume.restrict (ball (1 : Z) (3 * r))) (f := (dist · 1)) (by fun_prop) r p
  refine ⟨s, two_mul r ▸ m, fun η q => ?_⟩
  have := k η q
  grw [measureReal_restrict_apply' measurableSet_ball, inter_comm, measureReal_restrict_apply_univ, h 1 1 r 3 p (by norm_num)] at this
  exact this.trans_eq (by ring)

end Linear
end FiniteCoverTheory
