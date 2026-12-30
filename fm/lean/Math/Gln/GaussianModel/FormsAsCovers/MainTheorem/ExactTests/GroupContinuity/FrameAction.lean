import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.Tubes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.RoundTubes

noncomputable section
namespace FormsAsCovers.Summit.Exact.Timed
open Grand Real Filter Topology FormsAsCovers.Infinity
open Matrix hiding vec
open Grand.𝔸 (Zhat)
open FormsAsCovers.Near.Copy (Labelled)
open FormsAsCovers.Tests.Flat hiding mark
open FormsAsCovers.Tests.Global (Frame adelic look mark columns)
open FormsAsCovers.Tube (Stays Accurate duration)
open Deep (Sits Finds labelOf)
open Patch (rho InPatch HasCells)

variable {n N : ℕ} {c : Chain n} {g : Label n} {y : Frame n} {b : BlurredBall n n} {ε δ θ e : ℝ}

def turn (a : Matrix (Fin n) (Fin n) ℝ) (g : Label n) : Label n := columns (a * (of g)ᵀ)

def lag (y : Frame n) (c : Chain n) : ℝ := c.G ((adelic y)⁻¹ • Chain.origin n)

theorem seen_turn (d : n * dist g std ≤ 8⁻¹) : seen (adelic y • c) (turn y.1 g) = look c (frame g, y.2⁻¹) := by
  rw [turn, ← val_frame d, ← Units.val_mul, Tests.Global.seen_eq, Tests.Global.frame_columns, show adelic y • c = look c y⁻¹ by simp [look], Tests.Global.look_look]
  exact congrArg _ (Prod.ext (by simp) (by simp))

theorem stays_turn [NeZero N] (one : (mark N y).2 = 1) (d : n * dist g std ≤ 8⁻¹) (s : Stays (seen c g)) (a : Accurate (seen c g) N) :
    letI c' := seen (adelic y • c) (turn y.1 g)
    Stays c' ∧ Accurate c' N ∧ duration c' = duration (seen c g) := by
  rw [seen_turn d]
  exact Tests.Global.same_tube (x := (frame g, 1)) (congrArg QuotientGroup.mk (Prod.ext rfl (by simpa [mark] using one))) s a

theorem Starts.turn [NeZero n] {a a'} (h : Starts c g a) (h' : Starts (adelic y • c) (turn y.1 g) a') (d : n * dist g std ≤ 8⁻¹) (s : Stays (seen c g)) : a - a' = lag y c := by
  obtain ⟨_, spans, -⟩ := exists_spans s d
  have back : y.1⁻¹.1 *ᵥ comb (Timed.turn y.1 g) (int 1) = comb g (int 1) := by
    have e (a : Matrix (Fin n) (Fin n) ℝ) v : comb (columns a) v = a *ᵥ v := by ext; simp [comb_apply, columns, mulVec, dotProduct, mul_comm]
    rw [Timed.turn, e, mulVec_mulVec, Units.inv_mul_cancel_left, ← e]; rfl
  have : arrive (adelic y • c) (comb (Timed.turn y.1 g) (int 1)) = arrive c (comb g (int 1)) - lag y c := by
    refine .trans (congrArg sInf (Set.ext fun t => ?_)) csInf_Ici
    have := Tube.mem_points_inv (c := c) (g := y.1⁻¹) (u := y.2⁻¹) (t := t) (v := .toLp 2 (comb (Timed.turn y.1 g) (int 1)))
    rw [← Tube.join_inv, inv_inv, back] at this
    exact this.trans ((mem_pts_iff (comb_ne_zero d one_ne_zero) ((spans 1).comb_mem (by simp))).trans sub_le_iff_le_add.symm)
  rw [h 1 one_ne_zero, h' 1 one_ne_zero, seen_turn d, (Tests.Global.change_basis (x := (frame g, 1)) (γ := 1) s (by simp)).2.2.1, Units.val_one, one_mulVec,
    ← Tests.Global.seen_eq] at this
  linarith

def ball (y : Frame n) (c : Chain n) (b : BlurredBall n n) : BlurredBall n n :=
  ⟨(b.flow (lag y c / c.z)).toBallForms.act y.1, y.2.1 * b.gf, let ⟨x, e⟩ := b.3; ⟨x * y.2⁻¹.1, by rw [mul_assoc, Units.inv_mul_cancel_left, e]⟩⟩

theorem isBlurred_ball (h : c.IsSmoothedChain b) : (adelic y • c).IsSmoothedChain (ball y c b) := by
  refine Polar.isBlurred_smul h _ (fun t => ?_) fun z => ?_
  · rw [Chain.SmoothedBallAction.map_measure_eq (b := b.flow (lag y c / c.z)) (b' := ball y c b) (adelic y) (.refl _) rfl (fun _ => rfl) (fun _ => (mulVec_mulVec ..).symm) fun t => ?_,
      Chain.SmoothedBallAction.flow_flow, add_div, lag]
    show Zhat.subtype.mapMatrix (y.2.1 * b.gf) *ᵥ _ = Zhat.subtype.mapMatrix y.2.1 *ᵥ Zhat.subtype.mapMatrix b.gf *ᵥ _
    rw [map_mul, mulVec_mulVec]; rfl
  have z : y.1.1 * (b.flow (lag y c / c.z)).q' * y.1.1ᵀ = 0 := z
  rw [((isUnit_transpose _).2 y.1.isUnit).mul_left_eq_zero, Units.mul_right_eq_zero] at z
  exact h.2.choose_spec.ne_zero (by simpa [BlurredBall.flow, BallForms.flow] using z)

theorem trace_flow (a : ℝ) : √(b.flow a).q.trace = exp (-a) * √b.q.trace ∧ √(b.flow a).q'.trace = exp a * √b.q'.trace := by
  constructor <;> simp only [BlurredBall.flow, BallForms.flow, trace_smul, smul_eq_mul, sqrt_mul (exp_pos _).le, ← exp_half] <;> ring_nf

theorem represents_act {k} {K : Patch.Complexify n k} {B x a} {g : GL (Fin n) ℝ} (r : Patch.Represents K B x) (e : Polar.toReal K a = g) :
    Patch.Represents K (B.act g) (Polar.move a 1 x) := by
  refine ⟨fun v => ?_, fun v => (r.quad v).trans (by simp [Polar.move]), fun ξ => ?_⟩
  · show K.e ((g.1 * B.g) *ᵥ v) = _
    simp only [← e, Polar.e_toReal, r.pos, Polar.move, Equiv.apply_symm_apply, mul_one, ← mulVec_mulVec]
  have s p : K.e.symm (a *ᵥ p) = g.1 *ᵥ K.e.symm p := K.e.injective (by simp [← e])
  show ξ ⬝ᵥ (g.1 * B.q' * g.1ᵀ) *ᵥ ξ = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, r.blur]
  simp only [Polar.move, ← mulVec_smul, s, dotProduct_mulVec]

theorem inPatch_of (h : c.IsSmoothedChain b) (l : √n * dist (labelOf b) std ≤ δ) (small : rho b ≤ δ) : InPatch c δ b := by
  refine ⟨h, fun i => l.trans' ?_, small⟩
  rw [EuclideanSpace.norm_eq, sqrt_le_left (by positivity)]
  refine (Finset.sum_le_card_nsmul _ _ (dist (labelOf b) std ^ 2) fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans (by simp [mul_pow])
  refine le_of_eq_of_le ?_ ((dist_le_pi_dist _ _ j).trans (dist_le_pi_dist (labelOf b) std i))
  simp [labelOf, std, Real.dist_eq, BallForms.pos, Pi.single_apply]

theorem abs_entry_le {Q : Matrix (Fin n) (Fin n) ℝ} (h : Q.PosSemidef) (i j) : |Q i j| ≤ Q.trace := by
  have k (s : ℝ) := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j s)
  have le i : Q i i ≤ Q.trace := Finset.single_le_sum (f := fun i => Q i i) (fun _ _ => h.diag_nonneg) (Finset.mem_univ i)
  have : Q j i = Q i j := h.1.apply i j
  simp [mulVec_add] at k
  exact abs_le.2 ⟨by linarith [k 1, le i, le j], by linarith [k (-1), le i, le j]⟩

structure Slight (θ : ℝ) (a : Matrix (Fin n) (Fin n) ℝ) : Prop where
  near (g : Label n) : dist g std ≤ 1 → dist (turn a g) g ≤ θ
  trace {Q : Matrix (Fin n) (Fin n) ℝ} : Q.PosSemidef → √(a * Q * aᵀ).trace ≤ 2 * √Q.trace

theorem eventually_slight (pos : 0 < θ) : ∀ᶠ a : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, Slight θ a := by
  have cont : Continuous fun x : Matrix (Fin n) (Fin n) ℝ × Label n => turn x.1 x.2 := (continuous_fst.matrix_mul (Continuous.matrix_transpose continuous_snd)).matrix_transpose
  have near := (isCompact_closedBall (std (n := n)) 1).eventually_forall_of_forall_eventually (x₀ := 1) (P := fun a g => dist (turn a g) g ≤ θ) fun g _ =>
    (cont.dist continuous_snd).continuousAt.eventually_le_const (by dsimp only; rwa [show turn 1 g = g from congrArg columns (one_mul _), dist_self])
  have square : Continuous fun a : Matrix (Fin n) (Fin n) ℝ => aᵀ * a - 1 := (continuous_id.matrix_transpose.matrix_mul continuous_id).sub continuous_const
  have sum : Continuous fun a : Matrix (Fin n) (Fin n) ℝ => ∑ i, ∑ j, |(aᵀ * a - 1) i j| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (square.matrix_elem i j).abs
  filter_upwards [near, (sum.tendsto' 1 0 (by simp)).eventually_le_const one_half_pos] with a near small
  refine ⟨near, fun {Q} h => ?_⟩
  have p := h.trace_nonneg
  have : |(a * Q * aᵀ).trace - Q.trace| ≤ 1 / 2 * Q.trace := by
    grw [← small, trace_mul_cycle, ← trace_sub, ← sub_one_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul, diag_apply, mul_apply]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by grw [abs_mul, abs_entry_le h])
  grw [show (a * Q * aᵀ).trace ≤ 2 ^ 2 * Q.trace by linarith [abs_le.1 this]]; simp

namespace Slight
variable (S : Slight θ y.1.1)
include S

theorem dist_le (d : dist g std ≤ 1) : dist (turn y.1 g) std ≤ θ + dist g std := by grw [dist_triangle _ g, S.near g d]

theorem rho_le : rho (ball y c b) ≤ 2 * rho b := by
  refine (mul_le_mul_of_nonneg_left (S.trace (b.flow (lag y c / c.z)).q'_nonneg) (sqrt_nonneg (b.flow (lag y c / c.z)).q.trace)).trans_eq ?_
  rw [(trace_flow _).1, (trace_flow _).2, exp_neg, rho]; field_simp

theorem le_finds [NeZero n] [NeZero N] {P : Type} [Limit.Divisors P] {k : P → Chain n} {ε' C d F q} (one : (mark N y).2 = 1) (finds : Finds N k ε' δ C d F) (pδ : 0 < δ)
    (eq : k q = adelic y • c) (lab : Labelled c N ε e g) (fine : n * dist g std ≤ 8⁻¹) (near : √n * dist (turn y.1 g) std ≤ δ) :
    e ≤ max (F q) 0 + (log 2 + |C| + |log δ|) * c.z + c.zp d := by
  have ez : (k q).z = c.z := eq ▸ Chain.smul_z ..
  obtain ⟨z, -, s, a, le⟩ | @⟨b, h, cells, le⟩ := lab
  · obtain ⟨s, a, same⟩ := eq ▸ stays_turn one fine s a
    have := finds.le_sharp (ez.trans z) (near.trans' (le_mul_of_one_le_left dist_nonneg (one_le_sqrt.2 (Nat.one_le_cast.2 NeZero.one_le)))) s a
    rw [same, eq, Chain.smul_fibreWeight, Chain.smul_fibreWeight] at this
    rw [z]; linarith
  have h' := eq ▸ isBlurred_ball (y := y) h.1
  have z := h.1.z_pos; have := c.fibreWeight_nonneg d
  have twice := log_le_log (Patch.rho_pos h') S.rho_le
  rw [log_mul two_ne_zero (Patch.rho_pos h.1).ne'] at twice
  obtain big | small := le_total δ (rho (ball y c b))
  · nlinarith [log_le_log pδ big, neg_abs_le (log δ), abs_nonneg C, le_max_right (F q) 0]
  have := finds.le_of_blurredBall (inPatch_of h' near small) (True.Tubes.cells_iff.2 ((map_mul ..).trans (by rw [True.Tubes.cells_iff.1 cells, mul_one]; exact congrArg Units.val one)))
  rw [ez] at this
  nlinarith [abs_nonneg (log δ), le_abs_self C, le_max_left (F q) 0]

end FormsAsCovers.Summit.Exact.Timed.Slight
