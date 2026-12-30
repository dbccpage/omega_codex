import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.GlobalUnit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Prime.Polytope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.BandOnBase

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Steady
open Grand Filter NumberField FormsAsCovers.Graph FormsAsCovers.Infinity.Pole
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Hecke (Good)
open Wild (orders)
attribute [-simp] Grand.Chain.val_apply
open FormsAsCovers.Graph.GraphBandOrders

variable {P Q : Type} [Divisors Q] {n N M o : ℕ} [HasField n] [NeZero n] [NeZero N] [NeZero M] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (ℓ : Good n M)

structure Course (c : P → Chain (base n)) (V : P → ℝ) (y θ : Exponent (base n)) (K : ℕ) : Prop where
  inside (p : P) : letI w := K * ((c p).z + (c p).mirror.z); w < (c p).val θ → 2 * (c p).val y ≤ V p + w
  band (p : P) : 0 < V p → (c p).val y ≤ (c p).val θ + K * ((c p).z + (c p).mirror.z) ∧ (c p).mirror.z ≤ K * (c p).z
  meet (p : P) : 0 < V p → 0 < (c p).zFin ℓ.v → min (V p) ((c p).zFin ℓ.v) ≤ K * (c p).fieldMirror.zFin ℓ.v

variable {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {r η : ℝ} {ψ : ℝ → ℝ} {V : Q → ℝ} {pr : Q → Pair n} {A : Exact.TubeFamily N pr r} (h : A.IsBand o ψ V) (bell : Near.IsBell η ψ)
include hi two h bell

theorem exists_theta : ∃ a : ℕ, (1 : ℝ) ≤ a ∧ ∃ k ≥ (0 : ℝ), ∀ p, letI c := (pr p).det; letI θ := a * c.val (thetaUnit _ 0)
    (IsFinite c ∨ IsQuaternion c) ∧ V p ≤ θ + k * (c.z + c.mirror.z) ∨ V p ≤ 0 ∧ θ ≤ k * (c.z + c.mirror.z) := by
  have e : base n = 2 := two
  have pos σ := profile_pos (d := base n) e.le σ
  obtain ⟨a, a1, le⟩ : ∃ a : ℕ, (1 : ℝ) ≤ a ∧ ∀ σ, ψ σ ≤ 8 * a * profile (base n) σ := by
    obtain ⟨a, l⟩ := (bell.smooth.continuous.mul ((decays_profile (d := base n) 0).choose_spec.continuous.inv₀ (pos · |>.ne'))).bounded_above_of_compact_support bell.compact.mul_right
    exact (exists_nat_ge (1 ⊔ a)).imp fun _ big => ⟨le_sup_left.trans big, fun σ => (mul_inv_le_iff₀ (pos σ)).1 ((le_of_abs_le (l σ)).trans (by linarith [le_max_left 1 a, le_max_right 1 a]))⟩
  obtain ⟨⟨B, B0, theta⟩, ⟨C, C0, leg⟩, M, M0, order⟩ := And.intro (exists_isOrder_theta e) (And.intro (Boxes.Radial.exists_leg (base n) 0) h.strict.order)
  simp only [Pi.smul_apply, smul_eq_mul] at order
  refine ⟨a, a1, M + a * B + a * C, by positivity, fun p => ?_⟩
  have A0 := A.nonneg; have z := (pr p).det.z_nonneg; have z' := (pr p).det.mirror.z_nonneg
  have rest : 0 ≤ M * (pr p).det.mirror.z + (M + (A.M + 4)) * (pr p).det.z + (pr p).det.zp N + (pr p).det.zp A.d :=
    add_nonneg (add_nonneg (by positivity) (le_max_right ..)) (le_max_right ..)
  have each : letI w := (pr p).det.z + (pr p).det.mirror.z; 0 ≤ M * w ∧ 0 ≤ a * B * w ∧ 0 ≤ a * C * w := by and_intros <;> positivity
  replace theta := theta 0 _ (pr p).det_fixed
  simp only [sub_zero, abs_zero, mul_zero, Real.exp_zero, mul_one] at theta
  by_cases fin : IsFinite (pr p).det
  · have := hasSum_le (fun σ => (mul_le_mul_of_nonneg_left (le σ) (graph_nonneg ..)).trans_eq (mul_left_comm ..)) ((order p).finite fin) ((theta.finite fin).mul_left (8 * a : ℝ))
    exact .inl ⟨.inl fin, by linarith only [this, rest, each.1, each.2.1, each.2.2]⟩
  by_cases! one : (pr p).det.z = 0 ∨ (pr p).det.mirror.z = 0
  · refine .inr ⟨not_lt.1 fun on => fin ?_, by linear_combination (a : ℝ) * le_of_abs_le (leg (pr p).det_fixed one fin) + each.1 + each.2.1⟩
    have : (pr p).det.z = 0 ↔ (pr p).det.mirror.z = 0 := by rw [(legs_det _).1, (legs_det _).2]; exact h.legs p on
    exact one.elim (fun x => ⟨x, this.1 x⟩) fun x => ⟨this.2 x, x⟩
  have q := (isQuaternion_det hi two ((legs_det (pr p)).1 ▸ z.lt_of_ne' one.1) ((legs_det (pr p)).2 ▸ z'.lt_of_ne' one.2)).1
  have x := mul_le_mul_of_nonneg_left (le (spot (pr p).det)) (depth_nonneg (pr p).det)
  have y := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (theta.pole q)) (zero_le_one.trans a1)
  exact .inl ⟨.inr q, by linarith only [x, y, le_of_abs_le ((order p).pole q), rest, each.1, each.2.2]⟩

theorem exists_course {c : P → Chain (base n)} (fixed : ∀ p, (c p).IsFixed) (ρ : P → Q) (γ : linearGL (base n)) (moved : ∀ p, (pr (ρ p)).det = γ.1 • c p) {y}
    (flat : ∃ k : ℝ, ∀ p, letI c := (pr p).det; IsFinite c ∨ IsQuaternion c → 2 * c.val y ≤ V p + k * (c.z + c.mirror.z))
    (slow : ∃ k : ℝ, ∀ p, 0 < V (ρ p) → (c p).mirror.z ≤ k * (c p).z) : ∃ a : ℕ, 0 < (a / 2 : ℝ) ∧ ∃ K, Course ℓ c (V ∘ ρ) (γ.1⁻¹ • y) (γ.1⁻¹ • (a / 2 : ℝ) • thetaUnit _ 0) K := by
  obtain ⟨⟨a, a1, k, k0, cases⟩, ⟨l, flat⟩, ⟨m, slow⟩, E, E1, meet⟩ := And.intro (exists_theta hi two h bell) (And.intro flat
    (And.intro slow (Period.Plain.exists_meet (m := base n) bell.smooth.continuous bell.compact ℓ.v)))
  have det := 𝔸.absDet_pos γ.1; have s := step_pos (v := ℓ.v)
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
  obtain ⟨K, first, second, third⟩ := ((large ((k + |l|) * (1 ⊔ (𝔸.absDet γ.1)⁻¹))).and ((large m).and (large (E * step ℓ.v * (𝔸.absDet γ.1)⁻¹ / min 1 (step ℓ.v))))).exists
  have val φ p : (c p).val (γ.1⁻¹ • φ) = (pr (ρ p)).det.val φ := by rw [moved, Chain.smul_val]
  have key (p) : letI w := K * ((c p).z + (c p).mirror.z); letI θ := 2 * (c p).val (γ.1⁻¹ • (a / 2 : ℝ) • thetaUnit _ 0)
      2 * (c p).val (γ.1⁻¹ • y) ≤ V (ρ p) + w ∧ 2 * (c p).val (γ.1⁻¹ • y) ≤ θ + w ∨ V (ρ p) ≤ 0 ∧ θ ≤ w := by
    have z := (c p).z_nonneg; have := (c p).mirror.z_nonneg; have w := add_nonneg (pr (ρ p)).det.z_nonneg (pr (ρ p)).det.mirror.z_nonneg
    have le : (k + |l|) * ((pr (ρ p)).det.z + (pr (ρ p)).det.mirror.z) ≤ K * ((c p).z + (c p).mirror.z) := by
      grw [← first, moved, FormsAsCovers.Summit.Cover.mirror_z_smul (fixed p), Chain.smul_z, mul_assoc, mul_add (_ ⊔ _)]
      gcongr; exacts [le_mul_of_one_le_left z le_sup_left, le_sup_right]
    have x := mul_le_mul_of_nonneg_right (le_abs_self l) w
    rw [val, val, show Chain.val _ ((a / 2 : ℝ) • _) = a / 2 * (pr (ρ p)).det.val (thetaUnit _ 0) from map_smul (pr (ρ p)).det.G _ (thetaUnit _ 0).val]
    exact (cases (ρ p)).imp (fun ⟨o, u⟩ => by constructor <;> linarith! only [flat _ o, u, le, x, mul_nonneg k0 w])
      (.imp_right fun u => by linarith only [u, le, mul_nonneg (abs_nonneg l) w])
  have w (p) := mul_nonneg K.cast_nonneg (add_nonneg (c p).z_nonneg (c p).mirror.z_nonneg)
  refine ⟨a, by positivity, K, fun p l => ((key p).resolve_right fun h => by linarith only [h.2, l, w p]).1, fun p l => ⟨by linarith only [((key p).resolve_right (·.1.not_gt l)).2, w p],
    (slow p l).trans (mul_le_mul_of_nonneg_right second (c p).z_nonneg)⟩, fun p (on : 0 < V (ρ p)) pos => ?_⟩
  have same : (pr (ρ p)).det.zFin ℓ.v = (c p).zFin ℓ.v := by rw [moved]; exact mul_right_cancel₀ s.ne' (by
    rw [(Period.Local.zeros_fieldAnomaly ℓ (fixed p)).1, (Period.Local.zeros_fieldAnomaly ℓ ((fixed p).smul γ.2)).1, (FormsAsCovers.Graph.fieldAnomaly_smul (fixed p) γ _).1])
  obtain ⟨-, W, le, sum⟩ := Boxes.finite_of_pos h on (same ▸ pos)
  have := (c p).fieldMirror.zFin_nonneg ℓ.v
  grw [← third, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_min (by rw [same]; exact mul_le_mul (min_le_right ..) (min_le_right ..) (by positivity) pos.le)
    (le_trans ?_ (le.trans sum.tsum_eq.ge))) ((meet _ (pr (ρ p)).det_fixed).trans_eq ?_)
  · exact (mul_le_of_le_one_right (le_min on.le pos.le) (min_le_left ..)).trans (min_le_left ..)
  rw [moved, Boxes.slow_smul ℓ (fixed p)]; ring!

end FormsAsCovers.Summit.Far.Steady
