import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.TubeCoordinates
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.GaussianBallPoint

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.Entry Tests.Flat Set Filter Topology Real Patch
open Matrix hiding vec

variable {n k : ℕ} {K : Complexify n k} {t l : Fin k → Fin n → ℤ} {b : BlurredBall n n} {x : Point k}

structure IsPair (K : Complexify n k) (t l : Fin k → Fin n → ℤ) : Prop where
  left (i) : K.e (int (t i)) = Pi.single i 1
  right (i v) : int (l i) ⬝ᵥ v = (K.e v i).re

theorem exists_isPair (K : Complexify n k) : ∃ t l, IsPair K t l := by
  refine ⟨fun i => K.f.symm (Pi.single i 1), fun i j => (K.f (Pi.single j 1) i).re, fun i => (K.comm _).trans ?_, fun i v => ?_⟩
  · ext j; by_cases e : j = i <;> simp [atomVec, e]
  have e j : K.e (Pi.single j 1) = atomVec (K.f (Pi.single j 1)) := by rw [← K.comm, Patch.int_single]
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, e]
  simp [dotProduct, int_apply, atomVec, mul_comm]

theorem exists_log_le [NeZero k] {v : Vec k} {s C : ℝ} (p : 0 < s) (h : s ≤ C * ‖v‖) : ∃ i, -log (‖v i‖ / s) ≤ C := by
  obtain ⟨i, e⟩ := (IsGreatest.pi_norm v).1
  rw [← e] at h
  have c := pos_of_mul_pos_left (p.trans_le h) (norm_nonneg _)
  exact ⟨i, by grw [← log_inv, inv_div, log_le_self (by positivity)]; exact div_le_of_le_mul₀ (norm_nonneg _) c.le h⟩

namespace IsPair

variable (P : IsPair K t l)
include P

theorem ne_zero (i) : t i ≠ 0 ∧ l i ≠ 0 := by
  have := P.right i (int (t i))
  rw [P.left] at this
  constructor <;> intro e <;> simp [e] at this

theorem periods (h : Represents K b.toBallForms x) (d : n * dist (labelOf b) std ≤ 8⁻¹) :
    ∃ p, of x.1 *ᵥ p = x.2.1 ∧ yAt x = x.2.2 ⬝ᵥ p ∧ ∀ i, √(b.quad (int (t i))) = ‖x.2.2 i‖ ∧ √(dualQuad b (int (l i))) = ‖p i‖ := by
  have inv v : of x.1 *ᵥ K.e (b.g⁻¹ *ᵥ K.e.symm v) = v := by rw [← h.pos, ← comb_labelOf, comb_inv d, K.e.apply_symm_apply]
  have unit : IsUnit (of x.1) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, inv v⟩
  refine ⟨_, inv _, ?_, fun i => ⟨by simp [h.quad, P.left], ?_⟩⟩
  · conv_lhs => rw [yAt, ← inv x.2.1, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul]
    exact mul_div_cancel_left₀ _ ((isUnit_iff_isUnit_det _).1 unit).ne_zero
  have : K.e (b.g⁻¹ *ᵥ K.e.symm (Complex.I • x.2.1)) = Complex.I • K.e (b.g⁻¹ *ᵥ K.e.symm x.2.1) :=
    mulVec_injective_iff_isUnit.2 unit (by rw [mulVec_smul, inv, inv])
  rw [dualQuad, h.blur, ← dotProduct_mulVec, ← dotProduct_mulVec, P.right, P.right, this, Complex.norm_eq_sqrt_sq_add_sq]
  simp

theorem exists_least [NeZero k] : ∃ C, ∀ {c : Chain n} {b x}, c.IsSmoothedChain b → Represents K b.toBallForms x → n * dist (labelOf b) std ≤ 8⁻¹ →
    (∃ i, -log (√(b.quad (int (t i))) / √b.q.trace) ≤ C) ∧ ∃ i, -log (√(dualQuad b (int (l i))) / √b.q'.trace) ≤ C := by
  obtain ⟨A, pA, a : ∀ v, ‖K.e v‖ ≤ _⟩ := K.e.toLinearMap.toContinuousLinearMap.bound
  obtain ⟨B, pB, a' : ∀ v, ‖K.e.symm v‖ ≤ _⟩ := K.e.symm.toLinearMap.toContinuousLinearMap.bound
  refine ⟨√n * max (k * A) (3 * B), fun {c b x} hb h d => ?_⟩
  obtain ⟨p, e, -, f⟩ := P.periods h d
  have pos := sqrt_pos.2 (trace_pos hb)
  have tr {q : Matrix (Fin n) (Fin n) ℝ} {C r : ℝ} (c : 0 ≤ C * r) (l : ∀ j, Pi.single j 1 ⬝ᵥ q *ᵥ Pi.single j 1 ≤ (C * r) ^ 2) : √q.trace ≤ √n * C * r := by
    rw [mul_assoc, ← sqrt_sq c, ← sqrt_mul n.cast_nonneg]
    exact sqrt_le_sqrt (by simpa [trace] using Finset.sum_le_sum (s := .univ) fun j _ => l j)
  simp only [f]
  refine ⟨exists_log_le pos (tr (by positivity) fun j => (h.quad _).trans_le ?_), exists_log_le (pos_of_mul_pos_right (rho_pos hb) pos.le) (tr (by positivity) fun j => ?_)⟩
  · gcongr
    grw [← le_max_left, dotProduct, norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (norm_le_pi_norm x.2.2 i) ((norm_le_pi_norm _ i).trans (a (Pi.single j 1)))]
    simp [Pi.norm_single]; linarith
  have le (s : ℂ) (one : ‖s‖ = 1) : K.e.symm (s • x.2.1) j ^ 2 ≤ (9 / 8 * (B * ‖p‖)) ^ 2 := by
    have : K.e.symm (s • x.2.1) = comb (labelOf b) (K.e.symm (s • p)) := K.e.symm_apply_eq.2 (by rw [comb_labelOf, h.pos, K.e.apply_symm_apply, mulVec_smul, e])
    rw [← sq_abs]; gcongr
    grw [← norm_eq_abs, norm_le_pi_norm, this, (norm_comb d _).2, a', norm_smul, one, one_mul]
  have := le 1 norm_one
  rw [one_smul] at this
  grw [h.blur, ← le_max_right]
  simp only [single_dotProduct, one_mul]
  linarith [le _ Complex.norm_I, sq_nonneg (B * ‖p‖)]

theorem eventually_twice : ∀ᶠ ε in 𝓝[>] 0, ∀ {c : Chain n} {b x}, InPatch c ε b → Represents K b.toBallForms x → ∀ X : Fin k → ℝ,
    (∀ i, X i = -log (√(b.quad (int (t i))) / √b.q.trace) + -log (√(dualQuad b (int (l i))) / √b.q'.trace)) →
    ∀ j, 2 * ‖yAt x‖ ≤ rho b * exp (-X j) → ∃ i ≠ j, X i ≤ X j + log (2 * k) := by
  have co i : ∀ᶠ g : Label n in 𝓝 std, ∃ w > 0, w ≤ 8⁻¹ ∧ 0 < coef w g (l i) :=
    let ⟨w, a, b, _, _, m, _, e⟩ := exists_coef (l i); mem_of_superset m fun g k => ⟨w, a, b, (e g k).1⟩
  filter_upwards [eventually_fine (n := n), eventually_near (eventually_all.2 co)] with ε d co c b x h r X eX j le
  obtain ⟨p, -, y, f⟩ := P.periods r (d (dist_labelOf h))
  have ρ := rho_pos h.1
  have term i : ‖x.2.2 i * p i‖ = rho b * exp (-X i) := by
    obtain ⟨w, hw, narrow, co⟩ := co (dist_labelOf h) i
    have : 0 < dualQuad b (int (l i)) := by
      simpa [blur_of_blurred h.1, dualQuad] using blur_pos h.1 ⟨hw, narrow, d (dist_labelOf h)⟩ (P.ne_zero i).2 co 0
    have := quad_pos h.1 (P.ne_zero i).1
    have p₁ := sqrt_pos.2 (trace_pos h.1)
    have p₂ := pos_of_mul_pos_right ρ p₁.le
    rw [eX, ← neg_add, neg_neg, exp_add, exp_log (by positivity), exp_log (by positivity), (f i).1, (f i).2, norm_mul, rho]; field_simp
  by_contra! far
  have k₀ : (0 : ℝ) < k := mod_cast j.pos
  have rest := norm_sum_le_of_le (Finset.univ.erase j) (f := fun i => x.2.2 i * p i) (n := fun _ => rho b * (exp (-X j) / (2 * k))) fun i m => by
    rw [term, ← exp_log (x := 2 * k) (by positivity), ← exp_sub]; gcongr; linarith [far i (Finset.ne_of_mem_erase m)]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), Finset.sum_erase_eq_sub (Finset.mem_univ j), ← dotProduct, ← y, norm_sub_rev, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at rest
  linarith [norm_sub_norm_le (x.2.2 j * p j) (yAt x), term j, show k * (rho b * (exp (-X j) / (2 * k))) = rho b * exp (-X j) / 2 by field_simp,
    show 0 < rho b * (exp (-X j) / (2 * k)) by positivity]

end IsPair

end FormsAsCovers.Infinity.Deep
