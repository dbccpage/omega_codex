import Gln.GaussianModel.AllRanks.Chain.Linear
import Gln.GaussianModel.AllRanks.Chain.Field.MatrixAction
import Gln.GaussianModel.AllRanks.Chain.Valuation.GreenFunctionDeterminesBall

noncomputable section

namespace Grand.Chain

open MeasureTheory NumberField 𝔸 Real
open Matrix hiding vec

variable {n j : ℕ} [HasField n] {c : Chain n} {b : BlurredBall n j}

namespace Motion

variable (h : c.IsFixed) (k : c.IsSmoothedChain b)
include h k

theorem map_flow (a r) : (b.flow r).measure.map ((multGL n a).1 *ᵥ ·) = (b.flow (r + -c.fieldAnomaly a / c.z)).measure := by
  obtain ⟨b', k', e, -⟩ := exists_isBlurred k (multGL n a)
  rw [← Entry.Probe.flow_congr (k'.measure_eq_of_G k (h.G_multGL a)) (r + _), e, neg_div, fieldAnomaly, neg_add_cancel_right]

theorem mult_atoms (a : (Fld n)ˣ) : multIn n ℝ a * b.q' * (multIn n ℝ a)ᵀ = exp (-c.fieldAnomaly a / c.z) ^ 2 • b.q' ∧
    ∀ t, ∃ t', b.fin t' = multIn n 𝔸f a *ᵥ b.fin t ∧ (b.g *ᵥ fun i => t' i) = multIn n ℝ a *ᵥ b.g *ᵥ (fun i => t i) ∧
      (b.quad fun i => t' i) = exp (-c.fieldAnomaly a / c.z) ^ 2 * b.quad fun i => t i := by
  have e := map_flow h k a 0
  rw [SmoothedBallAction.flow_zero, zero_add] at e
  replace e := exists_atom e
  have R : (realGL (multGL n a)).1 = multIn n ℝ a := by rw [← map_multIn n (.fst ℝ 𝔸f), ← val_multGL]; rfl
  have F : (finiteGL (multGL n a)).1 = multIn n 𝔸f a := by rw [← map_multIn n (.snd ℝ 𝔸f), ← val_multGL]; rfl
  rw [R, F] at e
  rw [← exp_nat_mul, Nat.cast_ofNat]
  exact ⟨e.1.symm, fun t => (e.2 t).imp fun _ e => ⟨e.1, e.2.1, by rw [← e.2.2, SmoothedBallAction.quad_flow, ← mul_assoc, ← exp_add]; simp⟩⟩

theorem exists_isLinear {w : InfinitePlace (Fld n)} (e : ∀ a, exp (-c.fieldAnomaly a / c.z) ^ 2 = w a.1 ^ 2) : ∃ ρ, b.IsLinear ρ w := by
  have (a : Fld n) : multIn n ℝ a * b.q' * (multIn n ℝ a)ᵀ = w a ^ 2 • b.q' ∧
      ∀ t, ∃ t', b.fin t' = multIn n 𝔸f a *ᵥ b.fin t ∧ (b.g *ᵥ fun i => t' i) = multIn n ℝ a *ᵥ b.g *ᵥ (fun i => t i) ∧
        (b.quad fun i => t' i) = w a ^ 2 * b.quad fun i => t i := by
    obtain rfl | o := eq_or_ne a 0
    · exact ⟨by simp, fun t => ⟨0, by simp, by simp [← Pi.zero_def], by rw [SmoothedBallAction.quad_cast_zero]; simp⟩⟩
    lift a to (Fld n)ˣ using o.isUnit
    exact e a ▸ mult_atoms h k a
  choose Q' r F G Q using this
  have i {a t s} (e : multIn n 𝔸f a *ᵥ b.fin t = b.fin s) : r a t = s := b.injective_fin ((F a t).trans e)
  obtain ⟨R, E⟩ : ∃ R : Fld n → Matrix (Fin j) (Fin j) ℚ, ∀ a t, R a *ᵥ t = r a t :=
    ⟨fun a => LinearMap.toMatrix' ⟨⟨r a, fun _ _ => i (by simp [F, mulVec_add])⟩, fun _ _ => i (by simp [F, mulVec_smul])⟩, fun _ _ => LinearMap.toMatrix'_mulVec ..⟩
  have C (a) (t : Fin j → ℚ) : ((R a).map (algebraMap ℚ ℝ) *ᵥ fun i => t i) = fun i => (r a t i : ℝ) :=
    funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℝ) _ t i).symm.trans (by rw [E]; rfl)
  refine ⟨RingHom.toRatAlgHom (.mk' ⟨⟨R, ?_⟩, fun x y => ?_⟩ fun x y => ?_), ⟨fun a => ?_, fun a => ?_, Q'⟩, fun a t => (congrArg _ (E a t)).trans (F a t)⟩
  · exact ext_iff_mulVec.2 fun t => (E ..).trans (i (by simp))
  · exact ext_iff_mulVec.2 fun t => (E ..).trans (i (by simp only [map_mul, ← mulVec_mulVec, E, F]))
  · exact ext_iff_mulVec.2 fun t => (E ..).trans (i (by simp [add_mulVec, E, F]))
  · change b.g * (R a).map _ = _
    refine ext_of_mulVec_single fun l => ?_
    rw [show Pi.single l 1 = fun i => ((Pi.single l 1 : Fin j → ℚ) i : ℝ) by ext i; by_cases i = l <;> simp [*], ← mulVec_mulVec, C, G, mulVec_mulVec]
  · change ((R a).map _)ᵀ * b.q * (R a).map _ = _
    refine BallForms.eq_of_form_eq (b.q_nonneg.conjTranspose_mul_mul_same _).1 (b.q_nonneg.smul (sq_nonneg _)).1 fun t => ?_
    have := Q a fun i => t i
    rw [← C] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, smul_mulVec, dotProduct_smul]
    simpa only [Rat.cast_intCast] using! this

end Motion

variable (c)

theorem exists_place : ∃ w : InfinitePlace (Fld n), c.IsFixed → ∀ {j} {b : BlurredBall n j}, c.IsSmoothedChain b → ∃ ρ, b.IsLinear ρ w := by
  by_cases e : c.IsFixed ∧ 0 < c.z
  · obtain ⟨j, b, k⟩ := c.exists_isBlurred e.2
    exact (Motion.exists_infinitePlace (multIn n ℝ) b.q'_nonneg k.q'_ne_zero fun a => (Motion.mult_atoms e.1 k a).1).imp
      fun w e h _ _ k => Motion.exists_isLinear h k e
  · exact ⟨Classical.arbitrary _, fun h _ _ k => (e ⟨h, k.z_pos⟩).elim⟩

def place : InfinitePlace (Fld n) := c.exists_place.choose

end Grand.Chain

namespace Grand.Chain.IsFixed

open MeasureTheory Real

variable {n j : ℕ} {c : Chain n} (M : ℕ) [NeZero M] [HasField n] (h : c.IsFixed)
include h

theorem exists_isLinear {b : BlurredBall n j} (k : c.IsSmoothedChain b) : ∃ ρ, b.IsLinear ρ c.place := c.exists_place.choose_spec h k

theorem fieldAnomaly_of_z_pos (p : 0 < c.z) (a) : c.fieldAnomaly a = -(c.z * log (c.place a.1)) := by
  obtain ⟨j, b, k⟩ := c.exists_isBlurred p
  obtain ⟨ρ, l⟩ := h.exists_isLinear k
  have := smul_left_injective ℝ k.q'_ne_zero ((l.q'_eq a.1).symm.trans (Motion.mult_atoms h k a).1)
  rw [(sq_eq_sq₀ (apply_nonneg ..) (exp_nonneg _)).1 this, log_exp, mul_div_cancel₀ _ p.ne', neg_neg]

theorem shift_of_z_pos (p : 0 < c.z) (a t) : c.shift M a t = t + c.z * log (c.place a.1) := by
  obtain ⟨j, b, k⟩ := c.exists_isBlurred p
  obtain ⟨_, -, -, e⟩ := Motion.exists_isBlurred k (multGL n a)
  rw [shift, e, ← fieldAnomaly, h.fieldAnomaly_of_z_pos p, sub_neg_eq_add]

omit [NeZero M] in
theorem mass_mult (p : 0 < c.z) (a t φ) : c.mass M t ((multGL n a)⁻¹ • φ) = c.mass M (t + c.z * log (c.place a.1)) φ := by
  obtain ⟨j, b, k⟩ := c.exists_isBlurred p
  rw [mass_apply, mass_apply, ← integral_map_mulVec, k.measure_eq, k.measure_eq, Motion.map_flow h k, h.fieldAnomaly_of_z_pos p, neg_neg, add_div]

end Grand.Chain.IsFixed
