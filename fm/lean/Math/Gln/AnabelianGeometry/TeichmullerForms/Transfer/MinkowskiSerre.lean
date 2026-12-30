import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Metric

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Minkowski
open Matrix Siegel Siegel.Theta

variable {n : Type} [Fintype n] [DecidableEq n]

theorem apply_eq_zero {L E : Type} [AddCommGroup L] [NormedAddCommGroup E] [NormedSpace ℝ E] (T : L →+ E)
    {K : NNReal} (hT : ∀ v, K * ‖T v‖ < 1 → v = 0) (N : L →+ L) {q : ℕ} (hq : 4 ≤ q)
    (h : ∀ v, ‖T (v + q • N v)‖ = ‖T v‖) (v : L) : N v = 0 := by
  have bound {v : L} {m : ℕ} (e : ‖T (v + m • N v)‖ = ‖T v‖) : m * (K * ‖T (N v)‖) ≤ 2 * (K * ‖T v‖) := by
    have := norm_sub_le (T (v + m • N v)) (T v)
    rw [e, ← map_sub, add_sub_cancel_left, map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at this
    linarith [mul_le_mul_of_nonneg_left this K.coe_nonneg]
  have hq : (4 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (K * ‖T v‖) one_lt_two
  induction k generalizing v with
  | zero => rw [hT v hk, map_zero]
  | succ k ih =>
    have pos : 0 ≤ K * ‖T (N v)‖ := by positivity
    have sq : N (N v) = 0 := ih _ (by nlinarith [bound (h v), pow_succ (2 : ℝ) k])
    have iterate (m : ℕ) : ‖T (v + (m * q) • N v)‖ = ‖T v‖ := by
      induction m with
      | zero => simp
      | succ m ih => rw [← ih, ← h (v + (m * q) • N v)]; simp [sq, add_mul, add_smul, add_assoc]
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * (K * ‖T v‖))
    refine hT _ (not_le.1 fun one => hm.not_ge (le_trans ?_ (bound (iterate m))))
    rw [Nat.cast_mul, mul_assoc]
    exact le_mul_of_one_le_right m.cast_nonneg (by nlinarith)

theorem eq_one_of_moebius {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n) {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ}
    (hγ : IsSimilitude 1 γ) (h : τ = moebius γ τ) {q : ℕ} (hq : 4 ≤ q) (hd : ∀ i j, (q : ℤ) ∣ (γ - 1) i j) :
    γ = 1 := by
  obtain ⟨N, hN⟩ : ∃ N, γ = 1 + q • N := by
    choose N hN using hd
    exact ⟨of N, eq_add_of_sub_eq' (ext hN)⟩
  obtain ⟨B, hB, e⟩ := exists_eq_transpose_mul (posDef_metric hτ)
  let f := (WithLp.linearEquiv 2 ℝ (n ⊕ n → ℝ)).symm.toLinearMap ∘ₗ B.mulVecLin
  have hf (w) : ‖f w‖ = √(lengthSq τ w) := by
    rw [lengthSq, e, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, EuclideanSpace.norm_eq]
    simp [f, dotProduct, sq]
  obtain ⟨K, -, hK⟩ := f.exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 fun w hw => eq_zero_of_mulVec_eq_zero hB (by simpa [f] using hw))
  suffices N = 0 by rw [hN, this, smul_zero, add_zero]
  refine ext_iff_mulVec.2 fun v => (zero_mulVec (m := n ⊕ n) v).symm ▸
    apply_eq_zero (f.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) (K := K) (fun v hv => ?_)
      N.mulVecLin.toAddMonoidHom hq (fun v => ?_) v
  · ext i
    have : |(v i : ℝ)| < 1 := ((norm_le_pi_norm _ i).trans (hK.le_mul_norm f.map_zero _)).trans_lt hv
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  · change ‖f (Int.cast ∘ (v + q • N *ᵥ v))‖ = ‖f (Int.cast ∘ v)‖
    rw [hf, hf, ← lengthSq_moebius (mem_symplecticGroup hγ) hτ (Int.cast ∘ v), ← h,
      show v + q • N *ᵥ v = γ *ᵥ v by rw [hN, add_mulVec, one_mulVec, smul_mulVec]]
    congr 2
    exact funext ((Int.castRingHom ℝ).map_mulVec γ v)

variable {p : ℕ} [hp : Fact p.Prime]

theorem act_one (y : n ⊕ n → ℚ_[p]) : act 1 y = y :=
  (congrArg (· *ᵥ y) PadicInt.Coe.ringHom.mapMatrix.map_one).trans (one_mulVec y)

variable (p n) in
noncomputable def reduce (k : ℕ) : Matrix n n ℤ_[p] →+* Matrix n n (ZMod (p ^ k)) :=
  (PadicInt.toZModPow k).mapMatrix

theorem reduce_eq_one_iff {k : ℕ} {u : Matrix n n ℤ_[p]} :
    reduce n p k u = 1 ↔ ∀ i j, (p : ℤ_[p]) ^ k ∣ (u - 1) i j := by
  rw [← sub_eq_zero, ← (reduce n p k).map_one, ← map_sub, ← Matrix.ext_iff]
  simp only [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  rfl

theorem eq_one_of_fixes (hU : Uniqueness p n) {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ}
    (hϑ : IsThetaNull ψ ϑ) (h₀ : ϑ ≠ 0) {w : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}
    (hw : ∀ i j, (p : ℤ_[p]) ^ 2 ∣ (w - 1) i j) (h : ∀ y, ϑ (act w y) = ϑ y) : w = 1 := by
  obtain ⟨τ, u, hτ, ⟨ν, hu, -⟩, κ, hκ⟩ := hϑ
  obtain ⟨u, rfl⟩ := hu.isUnit
  have κ₀ : κ ≠ 0 := fun e => h₀ (funext fun y => by simp [hκ, e])
  obtain ⟨w', e⟩ : ∃ w', w' = u.1 * w * u⁻¹.1 := ⟨_, rfl⟩
  suffices w' = 1 by rwa [e, Units.mul_inv_eq_one, u.isUnit.mul_eq_left] at this
  have red : reduce _ p 2 w' = 1 := by
    rw [e, map_mul, map_mul, reduce_eq_one_iff.2 hw, mul_one, ← map_mul, u.mul_inv, map_one]
  have four : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
  have : Fact (1 < p ^ 2) := ⟨by omega⟩
  have det : w'.det ≠ 0 := fun e => by
    have := congrArg det red
    rw [reduce, ← RingHom.map_det, e, map_zero, det_one] at this
    exact zero_ne_one this
  obtain ⟨γ, hγ, eq, fix⟩ := hU τ hτ τ hτ (PadicInt.Coe.ringHom.mapMatrix w') 1
    (by rw [← RingHom.map_det]; exact PadicInt.coe_ne_zero.2 det) fun y => by
      have := h (act u⁻¹.1 y)
      rw [hκ, hκ, ← act_mul, ← act_mul, ← e, ← act_mul, u.mul_inv, mul_right_inj' κ₀] at this
      exact this.trans (by rw [act_one, one_mul])
  have eq : w' = (Int.castRingHom ℤ_[p]).mapMatrix γ :=
    Matrix.ext fun i j => Subtype.ext ((congrFun₂ eq i j).trans (PadicInt.coe_intCast _).symm)
  rw [eq, eq_one_of_moebius hτ hγ fix four fun i j => ?_, map_one]
  have := reduce_eq_one_iff.1 red i j
  rw [eq, ← (Int.castRingHom ℤ_[p]).mapMatrix.map_one, ← map_sub] at this
  exact_mod_cast (PadicInt.pow_p_dvd_int_iff 2 _).1 this

end MainClauses.AnabelianReciprocity.Forms.Transfer.Minkowski
