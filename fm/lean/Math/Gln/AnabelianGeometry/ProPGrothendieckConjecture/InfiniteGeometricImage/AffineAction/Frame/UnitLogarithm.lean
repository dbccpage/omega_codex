import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.Transfer

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SO.F (lm)
variable {p : ℕ} [Fact p.Prime] {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M]
theorem isLogarithm_conj {u A S S' : M} (a : laL p u A) (e : S' * S = 1) (e' : S * S' = 1) : laL p (S * u * S') (S * A * S') := by
  have pw : ∀ n : ℕ, (S * u * S') ^ n = S * u ^ n * S' := fun n => by
    induction n with
    | zero => simp [e']
    | succ n i => rw [pow_succ, i, pow_succ, show S * u ^ n * S' * (S * u * S') = S * u ^ n * (S' * S) * u * S' by noncomm_ring, e]; noncomm_ring
  refine ((a.const_mul S).mul_const S').congr fun k => ?_
  rw [pw, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, e']
theorem commutator_log_eq_smul {S B A : M} {q L : ℚ_[p]} (b : laL p S B) (l : laL p q L) (h : ∀ n : ℕ, S ^ n * A = q ^ n • (A * S ^ n)) : B * A - A * B = L • A := by
  have t := (l.smul ((tendsto_pow_prime_pow_one_of_isLog b).const_mul A)).add (b.const_mul A)
  rw [mul_one] at t
  refine sub_eq_of_eq_add (tendsto_nhds_unique (b.mul_const A) (t.congr fun k => ?_))
  rw [smul_mul_assoc, sub_mul, h, one_mul, mul_smul_comm, mul_sub, mul_one, smul_eq_mul, mul_smul, ← smul_add, sub_smul, one_smul]
  congr 1; abel
theorem fr_nil [FiniteDimensional ℚ_[p] M] {A B : M} {L : ℚ_[p]} (L0 : L ≠ 0) (h : B * A - A * B = L • A) : IsNilpotent A := by
  by_contra n
  have hk : ∀ k : ℕ, B * A ^ k - A ^ k * B = ((k : ℚ_[p]) * L) • A ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k i =>
      rw [show B * A ^ (k + 1) - A ^ (k + 1) * B = (B * A ^ k - A ^ k * B) * A + A ^ k * (B * A - A * B) by rw [pow_succ]; noncomm_ring, i, h, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
      push_cast; ring_nf
  have li := Module.End.eigenvectors_linearIndependent' (LinearMap.mulLeft ℚ_[p] B - LinearMap.mulRight ℚ_[p] B) (fun k : ℕ => (k : ℚ_[p]) * L) (fun a b e => Nat.cast_injective (mul_right_cancel₀ L0 e)) (fun k => A ^ k)
    fun k => ⟨Module.End.mem_eigenspace_iff.2 (hk k), fun z => n ⟨k, z⟩⟩
  have := li.finite_of_isNoetherian
  exact not_finite ℕ
variable [IsUltrametricDist M] [FiniteDimensional ℚ_[p] M]
theorem fr_uni {u A : M} (a : laL p u A) (n : IsNilpotent A) : ∃ j : ℕ, IsNilpotent (u ^ p ^ j - 1) := by
  let S : NonUnitalSubalgebra ℚ_[p] M :=
    { carrier := {B | ∃ C, B = A * C ∧ Commute A C}
      add_mem' := fun ⟨C, e, c⟩ ⟨D, f, d⟩ => ⟨C + D, by rw [e, f, mul_add], c.add_right d⟩
      zero_mem' := ⟨0, by simp, .zero_right A⟩
      mul_mem' := fun ⟨C, e, c⟩ ⟨D, f, d⟩ => ⟨C * (A * D), by rw [e, f, mul_assoc], c.mul_right ((Commute.refl A).mul_right d)⟩
      smul_mem' := fun r _ ⟨C, e, c⟩ => ⟨r • C, by rw [e, mul_smul_comm], c.smul_right r⟩ }
  obtain ⟨j, hj⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_prime_pow_one_of_isLog a)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))).exists
  obtain ⟨C, e, c⟩ := sub_one_mem_of_log_mem S hj (isLog_pow a _) (nsmul_mem (show A ∈ S from ⟨1, by simp, .one_right A⟩) _)
  obtain ⟨m, z⟩ := n
  exact ⟨j, m, by rw [e, c.mul_pow, z, zero_mul]⟩
theorem isLogarithm_oneParameter_smul {X : ℤ_[p] → M} (c : Continuous X) (h0 : X 0 = 1) (hm : ∀ a b, X (a + b) = X a * X b) {A} (a : laL p (X 1) A) (z : ℤ_[p]) : laL p (X z) ((z : ℚ_[p]) • A) := by
  have pw : ∀ (z : ℤ_[p]) (n : ℕ), X z ^ n = X (n * z) := fun z n => by
    induction n with
    | zero => simp [h0]
    | succ n i => rw [pow_succ, i, ← hm]; congr 1; push_cast; ring
  obtain ⟨j, hj⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_prime_pow_one_of_isLog a)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))).exists
  have r1 : (p : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_prime_pos_and_le_half (p := p)).1.le (by linarith [(inv_prime_pos_and_le_half (p := p)).2.1])
  have cj : Continuous fun z : ℤ_[p] => X ((p ^ j : ℕ) * z) := c.comp (continuous_const.mul continuous_id)
  have nr : ∀ z : ℤ_[p], ‖X ((p ^ j : ℕ) * z) - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := fun z => PadicInt.denseRange_natCast.induction_on z (isClosed_le (cj.sub continuous_const).norm continuous_const) fun n => by
    rw [mul_comm, ← pw, ← mul_one ((p ^ j : ℕ) : ℤ_[p]), ← pw]; exact norm_pow_sub_one_le₆ hj r1 n
  choose B hB using fun z => exists_isLog_of_norm_sub_one_le (nr z)
  have cB : Continuous B := continuous_iff_continuousAt.2 fun z => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun y => by
    have := norm_log_sub_log_sub_le_half (nr y) (nr z) (hB y) (hB z)
    rw [← sub_add_cancel (B y - B z) (X ((p ^ j : ℕ) * y) - X ((p ^ j : ℕ) * z))]
    exact norm_add_le_of_le_ultrametric₃ (this.trans (by linarith [norm_nonneg (X ((p ^ j : ℕ) * y) - X ((p ^ j : ℕ) * z))])) le_rfl) (tendsto_iff_norm_sub_tendsto_zero.1 (cj.tendsto z)))
  have eB : ∀ z : ℤ_[p], B z = (z : ℚ_[p]) • (p ^ j) • A := fun z => PadicInt.denseRange_natCast.induction_on z (isClosed_eq cB ((continuous_subtype_val.smul continuous_const))) fun n => by
    have := isLog_pow (isLog_pow a (p ^ j)) n
    rw [pw, mul_one, pw, mul_comm] at this
    rw [tendsto_nhds_unique (hB n) this, PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
  obtain ⟨A', a'⟩ := exists_log_of_tendsto_pow_one (p := p) (u := X z) (by
    have : Tendsto (fun k : ℕ => ((p ^ k : ℕ) : ℤ_[p]) * z) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [PadicInt.norm_p]; linarith [(inv_prime_pos_and_le_half (p := p)).2.1] : ‖(p : ℤ_[p])‖ < 1)).mul_const z
    have t := (c.tendsto _).comp this
    rw [h0] at t
    exact t.congr fun k => by rw [pw]; rfl)
  have := isLog_pow a' (p ^ j)
  rw [pw] at this
  have e := (tendsto_nhds_unique this (hB z)).trans (eB z)
  rw [smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[p], ← Nat.cast_smul_eq_nsmul ℚ_[p] _ ((z : ℚ_[p]) • A)] at e
  rwa [← smul_right_injective M (Nat.cast_ne_zero.2 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) : ((p ^ j : ℕ) : ℚ_[p]) ≠ 0) e]
omit [NormedRing M] [NormedAlgebra ℚ_[p] M] [IsUltrametricDist M] [FiniteDimensional ℚ_[p] M] in
theorem fr_q {q : ℤ_[p]ˣ} (h : ‖(q : ℤ_[p]) - 1‖ < 1) : ∃ c : ℚ_[p], laL p ((q : ℤ_[p]) : ℚ_[p]) c ∧ lm p (zC p q) = algebraMap _ _ c ∧ (c = 0 ↔ IsOfFinOrder q) := by
  obtain ⟨y, e⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 h
  have n1 : ‖((q : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ := by
    have := congrArg (fun x : ℤ_[p] => ‖x‖) e
    simp only [norm_mul, PadicInt.norm_p] at this
    rw [show ((q : ℤ_[p]) : ℚ_[p]) - 1 = (((q : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) by push_cast; rfl, ← PadicInt.norm_def, this]
    exact mul_le_of_le_one_right (inv_prime_pos_and_le_half (p := p)).1.le y.norm_le_one
  obtain ⟨c, a⟩ := exists_log_of_tendsto_pow_one (p := p) (u := ((q : ℤ_[p]) : ℚ_[p])) (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa using norm_pow_prime_pow_sub_le₃ n1 (v := 1) (by simp [(inv_prime_pos_and_le_half (p := p)).1.le]) le_rfl n)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_prime_pos_and_le_half (p := p)).1.le (by linarith [(inv_prime_pos_and_le_half (p := p)).2.1] : (p : ℝ)⁻¹ < 1)).mul_const ‖((q : ℤ_[p]) : ℚ_[p]) - 1‖)))
  refine ⟨c, a, Tendsto.limUnder_eq ((((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto _).comp a).congr fun k => by simp; exact .inl rfl), fun z => ?_, fun f => ?_⟩
  · obtain ⟨k, sk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_prime_pow_one_of_isLog a)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))).exists
    have := sub_one_mem_of_log_mem ⊥ sk (isLog_pow a _) (by simp [z])
    rw [NonUnitalAlgebra.mem_bot, sub_eq_zero] at this
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : p.Prime).pos k, Units.ext (Subtype.ext (by simpa using this))⟩
  · obtain ⟨k, k0, u⟩ := isOfFinOrder_iff_pow_eq_one.1 f
    have := isLog_pow a k
    rw [← PadicInt.coe_pow, ← Units.val_pow_eq_pow_val, u] at this
    simpa [k0.ne'] using tendsto_nhds_unique this log_one_eq_zero
end ProPGrothendieck.SO.A
