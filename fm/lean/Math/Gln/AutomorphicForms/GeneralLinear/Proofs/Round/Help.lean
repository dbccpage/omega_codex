import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.TranslateDifferenceBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.RoundPart1
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k]
abbrev ru (x : kˣ) : (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom x
theorem box_mul {x y : Ad k} {a b : ℝ} (hx : x ∈ box a) (hy : y ∈ box b) : x * y ∈ box (a * b) :=
  ⟨by rw [map_mul]; exact norm_mul_le_of_le hx.1 hy.1, fun v => by
    rw [map_mul, norm_mul]; exact mul_le_one₀ (hx.2 v) (norm_nonneg _) (hy.2 v)⟩
theorem zr_box (L : IdeleLogNormProperties k) {x c : ℝ} (h : x ≤ c) : (zr k x).val ∈ box (Real.exp (c / Module.finrank ℚ k)) :=
  ⟨by rw [(L.zr x).2.1, norm_algebraMap', Real.norm_of_nonneg (Real.exp_nonneg _)]; gcongr, fun v => by simp [(L.zr x).2.2]⟩
theorem den (A : AdeleComponentProperties k) {Q : Set (Ad k)} (h : IsCompact Q) : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ Q, IsIntegralAdele₂ ((N : Ad k) * x) := by
  have i : ∀ (N : ℕ) x, IsIntegralAdele₂ x → IsIntegralAdele₂ ((N : Ad k) * x) := fun N x a v => by
    have := (A.alg N).2.2.2 ⟨N, by simp⟩ v
    rw [map_natCast] at this
    rw [map_mul, norm_mul]; exact mul_le_one₀ this (norm_nonneg _) (a v)
  refine h.induction_on ⟨1, one_ne_zero, by simp⟩ (fun s t a ⟨N, b, c⟩ => ⟨N, b, fun x d => c x (a d)⟩)
    (fun s t ⟨N, a, b⟩ ⟨N', a', b'⟩ => ⟨N * N', mul_ne_zero a a', fun x d => d.elim (fun d => ?_) fun d => ?_⟩) fun x _ => ?_
  · rw [Nat.cast_mul, mul_comm (N : Ad k), mul_assoc]; exact i _ _ (b x d)
  · rw [Nat.cast_mul, mul_assoc]; exact i _ _ (b' x d)
  · obtain ⟨N, a, b⟩ := A.den x
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((A.opn.2.preimage (continuous_const_mul _)).mem_nhds b), N, a, fun _ c => c⟩
theorem bnd (A : AdeleComponentProperties k) (L : IdeleLogNormProperties k) {Q : Set (Ad k)} (h : IsCompact Q) : ∃ b : (Ad k)ˣ, ∀ x ∈ Q, b.val * x ∈ box 1 := by
  obtain ⟨N, N0, a⟩ := den A h
  obtain ⟨C, hC⟩ := h.exists_bound_of_continuousOn (A.cont.1.comp (continuous_const_mul (N : Ad k))).continuousOn
  refine ⟨zr k (-C * Module.finrank ℚ k) * ru (.mk0 (N : k) (Nat.cast_ne_zero.2 N0)), fun x hx => ?_⟩
  have := box_mul (zr_box L (x := -C * Module.finrank ℚ k) le_rfl) (show _ ∈ box (Real.exp C) from
    ⟨(hC x hx).trans (by linarith [Real.add_one_le_exp C]), a x hx⟩)
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne'), ← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  simpa [mul_assoc] using this
theorem ln_inv (L : IdeleLogNormProperties k) (a : (Ad k)ˣ) : ln a⁻¹ = -ln a := by
  have := L.mul a⁻¹ a; have := L.mul 1 1; simp only [inv_mul_cancel, mul_one] at *; linarith
theorem ln_le (L : IdeleLogNormProperties k) {a : (Ad k)ˣ} {r : k} (r0 : r ≠ 0) (h : a.val * algebraMap k _ r ∈ box 1) : ln a ≤ 0 := by
  simpa [L.mul, L.rat] using L.le (a * ru (.mk0 r r0)) 1 h
theorem dia_val {R : Type} [CommRing R] (n : ℕ) (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R).val = z.val • 1 := by
  simp [blockScalarDiagonal, smul_one_eq_diagonal]
theorem cont_uni {n i : ℕ} : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, Matrix.of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩
theorem cont_col {n l : ℕ} : Continuous (RankinSelbergDefinitions.col l : (Fin l → Ad k) → G k n) :=
  cont_uni.comp (continuous_pi fun p => by split_ifs <;> fun_prop)
theorem cont_el {n : ℕ} (a b) : Continuous fun g : G k n => g.val a b := Units.continuous_val.matrix_elem a b
theorem cont_mv {n : ℕ} (i) : Continuous fun p : G k n × (Fin n → Ad k) => (p.1.val *ᵥ p.2) i :=
  continuous_finset_sum Finset.univ (f := fun j (p : G k n × (Fin n → Ad k)) => p.1.val i j * p.2 j) fun j _ =>
    ((cont_el i j).comp' continuous_fst).mul ((continuous_apply j).comp' continuous_snd)
end GeneralLinearForms.Proofs₂.RoundPart1
