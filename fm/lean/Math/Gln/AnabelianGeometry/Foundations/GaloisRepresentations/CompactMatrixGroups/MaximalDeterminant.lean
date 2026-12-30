import Mathlib
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.MaximalDeterminant
theorem int {l : ℕ} [Fact l.Prime] {x : PadicAlgCl l} (hx : ‖x‖ ≤ 1) : IsIntegral ℤ_[l] x := by
  have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[l]) x)
  rw [← PadicAlgCl.spectralNorm_eq] at hx
  unfold spectralNorm at hx
  rw [spectralValue_le_one_iff hmon] at hx
  have hl : minpoly ℚ_[l] x ∈ lifts (algebraMap ℤ_[l] ℚ_[l]) := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hx n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hmon
  refine ⟨q, hqm, ?_⟩
  rw [IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l] (PadicAlgCl l), ← eval₂_map, hq]
  exact minpoly.aeval ℚ_[l] x
variable {F : Type} [NormedField F] {d : ℕ}
theorem lat (S : Set (Fin d → F)) (hS : IsCompact S) (h1 : ∀ i, Pi.single i 1 ∈ S) :
    ∃ Q : Matrix (Fin d) (Fin d) F, Q.det ≠ 0 ∧ (∀ j, (fun i => Q i j) ∈ S) ∧ ∀ v ∈ S, ∀ i, ‖(Q⁻¹ *ᵥ v) i‖ ≤ 1 := by
  have hc : IsCompact (Set.univ.pi fun _ : Fin d => S) := isCompact_univ_pi fun _ => hS
  have m1 : (fun i => Pi.single i 1) ∈ Set.univ.pi fun _ : Fin d => S := fun i _ => h1 i
  have ct : Continuous fun M : Fin d → Fin d → F => ‖(Matrix.of M).det‖ :=
    (Continuous.matrix_det (A := fun M : Fin d → Fin d → F => Matrix.of M) continuous_id).norm
  obtain ⟨M, hM, hx⟩ := hc.exists_isMaxOn ⟨_, m1⟩ ct.continuousOn
  have e1 : (Matrix.of fun i : Fin d => (Pi.single i 1 : Fin d → F)) = 1 := by
    ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have h0 : 1 ≤ ‖(Matrix.of M).det‖ := by
    have := hx m1
    simp only [Set.mem_setOf_eq, e1, det_one, norm_one] at this
    exact this
  have h2 : (Matrix.of M)ᵀ.det ≠ 0 := by
    rw [det_transpose]; intro h; rw [h, norm_zero] at h0; linarith
  refine ⟨(Matrix.of M)ᵀ, h2, fun j => hM j trivial, fun v hv i => ?_⟩
  have h3 := congrFun (det_smul_inv_mulVec_eq_cramer _ v (isUnit_iff_ne_zero.2 h2)) i
  rw [cramer_transpose_apply, det_transpose, Pi.smul_apply, smul_eq_mul] at h3
  have m2 : Function.update M i v ∈ Set.univ.pi fun _ : Fin d => S := fun j _ => by
    by_cases h : j = i
    · subst h; simpa using hv
    · rw [Function.update_of_ne h]; exact hM j trivial
  have h4 : ‖((Matrix.of M).updateRow i v).det‖ ≤ ‖(Matrix.of M).det‖ := hx m2
  rw [← h3, norm_mul] at h4
  exact (mul_le_iff_le_one_right (by linarith)).1 h4
variable [IsUltrametricDist F]
theorem norm_mul_entry_le₄ {A B : Matrix (Fin d) (Fin d) F} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hA : ∀ i j, ‖A i j‖ ≤ r) (hB : ∀ i j, ‖B i j‖ ≤ s) (i j) :
    ‖(A * B) i j‖ ≤ r * s := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) hr
theorem norm_one_add_pow_sub_entry_le {x : Matrix (Fin d) (Fin d) F} {r : ℝ} (hr : 0 ≤ r) (r1 : r ≤ 1) (hx : ∀ i j, ‖x i j‖ ≤ r) (m : ℕ) :
    ∀ i j, ‖((1 + x) ^ m - 1 - (m : F) • x) i j‖ ≤ r * r := by
  induction m with
  | zero => intro i j; simp [mul_nonneg hr hr]
  | succ m ih =>
    intro i j
    have e : (1 + x) ^ (m + 1) - 1 - ((m + 1 : ℕ) : F) • x = ((1 + x) ^ m - 1 - (m : F) • x) + (((1 + x) ^ m - 1 - (m : F) • x) * x + (m : F) • (x * x)) := by
      rw [pow_succ]; push_cast
      simp only [mul_add, sub_mul, add_smul, one_smul, mul_one, one_mul, smul_mul_assoc]; abel
    rw [e, Matrix.add_apply, Matrix.add_apply]
    have rr := mul_nonneg hr hr
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih i j) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)))
    · exact (norm_mul_entry_le₄ rr hr ih hx i j).trans (mul_le_of_le_one_right rr r1)
    · rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F m)).trans (norm_mul_entry_le₄ hr hr hx hx i j)
theorem one {A : Matrix (Fin d) (Fin d) F} (hA : ∀ i j, ‖(A - 1) i j‖ < 1)
    (h : ∀ r : ℝ, 0 < r → ∃ m : ℕ, ‖(m : F)‖ = 1 ∧ ∀ i j, ‖(A ^ m - 1) i j‖ < r) : A = 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, A = 1 + x := ⟨A - 1, by abel⟩
  rw [add_sub_cancel_left] at hA
  rw [add_eq_left]
  ext i j
  have : Nonempty (Fin d × Fin d) := ⟨(i, j)⟩
  obtain ⟨⟨a, b⟩, hm⟩ := Finite.exists_max fun q : Fin d × Fin d => ‖x q.1 q.2‖
  by_contra hne
  have r0 : 0 < ‖x a b‖ := (norm_pos_iff.2 hne).trans_le (hm (i, j))
  obtain ⟨m, m1, m2⟩ := h _ r0
  have h1 := (norm_one_add_pow_sub_entry_le r0.le (hA a b).le (fun i j => hm (i, j)) m a b).trans_lt (mul_lt_of_lt_one_right r0 (hA a b))
  have h2 := IsUltrametricDist.norm_add_le_max (((1 + x) ^ m - 1) a b) (-((1 + x) ^ m - 1 - (m : F) • x) a b)
  rw [norm_neg] at h2
  have h3 := h2.trans_lt (max_lt (m2 a b) h1)
  rw [Matrix.sub_apply _ ((m : F) • x), neg_sub, add_sub_cancel, Matrix.smul_apply, smul_eq_mul, norm_mul, m1, one_mul] at h3
  exact lt_irrefl _ h3
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.MaximalDeterminant
