import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.Antisymmetry

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A hiding TangentKernelIsTranslation
attribute [local instance 100] LieRing.ofAssociativeRing

theorem trace_mul_eq_mul_trace_iterate_lie {C n : Type} [CommRing C] [Fintype n] [DecidableEq n] (a u : Matrix n n C) (N : ℕ) (w : Matrix n n C) :
    (c3H a u N w * a).trace = N * ((fun t => ⁅a, t⁆)^[N] u * w).trace := by
  induction N generalizing w with
  | zero => simp [c3H]
  | succ N ih =>
    rw [c3H, sub_mul, trace_sub, ih, Function.iterate_succ_apply', trace_lie_mul a, ← lie_skew ((fun t => ⁅a, t⁆)^[N] u) w, neg_mul, trace_neg,
      trace_lie_mul, ← lie_skew w a, mul_neg, trace_neg]
    push_cast; ring

theorem fq_smul_add_smul {K C n : Type} [Field K] [CommRing C] [Algebra K C] [Fintype n] [DecidableEq n] (N : ℕ) (hN : N ≠ 0) (a u : Matrix n n C)
    (c d e : K) : fq N (c • a) (d • u + e • a) = (c ^ N * d ^ 2) • fq N a u := by
  rw [fq_add_of_lie_eq_zero N hN _ _ _ (by simp [Ring.lie_def, smul_comm c e]), fq, fq, iterate_lie_smul]
  have : (fun t => ⁅c • a, t⁆)^[N] u = c ^ N • (fun t => ⁅a, t⁆)^[N] u := by
    clear hN
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [Function.iterate_succ_apply', ih]
      simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, pow_succ, mul_comm c]
  rw [this, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, trace_smul]
  congr 1; ring

theorem snd_form_sum_smul_eq_zero {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {η : ℝ} (hη : 0 < η) {N : ℕ} (hN : N ≠ 0)
    (Y : Fin 1 ⊕ Fin 1 → Matrix n n (DualNumber ℂ_[p]))
    (h : ∀ S ∈ symplecticGroup (Fin 1) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → (fq N (matrixActOnFamily S Y (.inl 0)) (matrixActOnFamily S Y (.inr 0))).snd = 0)
    (x u : Fin 1 ⊕ Fin 1 → ℂ_[p]) : (fq N (∑ k, x k • Y k) (∑ k, u k • Y k)).snd = 0 := by
  obtain ⟨P, hP⟩ := c3_pol N Y
  have inj := (algebraMap ℚ_[p] ℂ_[p]).injective
  have : P = 0 := by
    refine MvPolynomial.funext_set (fun j => algebraMap ℚ_[p] ℂ_[p] '' Sum.elim (Sum.elim (fun _ => {t | 2⁻¹ < ‖t‖}) fun _ => {t | ‖t‖ < η / 2})
      (fun _ => Set.univ) j) (fun j => Set.Infinite.image inj.injOn ?_) fun z hz => ?_
    · rcases j with (j | j) | j
      · exact infinite_of_mem_nhds (1 : ℚ_[p]) ((isOpen_lt continuous_const continuous_norm).mem_nhds (by norm_num))
      · exact infinite_of_mem_nhds (0 : ℚ_[p]) ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hη))
      · exact Set.infinite_univ
    · obtain ⟨a, ha, ea⟩ := hz (.inl (.inl 0)) trivial
      obtain ⟨b, hb, eb⟩ := hz (.inl (.inr 0)) trivial
      obtain ⟨c, -, ec⟩ := hz (.inr (.inl 0)) trivial
      obtain ⟨d, -, ed⟩ := hz (.inr (.inr 0)) trivial
      simp only [Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq] at ha hb
      have a0 : a ≠ 0 := by rintro rfl; norm_num at ha
      have := h (fromBlocks 1 (of fun _ _ => b / a) 0 1) ?_ ?_
      · rw [← Sum.elim_comp_inl_inr z, hP, map_zero]
        have e := fq_smul_add_smul N hN (Y (.inl 0) + (b / a) • Y (.inr 0)) (Y (.inr 0)) a (d - c * (b / a)) c
        simp only [matrixActOnFamily, Fintype.sum_sum_type, Fin.sum_univ_one, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, one_apply_eq, one_smul, of_apply, Matrix.zero_apply, zero_smul, zero_add] at this
        simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Function.comp_apply, ← ea, ← eb, ← ec, ← ed, algebraMap_smul]
        convert congrArg TrivSqZeroExt.snd e using 3
        · rw [smul_add, smul_smul, mul_div_cancel₀ _ a0]
        · rw [smul_add, smul_smul, sub_smul]; abel
        · simp [this]
      · rw [SymplecticGroup.mem_iff]
        ext (i | i) (k | k) <;> simp [J, fromBlocks_transpose, fromBlocks_multiply]
      · rintro (i | i) (k | k) <;> simp [Subsingleton.elim i k, hη.le]
        rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [← hP, this, map_zero]
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
