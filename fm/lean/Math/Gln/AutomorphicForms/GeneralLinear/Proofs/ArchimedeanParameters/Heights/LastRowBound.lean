import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Heights.BoxIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Continuity

open Filter Matrix MeasureTheory Set RamanujanSelberg
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightLowerBound
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.CharacterPolarCoordinates

variable {𝕜 : Type} [RCLike 𝕜]

lemma mp_norm (t : 𝕜) (ht : 0 < md t) (s : ℂ) : ‖mp t s‖ = md t ^ s.re := by
  unfold mp; rw [Complex.norm_exp, Real.rpow_def_of_pos ht]; congr 1; simp [mul_comm]

lemma modulus_one₄ : md (1 : 𝕜) = 1 := by unfold md; simp
lemma md_pos {t : 𝕜} (h : t ≠ 0) : 0 < md t := by unfold md; exact pow_pos (norm_pos_iff.2 h) _
lemma modulus_mul₆ (a b : 𝕜) : md (a * b) = md a * md b := by unfold md; rw [norm_mul, mul_pow]

lemma diagonal_unit_one {n : ℕ} : dg (1 : Fin n → 𝕜ˣ) = 1 := by
  apply Units.ext; show Matrix.diagonal _ = _; simp

lemma nb {n : ℕ} {U : Set (GL (Fin n) 𝕜)} (hU : U ∈ 𝓝 1) : ∃ V ∈ 𝓝 (1 : GL (Fin n) 𝕜), ∃ B ∈ 𝓝 (1 : 𝕜),
    ∀ o ∈ V, ∀ s : Fin n → 𝕜ˣ, (∀ i, (s i).val ∈ B) → dg s * o ∈ U := by
  have hc : Continuous (fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜ˣ) => dg p.2 * p.1) :=
    (GeneralLinearForms.Proofs₂.MatrixMapContinuity.continuous_diagonalGL₃.comp continuous_snd).mul continuous_fst
  have h1 : (fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜ˣ) => dg p.2 * p.1) ⁻¹' U ∈ 𝓝 ((1, 1) : GL (Fin n) 𝕜 × (Fin n → 𝕜ˣ)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa [diagonal_unit_one] using hU)
  obtain ⟨V, hV, S, hS, hsub⟩ := mem_nhds_prod_iff.1 h1
  rw [nhds_pi, Filter.mem_pi'] at hS
  obtain ⟨I, T, hT, hTS⟩ := hS
  have hB : (⋂ i, T i) ∈ 𝓝 (1 : 𝕜ˣ) := Filter.iInter_mem.2 hT
  refine ⟨V, hV, Units.val '' (⋂ i, T i), ?_, fun o ho s hs => ?_⟩
  · have := Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds hB
    simpa using this
  · refine hsub (show (o, s) ∈ V ×ˢ S from ⟨ho, hTS fun i _ => ?_⟩)
    obtain ⟨u, hu, e⟩ := hs i
    have e2 : u = s i := Units.ext e
    show s i ∈ T i
    rw [← e2]
    exact Set.mem_iInter.1 hu i

lemma good {n : ℕ} (p : ℝ) : {η : GL (Fin n) 𝕜 | (∀ a b, ‖η.val a b‖ < 2) ∧ 1 / 2 < md η.val.det ^ p} ∈ 𝓝 1 := by
  have h1 : ∀ᶠ η : GL (Fin n) 𝕜 in 𝓝 1, ∀ a b, ‖η.val a b‖ < 2 := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have hc : Continuous fun η : GL (Fin n) 𝕜 => ‖η.val a b‖ := (Units.continuous_val.matrix_elem a b).norm
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    simp only [Units.val_one, Matrix.one_apply]
    split_ifs <;> norm_num
  have h2 : ∀ᶠ η : GL (Fin n) 𝕜 in 𝓝 1, 1 / 2 < md η.val.det ^ p := by
    have hc : Continuous fun η : GL (Fin n) 𝕜 => md η.val.det := continuous_local_modulus.comp (Continuous.matrix_det Units.continuous_val)
    have hc2 : ContinuousAt (fun η : GL (Fin n) 𝕜 => md η.val.det ^ p) 1 :=
      hc.continuousAt.rpow_const (Or.inl (by simp [modulus_one₄]))
    refine continuousAt_const.eventually_lt hc2 ?_
    simp [modulus_one₄]; norm_num
  exact h1.and h2

lemma half_lt_modulus_rpow_mem_nhds_one (n : ℕ) : {t : 𝕜 | ∀ i : Fin n, 1 / 2 < md t ^ (2 * (i.val : ℝ) - n)} ∈ 𝓝 1 := by
  refine eventually_all.2 fun i => ?_
  have hc2 : ContinuousAt (fun t : 𝕜 => md t ^ (2 * (i.val : ℝ) - n)) 1 :=
    continuous_local_modulus.continuousAt.rpow_const (Or.inl (by simp [modulus_one₄]))
  refine continuousAt_const.eventually_lt hc2 ?_
  simp [modulus_one₄]; norm_num

lemma fac {m : ℕ} (T : Fin (m + 1) → 𝕜ˣ) : dg T = blockScalarDiagonal 1 (T 0) * dg (Function.update T 0 1) := by
  apply Units.ext
  show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [diagonal_mul_diagonal]
  congr 1; ext a
  refine Fin.cases ?_ (fun i => ?_) a
  · simp
  · simp [Function.update_of_ne (Fin.succ_ne_zero i)]

lemma det_dia_one_mul {m : ℕ} (τ : 𝕜ˣ) (η : GL (Fin (m + 1)) 𝕜) : (blockScalarDiagonal 1 τ * η).val.det = τ.val * η.val.det := by
  rw [Units.val_mul, det_mul]
  congr 1
  show (Matrix.diagonal _).det = _
  rw [det_diagonal, Fin.prod_univ_succ]
  simp

lemma nrm_le (τ : 𝕜) (r0 : ℝ) (h : md τ < r0) : ‖τ‖ ≤ 1 + r0 := by
  have h0 : 0 < r0 := lt_of_le_of_lt (modulus_nonneg₄ τ) h
  by_cases h1 : ‖τ‖ ≤ 1
  · linarith
  · have := le_self_pow₀ (not_le.1 h1).le (dpos (𝕜 := 𝕜)).ne'
    unfold md at h; linarith

lemma norm_last_row_dia_one_mul_le {m : ℕ} (τ : 𝕜ˣ) (η : GL (Fin (m + 1)) 𝕜) (r0 : ℝ) (h : md τ.val < r0) (hη : ∀ a b, ‖η.val a b‖ < 2) :
    ‖lastRow₃ (blockScalarDiagonal 1 τ * η)‖ ≤ (m + 1 : ℕ) * ((1 + r0) * 2) := by
  have h0 : 0 < r0 := lt_of_le_of_lt (modulus_nonneg₄ _) h
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  unfold lastRow₃
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((1 + r0) * 2) fun a _ => ?_).trans (by simp)
  split_ifs
  · have e : (blockScalarDiagonal 1 τ * η).val a b = (if a.val < 1 then τ.val else 1) * η.val a b := by
      rw [Units.val_mul]
      show ((Matrix.diagonal (fun a : Fin (m + 1) => if a.val < 1 then τ.val else 1) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) * η.val) a b = _
      rw [diagonal_mul]
    rw [e, norm_mul]
    refine mul_le_mul ?_ (hη a b).le (norm_nonneg _) (by positivity)
    split_ifs
    · exact nrm_le _ _ h
    · simp; exact h0.le
  · simp; positivity

end GeneralLinearForms.Proofs₂.HeightLowerBound
