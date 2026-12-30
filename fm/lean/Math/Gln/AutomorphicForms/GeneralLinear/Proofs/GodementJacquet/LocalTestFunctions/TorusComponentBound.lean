import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.UniformlyLocallyConstant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section mat
variable {K : Type} [NormedField K] {n i l : ℕ}

theorem blockTriangular_castAdd_castAdd (a : Mx i K) (y : Fin i → Fin l → K) (d : Mx l K) (p q : Fin i) :
    bm a y d (Fin.castAdd l p) (Fin.castAdd l q) = a p q := by simp [bm]
theorem blockTriangular_natAdd_natAdd (a : Mx i K) (y : Fin i → Fin l → K) (d : Mx l K) (p q : Fin l) :
    bm a y d (Fin.natAdd i p) (Fin.natAdd i q) = d p q := by simp [bm]

theorem dist_bm_lt_of_dist_lt {δ : ℝ} (hδ : 0 < δ) (a a' : Mx i K) (y : Fin i → Fin l → K) (d d' : Mx l K) (h1 : dist a a' < δ)
    (h2 : dist d d' < δ) : dist (of.symm (bm a y d)) (of.symm (bm a' y d')) < δ := by
  refine (dist_pi_lt_iff hδ).2 fun p => (dist_pi_lt_iff hδ).2 fun q => ?_
  show dist (bm a y d p q) (bm a' y d' p q) < δ
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective q
  rcases p with p | p <;> rcases q with q | q
  · simp only [bm, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, of_apply]
    exact ((dist_le_pi_dist (a p) (a' p) q).trans (dist_le_pi_dist a a' p)).trans_lt h1
  · simp only [bm, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₂, of_apply, dist_self]
    exact hδ
  · simp only [bm, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₁, dist_self]
    exact hδ
  · simp only [bm, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₂, of_apply]
    exact ((dist_le_pi_dist (d p) (d' p) q).trans (dist_le_pi_dist d d' p)).trans_lt h2

theorem norm_le_norm_bm (a : Mx i K) (y : Fin i → Fin l → K) (d : Mx l K) : ‖a‖ ≤ ‖of.symm (bm a y d)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => ?_
  have := ent_le (of.symm (bm a y d)) (Fin.castAdd l p) (Fin.castAdd l q)
  rwa [show of.symm (bm a y d) (Fin.castAdd l p) (Fin.castAdd l q) = a p q from blockTriangular_castAdd_castAdd ..] at this
theorem norm_lower_block_le_norm_bm (a : Mx i K) (y : Fin i → Fin l → K) (d : Mx l K) : ‖d‖ ≤ ‖of.symm (bm a y d)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => ?_
  have := ent_le (of.symm (bm a y d)) (Fin.natAdd i p) (Fin.natAdd i q)
  rwa [show of.symm (bm a y d) (Fin.natAdd i p) (Fin.natAdd i q) = d p q from blockTriangular_natAdd_natAdd ..] at this

theorem blk [ProperSpace K] [MeasurableSpace K] (μ : Measure K) {Ψ : Mx (i + l) K → ℂ} (h : IsUniformlyLocallyConstantBounded Ψ) :
    ∃ (N : ℕ) (A : Fin N → Mx i K → ℂ) (D : Fin N → Mx l K → ℂ), (∀ r, IsUniformlyLocallyConstantBounded (A r) ∧ IsUniformlyLocallyConstantBounded (D r)) ∧
      ∀ a d, ∫ y, Ψ (bm a y d) ∂muM μ i l = ∑ r, A r a * D r d := by
  obtain ⟨⟨δ, hδ, h1⟩, R, hR, h2⟩ := h
  have hne : ∀ a d, (∫ y, Ψ (bm a y d) ∂muM μ i l) ≠ 0 → ∃ y, Ψ (bm a y d) ≠ 0 := by
    intro a d h0
    by_contra hc
    push Not at hc
    exact h0 (by simp [hc])
  have hG : IsUniformlyLocallyConstantBounded (fun (a : Mx i K) (d : Mx l K) => ∫ y, Ψ (bm a y d) ∂muM μ i l) := by
    refine ⟨⟨δ, hδ, fun a a' hd => ?_⟩, R, hR, fun a ha => ?_⟩
    · funext d
      exact integral_congr_ae (Eventually.of_forall fun y => h1 _ _ (dist_bm_lt_of_dist_lt hδ a a' y d d hd (by simpa using hδ)))
    · obtain ⟨d, hd⟩ := Function.ne_iff.1 ha
      obtain ⟨y, hy⟩ := hne a d hd
      exact (norm_le_norm_bm a y d).trans (h2 _ hy)
  obtain ⟨N, A, x, hA, hs⟩ := split _ hG
  refine ⟨N, A, fun r d => ∫ y, Ψ (bm (x r) y d) ∂muM μ i l,
    fun r => ⟨hA r, ⟨δ, hδ, fun d d' hd => ?_⟩, R, hR, fun d hd => ?_⟩, hs⟩
  · exact integral_congr_ae (Eventually.of_forall fun y => h1 _ _ (dist_bm_lt_of_dist_lt hδ _ _ y d d' (by simpa using hδ) hd))
  · obtain ⟨y, hy⟩ := hne _ d hd
    exact (norm_lower_block_le_norm_bm _ y d).trans (h2 _ hy)

theorem decay {E : Type} [NormedAddCommGroup E] [ProperSpace E] {Ψ : E → ℂ} (h : IsUniformlyLocallyConstantBounded Ψ) (N : ℕ) :
    ∃ C, ∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ C := by
  obtain ⟨C, hC⟩ := (isLocallyConstant_and_hasCompactSupport_of_ul h).1.continuous.bounded_above_of_compact_support (isLocallyConstant_and_hasCompactSupport_of_ul h).2
  obtain ⟨-, R, hR, h2⟩ := h
  refine ⟨max C 0 * (1 + R) ^ N, fun x => ?_⟩
  by_cases h0 : Ψ x = 0
  · rw [h0, norm_zero, zero_mul]; positivity
  · exact mul_le_mul ((hC x).trans (le_max_left _ _)) (pow_le_pow_left₀ (by positivity) (by linarith [h2 x h0]) N)
      (by positivity) (le_max_right _ _)

theorem fd {Ψ : Mx n K → ℂ} (Kp J : Subgroup (GL (Fin n) K)) (hK : IsCompact (Kp : Set (GL (Fin n) K)))
    (hJ : IsOpen (J : Set (GL (Fin n) K))) (hf : ∀ g ∈ J, lt g Ψ = Ψ) :
    FiniteDimensional ℂ (Submodule.span ℂ {Ψ' | ∃ κ ∈ Kp, Ψ' = lt κ Ψ}) := by
  have hl : IsLocallyConstant (fun κ : GL (Fin n) K => lt κ Ψ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun κ => ?_
    have ho : IsOpen {y : GL (Fin n) K | y * κ⁻¹ ∈ J} := hJ.preimage (continuous_mul_const κ⁻¹)
    filter_upwards [ho.mem_nhds (by simp [J.one_mem])] with y hy
    calc lt y Ψ = lt ((y * κ⁻¹) * κ) Ψ := by rw [inv_mul_cancel_right]
      _ = lt κ (lt (y * κ⁻¹) Ψ) := lt_mul ..
      _ = lt κ Ψ := by rw [hf _ hy]
  refine FiniteDimensional.span_of_finite ℂ ((fin_img hl hK).subset ?_)
  rintro _ ⟨κ, hκ, rfl⟩
  exact ⟨κ, hκ, rfl⟩

theorem uni_inv' {y : GL (Fin n) K} (hy : Uni y) : Uni y⁻¹ := by
  have hb : y.val.BlockTriangular id := fun i j hji => by
    exact (hy i j hji.le).trans (if_neg (ne_of_gt hji))
  letI := y.invertible
  have hbi : (y.val⁻¹).BlockTriangular id := blockTriangular_inv_of_blockTriangular hb
  have hv : y.inv = y.val⁻¹ := coe_units_inv y
  have hd : ∀ j, y.inv j j = 1 := by
    intro j
    have h1 := congrFun (congrFun y.inv_val j) j
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at h1
    · rw [hy j j le_rfl, if_pos rfl, mul_one, one_apply_eq] at h1; exact h1
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hv, hbi hk, zero_mul]
      · rw [hb hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  intro a b hba
  rcases hba.lt_or_eq with h | h
  · rw [if_neg h.ne']; show y.inv a b = 0; rw [hv]; exact hbi h
  · subst h; rw [if_pos rfl]; exact hd b

theorem diag_mul (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) (j : Fin n) : (y * dg t).val j j = t j := by
  rw [Units.val_mul]; show (y.val * diagonal fun i => (t i : K)) j j = _
  rw [mul_diagonal, hy j j le_rfl, if_pos rfl, one_mul]

theorem diag_inv (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) (j : Fin n) :
    ((y * dg t)⁻¹).val j j = ((t j)⁻¹ : Kˣ) := by
  rw [_root_.mul_inv_rev, Units.val_mul]
  show (diagonal (fun i => ((t i)⁻¹ : Kˣ).val) * (y⁻¹).val) j j = _
  rw [diagonal_mul, uni_inv' hy j j le_rfl, if_pos rfl, mul_one]

theorem tr_le (g x : GL (Fin n) K) (C : ℝ) (hg : ∀ a b, ‖g.val a b‖ ≤ C) (hx : ∀ a b, ‖x.val a b‖ ≤ 1) (j : Fin n) :
    ‖(g * x).val j j‖ ≤ n * C := by
  rw [Units.val_mul, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖g.val j k * x.val k j‖ ≤ ∑ _k : Fin n, C := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hx k j)).trans (hg j k)
    _ = n * C := by simp

theorem tr_le' (x g : GL (Fin n) K) (C : ℝ) (hx : ∀ a b, ‖x.val a b‖ ≤ 1) (hg : ∀ a b, ‖g.val a b‖ ≤ C) (j : Fin n) :
    ‖(x * g).val j j‖ ≤ n * C := by
  rw [Units.val_mul, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖x.val j k * g.val k j‖ ≤ ∑ _k : Fin n, C := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hx j k)).trans (hg k j)
    _ = n * C := by simp

theorem bound (g y x : GL (Fin n) K) (t : Fin n → Kˣ) (C : ℝ) (hg : HasEntriesBoundedBy C g) (hy : Uni y) (hx1 : HasEntriesBoundedBy 1 x)
    (he : g = y * dg t * x) (j : Fin n) : max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ n * C := by
  have h1 : g * x⁻¹ = y * dg t := by rw [he]; group
  have h2 : x * g⁻¹ = (y * dg t)⁻¹ := by rw [he]; group
  refine max_le ?_ ?_
  · have := tr_le g x⁻¹ C (fun a b => (hg a b).1) (fun a b => (hx1 a b).2) j
    rwa [h1, diag_mul y t hy] at this
  · have := tr_le' x g⁻¹ C (fun a b => (hx1 a b).1) (fun a b => (hg a b).2) j
    rwa [h2, diag_inv y t hy, Units.val_inv_eq_inv_val, norm_inv] at this
end mat
end GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds
