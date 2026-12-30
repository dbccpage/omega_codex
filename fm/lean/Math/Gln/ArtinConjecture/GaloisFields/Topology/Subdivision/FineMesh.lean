import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.GeometricHypotheses
import Gln.ArtinConjecture.GaloisFields.Assembly.FundamentalChain.FineChain
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SubdivisionArgument
open ArtinGalois.Z Matrix
open scoped Classical ComplexOrder

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem quad_bound (D : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) (hD : ∀ i j, ‖D i j‖ ≤ ε) (w : Fin N → ℂ) :
    ‖star w ⬝ᵥ D *ᵥ w‖ ≤ N * (N * (ε * ‖w‖)) * ‖w‖ := by
  simp only [dotProduct, mulVec, Pi.star_apply]
  calc ‖∑ i, star (w i) * ∑ j, D i j * w j‖ ≤ ∑ i, ‖star (w i) * ∑ j, D i j * w j‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (N * (ε * ‖w‖)) * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, norm_star, mul_comm]
        refine mul_le_mul ?_ (norm_le_pi_norm w i) (norm_nonneg _) (by
          have := (norm_nonneg (D i i)).trans (hD i i); positivity)
        calc ‖∑ j, D i j * w j‖ ≤ ∑ j, ‖D i j * w j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin N, ε * ‖w‖ := Finset.sum_le_sum fun j _ => by
              rw [norm_mul]
              exact mul_le_mul (hD i j) (norm_le_pi_norm w j) (norm_nonneg _)
                ((norm_nonneg (D i j)).trans (hD i j))
          _ = N * (ε * ‖w‖) := by simp
    _ = N * (N * (ε * ‖w‖)) * ‖w‖ := by simp; ring

theorem quad_ratio (X : Setup K N) {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (σ : X.Φ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ C, ∀ y' ∈ C, dist y y' < δ → ∀ w : Fin N → ℂ,
      (star w ⬝ᵥ (hm (y σ))⁻¹ *ᵥ w).re ≤ 2 * (star w ⬝ᵥ (hm (y' σ))⁻¹ *ᵥ w).re := by
  obtain ⟨c, c0, hc⟩ := ArtinGaloisProofs.FineMeshShortVectors.inv_lower X hC hCc σ
  let f : X.H → (Fin N → Fin N → ℂ) := fun y i j => (hm (y σ))⁻¹ i j
  have hf : ContinuousOn f C := fun x hx => by
    have hinv : ContinuousAt (fun y : X.H => (hm (y σ))⁻¹) x := by
      refine (continuousAt_matrix_inv _ ?_).comp (ArtinGaloisProofs.StabilizerFiniteness.hm_continuous₂.comp (continuous_apply σ)).continuousAt
      simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hCc hx σ).det_pos.ne'
    refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_)
    exact (continuous_id.matrix_elem i j).continuousAt.comp hinv
  have hu := hC.uniformContinuousOn_of_continuous hf
  have hε : 0 < c / ((N : ℝ) * N + 1) := by positivity
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 hu _ hε
  refine ⟨δ, δ0, fun y hy y' hy' hd w => ?_⟩
  have hdist := hδ y hy y' hy' hd
  have hD : ∀ i j, ‖((hm (y σ))⁻¹ - (hm (y' σ))⁻¹) i j‖ ≤ c / ((N : ℝ) * N + 1) := fun i j => by
    rw [dist_eq_norm] at hdist
    exact ((norm_le_pi_norm (fun j => (f y - f y') i j) j).trans (norm_le_pi_norm (f y - f y') i)).trans hdist.le
  have hb := quad_bound _ _ hD w
  have e : star w ⬝ᵥ (hm (y σ))⁻¹ *ᵥ w = star w ⬝ᵥ (hm (y' σ))⁻¹ *ᵥ w +
      star w ⬝ᵥ ((hm (y σ))⁻¹ - (hm (y' σ))⁻¹) *ᵥ w := by
    rw [sub_mulVec, dotProduct_sub]; ring
  have hre := Complex.re_le_norm (star w ⬝ᵥ ((hm (y σ))⁻¹ - (hm (y' σ))⁻¹) *ᵥ w)
  have hq := hc y' hy' w
  have hN : (N : ℝ) * (N * (c / ((N : ℝ) * N + 1) * ‖w‖)) * ‖w‖ ≤ c * ‖w‖ ^ 2 := by
    have h1 : (N : ℝ) * N * (c / ((N : ℝ) * N + 1)) ≤ c := by
      calc (N : ℝ) * N * (c / ((N : ℝ) * N + 1)) = c * ((N : ℝ) * N / ((N : ℝ) * N + 1)) := by ring
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by positivity)) c0.le
        _ = c := mul_one c
    have h2 : (N : ℝ) * (N * (c / ((N : ℝ) * N + 1) * ‖w‖)) * ‖w‖ = (N * N * (c / ((N : ℝ) * N + 1))) * ‖w‖ ^ 2 := by
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  rw [e, Complex.add_re]
  linarith

theorem uniformLengthRatioContinuity_holds : UniformLengthRatioContinuity := by
  intro K _ _ N X d t ht
  have hcv := ArtinGaloisProofs.CapProductCycle.cone_convex X
  have hC : IsCompact (convexHull ℝ (Set.range t)) := (Set.finite_range t).isCompact_convexHull ℝ
  set C := convexHull ℝ (Set.range t) with hCdef
  have hCc : C ⊆ X.cone := convexHull_min (Set.range_subset_iff.2 ht) hcv
  choose δσ hδσ0 hδσ using quad_ratio X hC hCc
  have hd : Continuous X.detProduct₂ := continuous_finsetProd _ fun σ _ =>
    Complex.continuous_re.comp (ArtinGaloisProofs.StabilizerFiniteness.hm_continuous₂.comp (continuous_apply σ)).matrix_det
  by_cases hne : C.Nonempty
  swap
  · exact ⟨1, one_pos, fun y hy => absurd ⟨y, hy⟩ hne⟩
  obtain ⟨μ, μ0, hμ⟩ := hC.exists_forall_le' hd.continuousOn (a := 0)
    fun x hx => ArtinGaloisProofs.FineMeshShortVectors.detProduct_pos_on_cone X (hCc hx)
  obtain ⟨δd, δd0, hδd⟩ := Metric.uniformContinuousOn_iff.1 (hC.uniformContinuousOn_of_continuous hd.continuousOn) μ μ0
  have hne' : Nonempty X.Φ := Fintype.card_pos_iff.1 (ArtinGaloisProofs.z4trunc.card_pos X)
  set δ0 := min δd (Finset.univ.inf' Finset.univ_nonempty δσ)
  have hδ0 : 0 < δ0 := lt_min δd0 ((Finset.lt_inf'_iff _).2 fun σ _ => hδσ0 σ)
  refine ⟨δ0 / 2, by positivity, fun y hy y' hy' hyy q v => ?_⟩
  have hlt : dist y y' < δ0 := by rw [dist_eq_norm]; linarith
  have hlt1 : dist y y' < δd := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt2 : ∀ σ, dist y y' < δσ σ := fun σ => lt_of_lt_of_le hlt
    ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ σ)))
  have hv : X.columnLength y v ≤ 2 * X.columnLength y' v := by
    rw [Setup.columnLength, Setup.columnLength, Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ => hδσ σ y hy y' hy' (hlt2 σ) _
  have hv0 : 0 ≤ X.columnLength y' v := Finset.sum_nonneg fun σ _ => by
    obtain ⟨c, c0, hc⟩ := ArtinGaloisProofs.FineMeshShortVectors.inv_lower X hC hCc σ
    exact le_trans (mul_nonneg c0.le (sq_nonneg _)) (hc y' hy' _)
  have hdet : X.detProduct₂ y ≤ 2 * X.detProduct₂ y' := by
    have h1 := hδd y hy y' hy' hlt1
    rw [Real.dist_eq] at h1
    have h2 := hμ y' hy'
    linarith [le_abs_self (X.detProduct₂ y - X.detProduct₂ y')]
  have ha : 0 ≤ Setup.adet q.out := (ArtinGaloisProofs.z6quo.adelicDet_pos₃ q.out).le
  have hm : X.m (y, q) ≤ 2 * X.m (y', q) := by
    rw [ArtinGaloisProofs.FineMeshShortVectors.m_out, ArtinGaloisProofs.FineMeshShortVectors.m_out]
    nlinarith
  have hm0 : 0 ≤ X.m (y', q) := by
    rw [ArtinGaloisProofs.FineMeshShortVectors.m_out]; exact mul_nonneg (ArtinGaloisProofs.FineMeshShortVectors.detProduct_pos_on_cone X (hCc hy')).le ha
  have hm0' : 0 ≤ X.m (y, q) := by
    rw [ArtinGaloisProofs.FineMeshShortVectors.m_out]; exact mul_nonneg (ArtinGaloisProofs.FineMeshShortVectors.detProduct_pos_on_cone X (hCc hy)).le ha
  have hp0 : (0 : ℝ) ≤ 1 / (N * Fintype.card X.Φ) := by positivity
  have hp1 : (1 : ℝ) / (N * Fintype.card X.Φ) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast X.pos
    have h2 : (1 : ℝ) ≤ Fintype.card X.Φ := by exact_mod_cast ArtinGaloisProofs.z4trunc.card_pos X
    nlinarith
  have hpow : X.m (y, q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) ≤
      2 * X.m (y', q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) := by
    calc X.m (y, q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ))
        ≤ (2 * X.m (y', q)) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) := Real.rpow_le_rpow hm0' hm hp0
      _ = (2 : ℝ) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) * X.m (y', q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) :=
          Real.mul_rpow (by norm_num) hm0
      _ ≤ 2 * X.m (y', q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm0 _)
          calc (2 : ℝ) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
            _ = 2 := Real.rpow_one 2
  show X.columnLength y v * X.m (y, q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) ≤
    4 * (X.columnLength y' v * X.m (y', q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)))
  have := mul_le_mul hv hpow (Real.rpow_nonneg hm0' _) (by linarith)
  linarith

end ArtinGaloisProofs.SubdivisionArgument
