import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.StabiliserLogarithm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem matrixNorm_sum_smul_le {N : ℕ} (y : Fin d → ℂ) (b : Fin d → Mat ℂ N) :
    nm (∑ a, y a • b a) ≤ ‖y‖ * ∑ a, nm (b a) := by
  classical
  have h1 : ∀ s : Finset (Fin d), nm (∑ a ∈ s, y a • b a) ≤ ∑ a ∈ s, ‖y‖ * nm (b a) := by
    intro s
    refine Finset.induction_on s (by simp [nm]) ?_
    intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 := (nm_smul (y a) (b a)).trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm y a) (matrixNorm_nonneg₅ _))
    exact (nm_add _ _).trans (by linarith)
  simpa [Finset.mul_sum] using h1 Finset.univ

theorem chart_onto {W : Submodule ℂ (Ten ℂ J (g + g))} {b : Fin d → Mat ℂ (g + g)}
    (hb : LinearIndependent ℂ b) (hW : (Submodule.span ℂ (Set.range b) : Set _) = stabL W)
    {γ : (Fin d → ℂ) → Mat ℂ (g + g)} (h0 : γ 0 = 1) (hγ : ∀ᶠ z in nhds 0, γ z ∈ stabG W)
    (hd : ∀ i j, HasStrictFDerivAt (fun z => γ z i j)
      (∑ a, b a i j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) a) 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ ρ > (0 : ℝ), ∀ M ∈ stabG W, nm (M - 1) ≤ ρ → ∃ z, ‖z‖ ≤ R ∧ γ z = M := by
  classical
  obtain ⟨π, hπ⟩ := (Fintype.linearCombination ℂ b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective hb.fintypeLinearCombination_injective)
  have hπT : ∀ y : Fin d → ℂ, π (∑ a, y a • b a) = y := by
    intro y
    have := LinearMap.congr_fun hπ y
    simpa [Fintype.linearCombination_apply] using this
  have hπc : ∀ X : Mat ℂ (g + g), π X = ∑ i, ∑ j, X i j • π (Matrix.single i j 1) := by
    intro X
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  obtain ⟨Cc, hCc0, hπb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Mat ℂ (g + g), ‖π X‖ ≤ C * nm X := by
    refine ⟨∑ i, ∑ j, ‖π (Matrix.single i j (1 : ℂ))‖, by positivity, fun X => ?_⟩
    rw [hπc]
    calc ‖∑ i, ∑ j, X i j • π (Matrix.single i j 1)‖
        ≤ ∑ i, ∑ j, ‖X i j • π (Matrix.single i j (1 : ℂ))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, ‖π (Matrix.single i j (1 : ℂ))‖ * nm X := by
          gcongr with i _ j _
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_entry_le_matrixNorm₂ X i j) (norm_nonneg _)
      _ = (∑ i, ∑ j, ‖π (Matrix.single i j (1 : ℂ))‖) * nm X := by
          simp only [Finset.sum_mul]
  set Kb : ℝ := ∑ a, nm (b a) with hKb
  have hKb0 : 0 ≤ Kb := Finset.sum_nonneg fun a _ => matrixNorm_nonneg₅ _
  have hrep : ∀ X ∈ stabL W, ∑ a, (π X) a • b a = X := by
    intro X hX
    have hX' : X ∈ Submodule.span ℂ (Set.range b) := by
      have : X ∈ (Submodule.span ℂ (Set.range b) : Set (Mat ℂ (g + g))) := by
        rw [hW]; exact hX
      exact this
    obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hX'
    rw [hπT]
  set r : ℝ := 1 / (4 * (Cc * Kb + 1)) with hr
  have hden : 0 < 4 * (Cc * Kb + 1) := by positivity
  have hr0 : 0 < r := by positivity
  have hr1 : r * (4 * (Cc * Kb + 1)) = 1 := by rw [hr]; field_simp
  have hrle : r ≤ 1 := by nlinarith [mul_nonneg hCc0 hKb0]
  have hrc : 2 * r * Cc * Kb ≤ 1 / 2 := by nlinarith [mul_nonneg hCc0 hKb0]
  have hinj : ∀ X ∈ stabL W, ∀ X' ∈ stabL W, nm X ≤ r → nm X' ≤ r →
      π (NormedSpace.exp X - 1) = π (NormedSpace.exp X' - 1) → X = X' := by
    intro X hX X' hX' hXn hX'n he
    set u := π (X - X') with hu
    have hdiff : X - X' = ∑ a, u a • b a := by
      rw [hu, map_sub]
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [hrep X hX, hrep X' hX']
    have hE : π (NormedSpace.exp X - NormedSpace.exp X' - (X - X')) = -u := by
      have e1 : NormedSpace.exp X - NormedSpace.exp X' - (X - X')
          = (NormedSpace.exp X - 1) - (NormedSpace.exp X' - 1) - (X - X') := by abel
      rw [e1, map_sub, map_sub, he, hu]; abel
    have hn1 : ‖u‖ ≤ Cc * (2 * r * nm (X - X')) := by
      have := hπb (NormedSpace.exp X - NormedSpace.exp X' - (X - X'))
      rw [hE, norm_neg] at this
      exact this.trans (mul_le_mul_of_nonneg_left (entryNorm_exp_sub_exp_sub_le hXn hX'n hrle) hCc0)
    have hn2 : nm (X - X') ≤ ‖u‖ * Kb := by rw [hdiff]; exact matrixNorm_sum_smul_le u b
    have hn3 : ‖u‖ ≤ (2 * r * Cc * Kb) * ‖u‖ := by
      have := mul_le_mul_of_nonneg_left hn2 (by positivity : (0 : ℝ) ≤ Cc * (2 * r))
      nlinarith
    have hn4 : ‖u‖ ≤ (1 / 2) * ‖u‖ :=
      hn3.trans (mul_le_mul_of_nonneg_right hrc (norm_nonneg _))
    have hu0 : u = 0 := norm_le_zero_iff.1 (by nlinarith [norm_nonneg u])
    rw [← sub_eq_zero, hdiff, hu0]
    simp
  obtain ⟨ε0, hε0, hlog⟩ := exists_log_stab ℂ g J
  have hlog1 : ∀ T ∈ stabG W, nm (T - 1) ≤ ε0 →
      ∃ Y ∈ stabL W, NormedSpace.exp Y = T ∧ nm Y ≤ 2 * nm (T - 1) := by
    intro T hT hTn
    have hsp : IsSymplecticMatrix (1 : Mat ℂ (g + g)) := by simp [IsSymplecticMatrix]
    obtain ⟨Y, hY, hYe, hYn⟩ := hlog W 1 T hsp hT (by simpa using hTn)
    exact ⟨Y, hY, hYe, by simpa using hYn⟩
  set ε1 : ℝ := min ε0 (r / 2) with hε1
  have hε1p : 0 < ε1 := lt_min hε0 (half_pos hr0)
  have hf : HasStrictFDerivAt (fun z => π (γ z - 1)) (ContinuousLinearMap.id ℂ (Fin d → ℂ)) 0 := by
    have e : (fun z => π (γ z - 1)) = fun z => ∑ i, ∑ j,
        (γ z i j - (1 : Mat ℂ (g + g)) i j) • π (Matrix.single i j 1) := by
      funext z; rw [hπc]; rfl
    rw [e]
    have hs := HasStrictFDerivAt.sum (u := Finset.univ) fun i _ =>
      HasStrictFDerivAt.sum (u := Finset.univ) fun j _ =>
        ((hd i j).sub_const ((1 : Mat ℂ (g + g)) i j)).smul_const (π (Matrix.single i j 1))
    convert hs using 1
    · funext z; simp
    · refine ContinuousLinearMap.ext fun z => ?_
      rw [ContinuousLinearMap.id_apply]
      conv_lhs => rw [← hπT z, hπc]
      simp [ContinuousLinearMap.sum_apply, Matrix.sum_apply, mul_comm]
  have hf' : HasStrictFDerivAt (fun z => π (γ z - 1))
      ((ContinuousLinearEquiv.refl ℂ (Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) 0 := by
    rw [ContinuousLinearEquiv.coe_refl]; exact hf
  have hm := hf'.map_nhds_eq_of_equiv
  have hF0 : π (γ 0 - 1) = 0 := by rw [h0, sub_self, map_zero]
  rw [hF0] at hm
  have hcont : ∀ i j, ContinuousAt (fun z => γ z i j) 0 := fun i j => (hd i j).continuousAt
  have hnm : Filter.Tendsto (fun z => nm (γ z - 1)) (nhds 0) (nhds 0) := by
    have : Filter.Tendsto (fun z => ∑ i, ∑ j, ‖γ z i j - (1 : Mat ℂ (g + g)) i j‖) (nhds 0)
        (nhds (∑ i, ∑ j, ‖γ 0 i j - (1 : Mat ℂ (g + g)) i j‖)) :=
      tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
        ((hcont i j).sub continuousAt_const).norm
    simpa [h0, nm] using this
  have hev : ∀ᶠ z in nhds (0 : Fin d → ℂ), γ z ∈ stabG W ∧ nm (γ z - 1) ≤ ε1 :=
    hγ.and (hnm (Iic_mem_nhds hε1p))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hs0 : 0 < min R (δ / 2) := lt_min hR (half_pos hδ)
  have hs : (fun z => π (γ z - 1)) '' Metric.closedBall 0 (min R (δ / 2)) ∈ nhds (0 : Fin d → ℂ) := by
    have : (fun z => π (γ z - 1)) '' Metric.closedBall 0 (min R (δ / 2)) ∈
        Filter.map (fun z => π (γ z - 1)) (nhds 0) :=
      Filter.image_mem_map (Metric.closedBall_mem_nhds (0 : Fin d → ℂ) hs0)
    rwa [hm] at this
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨min ε1 (η / (2 * (Cc + 1))), lt_min hε1p (by positivity), ?_⟩
  intro M hM hMn
  have hMn1 : nm (M - 1) ≤ ε1 := hMn.trans (min_le_left _ _)
  have hMn2 : nm (M - 1) ≤ η / (2 * (Cc + 1)) := hMn.trans (min_le_right _ _)
  have hlt : Cc * (η / (2 * (Cc + 1))) < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hCc0 hη.le]
  have hv : π (M - 1) ∈ Metric.ball (0 : Fin d → ℂ) η := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt ((hπb _).trans (mul_le_mul_of_nonneg_left hMn2 hCc0)) hlt
  obtain ⟨z, hz, hzF⟩ := hsub hv
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  refine ⟨z, hz.trans (min_le_left _ _), ?_⟩
  have hzδ : dist z 0 < δ := by
    rw [dist_zero_right]
    linarith [min_le_right R (δ / 2)]
  obtain ⟨hγs, hγn⟩ := hball hzδ
  have hε10 : ε1 ≤ ε0 := min_le_left _ _
  have hε1r : ε1 ≤ r / 2 := min_le_right _ _
  obtain ⟨X, hX, hXe, hXn⟩ := hlog1 M hM (hMn1.trans hε10)
  obtain ⟨X', hX', hX'e, hX'n⟩ := hlog1 (γ z) hγs (hγn.trans hε10)
  have hXX : X' = X := hinj X' hX' X hX (by linarith) (by linarith)
    (by rw [hX'e, hXe]; exact hzF)
  rw [← hXe, ← hX'e, hXX]

end MumfordTateTateForms
