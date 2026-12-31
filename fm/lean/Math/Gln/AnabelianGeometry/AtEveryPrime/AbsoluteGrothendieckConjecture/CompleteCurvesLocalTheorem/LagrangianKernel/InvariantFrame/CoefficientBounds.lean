import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.CoefficientBounds
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Frames
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.HorizontalCycles

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R) {n : ℕ} {CE : ℝ}
  {e : Fin D.m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}

theorem gram_bP_sum_frame_eq_X_mul_C_vecMul_atEveryPrime (hF : D.Frame n ⊤ CE e g) (f : Fin D.m → PowerSeries D.K) (k : Fin D.m) :
    bP D.Bm (∑ l, (C (f l) : IteratedPowerSeries D.K) • e l) (e k) = X * C ((f ᵥ* tateMatrixToSeries g) k) := by
  simp only [b_left, hF.2.2.2.1, Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, tateMatrixToSeries,
    Matrix.map_apply, Subring.subtype_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem frameGram_mul_inv_atEveryPrime (hF : D.Frame n ⊤ CE e g) : tateMatrixToSeries g * tateMatrixToSeries g⁻¹ = 1 := by
  rw [tateMatrixToSeries, tateMatrixToSeries, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hF.2.2.1, Matrix.map_one _ (map_zero _) (map_one _)]

theorem frame_coefficients_injective_atEveryPrime (hF : D.Frame n ⊤ CE e g) {G G' : Matrix (Fin D.m) (Fin D.m) (PowerSeries D.K)}
    (hG : ivC (fun i => wg D.cu (e i)) G = ivC (fun i => wg D.cu (e i)) G') : G = G' := by
  ext1 l i
  have h1 : (fun l => G l i) ᵥ* tateMatrixToSeries g = (fun l => G' l i) ᵥ* tateMatrixToSeries g := by
    funext k
    have h2 := gram_bP_sum_frame_eq_X_mul_C_vecMul_atEveryPrime D hF (fun l => G l i) k
    have h3 := gram_bP_sum_frame_eq_X_mul_C_vecMul_atEveryPrime D hF (fun l => G' l i) k
    have h4 : bP D.Bm (ivC e G i - ivC e G' i) (e k) = 0 := bP_eq_zero_of_wedge_cu_eq_zero_atEveryPrime D (by
      rw [wedge_sub_eq_zero_iff, wedge_ivC, wedge_ivC]; exact congrFun hG i) (hF.1 k).1.2.2.1
    rw [bP, sub_dotProduct, sub_eq_zero] at h4
    replace h2 : bP D.Bm (∑ l, (C (G' l i) : IteratedPowerSeries D.K) • e l) (e k) = _ := h4.symm.trans h2
    rw [h3] at h2
    exact (PowerSeries.C_injective (mul_left_cancel₀ PowerSeries.X_ne_zero h2)).symm
  have h2 := congrArg (· ᵥ* tateMatrixToSeries g⁻¹) h1
  simp only [Matrix.vecMul_vecMul, frameGram_mul_inv_atEveryPrime D hF, Matrix.vecMul_one] at h2
  exact congrFun h2 l

theorem gn_C_eq_g1₂_atEveryPrime (f : TT D.K (D.ρ n)) :
    D.gn n (C (f : PowerSeries D.K) : IteratedPowerSeries D.K) = g1 (D.ρ n) (f : PowerSeries D.K) := by
  rw [(D.toPBAtEveryPrime.componentNorm_eq_and_mul (T2_C₂_atEveryPrime D f) (A_top_C₂_atEveryPrime D f)).1, PBAtEveryPrime.ga, (T2_C (D.toPBAtEveryPrime.r_pos n) (D.toPBAtEveryPrime.ρ_pos n) _).2]

theorem frame_coefficient_le_norm_wedge_atEveryPrime (hF : D.Frame n ⊤ CE e g) : ∃ c1 : ℝ, 0 < c1 ∧ ∀ (f : Fin D.m → TT D.K (D.ρ n)) (i : Fin D.m),
    c1 * g1 (D.ρ n) (f i : PowerSeries D.K) ≤
      ‖fun q => D.gn n (wg D.cu (∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • e l) q)‖ := by
  obtain ⟨E0, hE0⟩ := Finite.exists_le (fun q : Fin D.m × Fin R => D.gn n (e q.1 q.2))
  obtain ⟨B0, hB0⟩ := Finite.exists_le (fun q : Fin D.m × Fin D.m =>
    g1 (D.ρ n) ((g⁻¹ q.1 q.2 : TT D.K (D.ρ n)) : PowerSeries D.K))
  obtain ⟨j0, hj0⟩ := exists_cu_ne_zero₂_atEveryPrime D
  have hXA : D.A n ⊤ (X * D.cu j0) := A_top_mul₂_atEveryPrime D (D.toPBAtEveryPrime.A_T2 n (T2_X (D.toPBAtEveryPrime.r_pos n) (D.toPBAtEveryPrime.ρ_pos n)).1
    fun _ _ => Subfield.mem_top _) (A_top_cuspVector_atEveryPrime D j0)
  have hr : 0 < D.gn n (X * D.cu j0) := lt_of_le_of_ne (D.toPBAtEveryPrime.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 fun h0 =>
    mul_ne_zero PowerSeries.X_ne_zero hj0 ((D.toPBAtEveryPrime.componentNorm_eq_zero_iff hXA).mp h0.symm)
  set ρ0 := D.gn n (X * D.cu j0)
  set E := max 1 E0
  set B := max 1 B0
  have hE : 0 < E := lt_max_of_lt_left one_pos
  have hB : 0 < B := lt_max_of_lt_left one_pos
  refine ⟨ρ0 / (B * E), by positivity, fun f i => ?_⟩
  have hw := (hor_sum_C_smul_atEveryPrime D (fun l => (hF.1 l).1) f).2.2.2
  have hgr := gram_bP_sum_frame_eq_X_mul_C_vecMul_atEveryPrime D hF (fun l => (f l : PowerSeries D.K))
  set w := ∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • e l
  set N := ‖fun q => D.gn n (wg D.cu w q)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hv : ∀ k, ((fun l => (f l : PowerSeries D.K)) ᵥ* tateMatrixToSeries g) k = ((f ᵥ* g) k : TT D.K (D.ρ n)) := by
    intro k; simp [Matrix.vecMul, dotProduct, tateMatrixToSeries]
  have hφ : ∀ k, g1 (D.ρ n) (((f ᵥ* g) k : TT D.K (D.ρ n)) : PowerSeries D.K) ≤ N * E / ρ0 := by
    intro k
    have h1 := fun r => gn_mulVec_le₂_atEveryPrime D
      (fun i j => ⟨D.toPBAtEveryPrime.levelRing_mono_subfield n le_top (D.B_A n i j).1, (D.B_A n i j).2⟩) (v := fun r => io2 (e k r))
      (fun r => (D.toPBAtEveryPrime.A_io2 ((hF.1 k).1.1 r)).1) hE.le
      (fun r => (D.toPBAtEveryPrime.A_io2 ((hF.1 k).1.1 r)).2.1 ▸ (hE0 (k, r)).trans (le_max_right _ _)) r
    have h2 : D.gn n (bP D.Bm w (e k) * D.cu j0) ≤ N * E := by
      rw [← wedge_cu_contraction_eq_bP_mul_atEveryPrime D w (hF.1 k).1.2.2.1]
      exact gn_sum_le₃_atEveryPrime D Finset.univ (fun r => A_top_mul₂_atEveryPrime D (hw _) (h1 r).1) (by positivity) fun r =>
        (D.toPBAtEveryPrime.componentNorm_mul_le (hw _) (h1 r).1).trans
          (mul_le_mul (gn_le_pi_norm₂_atEveryPrime D (wg D.cu w) _) (h1 r).2 (D.toPBAtEveryPrime.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 hN)
    rw [hgr, hv, mul_comm X, mul_assoc, gn_C_mul₃_atEveryPrime D _ hXA] at h2
    rw [le_div_iff₀ hr]; exact h2
  have e1 : (C (f i : PowerSeries D.K) : IteratedPowerSeries D.K) = ∑ k, C ((g⁻¹ k i : TT D.K (D.ρ n)) : PowerSeries D.K) *
      C (((f ᵥ* g) k : TT D.K (D.ρ n)) : PowerSeries D.K) := by
    have : f = (f ᵥ* g) ᵥ* g⁻¹ := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hF.2.2.1, Matrix.vecMul_one]
    conv_lhs => rw [this]
    generalize f ᵥ* g = φ
    simp [Matrix.vecMul, dotProduct, mul_comm]
  have h3 : g1 (D.ρ n) (f i : PowerSeries D.K) ≤ B * (N * E / ρ0) := by
    rw [← gn_C_eq_g1₂_atEveryPrime, e1]
    refine gn_sum_le₃_atEveryPrime D _ (fun k => A_top_mul₂_atEveryPrime D (A_top_C₂_atEveryPrime D _) (A_top_C₂_atEveryPrime D _)) (by positivity) fun k => ?_
    rw [gn_C_mul₃_atEveryPrime D _ (A_top_C₂_atEveryPrime D _)]
    exact mul_le_mul ((hB0 (k, i)).trans (le_max_right _ _)) (gn_C_eq_g1₂_atEveryPrime D _ ▸ hφ k) (D.toPBAtEveryPrime.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 hB.le
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  field_simp

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
