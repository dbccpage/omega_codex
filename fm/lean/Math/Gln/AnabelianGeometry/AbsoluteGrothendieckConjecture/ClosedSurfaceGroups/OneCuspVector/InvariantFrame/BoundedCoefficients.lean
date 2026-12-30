import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.InvariantFrame.FrameCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.InvariantFrame.ChangeOfFrame

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PDc p h R) {n n' : ℕ} {CE : ℝ}
  {e : Fin D.m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}

theorem gram_bP_sum_frame_eq_X_mul_vecMul (hF : D.Frame n n' ⊤ CE e g) (f : Fin D.m → PowerSeries D.K) (k : Fin D.m) :
    bP D.Bm (∑ l, (C (f l) : IteratedPowerSeries D.K) • e l) (e k) = X * C ((f ᵥ* tateMatrixToSeries g) k) := by
  simp only [b_left, hF.2.2.2.1, Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, tateMatrixToSeries,
    Matrix.map_apply, Subring.subtype_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ivV_mul_ivV_inv_of_frame (hF : D.Frame n n' ⊤ CE e g) : tateMatrixToSeries g * tateMatrixToSeries g⁻¹ = 1 := by
  rw [tateMatrixToSeries, tateMatrixToSeries, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hF.2.2.1, Matrix.map_one _ (map_zero _) (map_one _)]

theorem ivC_injective_of_frame (hF : D.Frame n n' ⊤ CE e g) {G G' : Matrix (Fin D.m) (Fin D.m) (PowerSeries D.K)}
    (hG : ivC e G = ivC e G') : G = G' := by
  ext1 l i
  have h1 : (fun l => G l i) ᵥ* tateMatrixToSeries g = (fun l => G' l i) ᵥ* tateMatrixToSeries g := by
    funext k
    have h2 := gram_bP_sum_frame_eq_X_mul_vecMul D hF (fun l => G l i) k
    have h3 := gram_bP_sum_frame_eq_X_mul_vecMul D hF (fun l => G' l i) k
    have h4 : ivC e G i = ivC e G' i := congrFun hG i
    unfold ivC at h4
    rw [h4, h3] at h2
    exact (PowerSeries.C_injective (mul_left_cancel₀ PowerSeries.X_ne_zero h2)).symm
  have h2 := congrArg (· ᵥ* tateMatrixToSeries g⁻¹) h1
  simp only [Matrix.vecMul_vecMul, ivV_mul_ivV_inv_of_frame D hF, Matrix.vecMul_one] at h2
  exact congrFun h2 l

theorem gn_C_eq_g1 (f : TT D.K (D.ρ n)) :
    D.gn n (C (f : PowerSeries D.K) : IteratedPowerSeries D.K) = g1 (D.ρ n) (f : PowerSeries D.K) := by
  rw [(D.toPB.componentNorm_eq_and_mul (T2_C_of_TT D f) (A_top_C D f)).1, PB.ga, (T2_C (D.toPB.r_pos n) (D.toPB.ρ_pos n) _).2]

theorem frame_coeff_g1_lower_bound (hF : D.Frame n n' ⊤ CE e g) : ∃ c1 : ℝ, 0 < c1 ∧ ∀ (f : Fin D.m → TT D.K (D.ρ n)) (i : Fin D.m),
    c1 * g1 (D.ρ n) (f i : PowerSeries D.K) ≤
      ‖fun r => D.gn n ((∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • e l) r)‖ := by
  obtain ⟨E0, hE0⟩ := Finite.exists_le (fun q : Fin D.m × Fin R => D.gn n (e q.1 q.2))
  obtain ⟨B0, hB0⟩ := Finite.exists_le (fun q : Fin D.m × Fin D.m =>
    g1 (D.ρ n) ((g⁻¹ q.1 q.2 : TT D.K (D.ρ n)) : PowerSeries D.K))
  have hr := D.toPB.r_pos n
  set E := max 1 E0
  set B := max 1 B0
  have hE : 0 < E := lt_max_of_lt_left one_pos
  have hB : 0 < B := lt_max_of_lt_left one_pos
  refine ⟨D.r n / (B * E), by positivity, fun f i => ?_⟩
  have hw := (horizontal_sum_C_smul D (fun l => (hF.1 l).1) f).1
  have hgr := gram_bP_sum_frame_eq_X_mul_vecMul D hF (fun l => (f l : PowerSeries D.K))
  set w := ∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • e l
  set N := ‖fun r => D.gn n (w r)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hv : ∀ k, ((fun l => (f l : PowerSeries D.K)) ᵥ* tateMatrixToSeries g) k = ((f ᵥ* g) k : TT D.K (D.ρ n)) := by
    intro k; simp [Matrix.vecMul, dotProduct, tateMatrixToSeries]
  have hφ : ∀ k, g1 (D.ρ n) (((f ᵥ* g) k : TT D.K (D.ρ n)) : PowerSeries D.K) ≤ N * E / D.r n := by
    intro k
    have hX := T2_X (K := D.K) hr (D.toPB.ρ_pos n)
    have h1 := fun r => gn_mulVec_le D (D.B_A n) (v := fun r => io2 (e k r))
      (fun r => (D.toPB.A_io2 ((hF.1 k).1.1 r)).1) hE.le
      (fun r => (D.toPB.A_io2 ((hF.1 k).1.1 r)).2.1 ▸ (hE0 (k, r)).trans (le_max_right _ _)) r
    have h2 : D.gn n (bP D.Bm w (e k)) ≤ N * E :=
      gn_sum_le₂ D Finset.univ (fun r => A_top_mul D (hw r) (h1 r).1) (by positivity) fun r =>
        (D.toPB.componentNorm_mul_le (hw r) (h1 r).1).trans
          (mul_le_mul (gn_le_pi_norm D w r) (h1 r).2 (D.toPB.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 hN)
    rw [hgr, hv, (D.toPB.componentNorm_eq_and_mul hX.1 (A_top_C D _)).2, PB.ga, hX.2, gn_C_eq_g1] at h2
    rw [le_div_iff₀ hr, mul_comm]; exact h2
  have e1 : (C (f i : PowerSeries D.K) : IteratedPowerSeries D.K) = ∑ k, C ((g⁻¹ k i : TT D.K (D.ρ n)) : PowerSeries D.K) *
      C (((f ᵥ* g) k : TT D.K (D.ρ n)) : PowerSeries D.K) := by
    have : f = (f ᵥ* g) ᵥ* g⁻¹ := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hF.2.2.1, Matrix.vecMul_one]
    conv_lhs => rw [this]
    generalize f ᵥ* g = φ
    simp [Matrix.vecMul, dotProduct, mul_comm]
  have h3 : g1 (D.ρ n) (f i : PowerSeries D.K) ≤ B * (N * E / D.r n) := by
    rw [← gn_C_eq_g1, e1]
    refine gn_sum_le₂ D _ (fun k => A_top_mul D (A_top_C D _) (A_top_C D _)) (by positivity) fun k => ?_
    rw [gn_C_mul₂ D _ (A_top_C D _)]
    exact mul_le_mul ((hB0 (k, i)).trans (le_max_right _ _)) (gn_C_eq_g1 D _ ▸ hφ k) (D.toPB.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 hB.le
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  field_simp

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
