import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Frames
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.BoundedBasis.GramMatrix

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {D : ConstantClassModuloVectorData p h R} {n : ℕ}

variable (hG : spectralNormMultiplicative D.toPB n) {CE : ℝ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K}
  {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}

theorem exists_dual_vector_norm_le₂ (hF : D.Frame n D.F CE e g) (r0 : Fin (R * R)) :
    ∃ z : Fin D.m → bkΦ hG, ((planeGramMatrix₂ g).map (toLevelFractionField hG) *ᵥ z = fun i => -1 * toLevelFractionField hG (wg D.cu (e i) r0)) ∧
      ‖∑ k, fractionFieldInvolution hG (z k) • fun r => toLevelFractionField hG (wg D.cu (e k) r)‖ ≤ |CE| * (p : ℝ) ^ n := by
  obtain ⟨μ, hμ, hb, hsp⟩ := hF.2.2.2.2 r0
  have hQ : D.A n D.F (1 : IteratedPowerSeries D.K) := levelRing_one
  have hA : ∀ i k, D.A n D.F (planeGramMatrix₂ g i k) := fun i k => levelRing_of_convergent (OP_gramMatrix_entry hF i k)
  have he : ∀ i r, D.A n D.F (wg D.cu (e i) r) := fun i r => (hF.1 i).1.2.2.2 r
  have e1 : planeGramMatrix₂ g *ᵥ (fun k => io2 (μ k)) = fun i => -1 * wg D.cu (e i) r0 := by
    ext1 i
    have := hb i
    rw [fr_b_right] at this
    simp only [hF.2.2.2.1] at this
    refine mul_left_cancel₀ (PowerSeries.X_ne_zero (R := PowerSeries D.K)) ?_
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (this.symm.trans (by ring))
    show _ = io2 (μ k) * (PowerSeries.X * planeGramMatrix₂ g i k)
    ring
  obtain ⟨M', -, d1, d2⟩ := exists_subring_matrix_det_adjugate (bkS D.toPB n) (planeGramMatrix₂ g) (fun i k => (mem_levelSubring_iff _ n).2 (hA i k))
  have hd : D.A n D.F (planeGramMatrix₂ g).det := d1 ▸ (mem_levelSubring_iff _ n).1 M'.det.2
  have hadj : ∀ i k, D.A n D.F ((planeGramMatrix₂ g).adjugate i k) := fun i k => d2 i k ▸ (mem_levelSubring_iff _ n).1 (M'.adjugate i k).2
  have ht : ∀ k, D.A n D.F ((planeGramMatrix₂ g).det * io2 (μ k)) := by
    intro k
    have : (planeGramMatrix₂ g).adjugate *ᵥ (planeGramMatrix₂ g *ᵥ fun k => io2 (μ k)) = (planeGramMatrix₂ g).det • fun k => io2 (μ k) := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rw [show (planeGramMatrix₂ g).det * io2 (μ k) = _ from (congrFun this k).symm, e1, mulVec, dotProduct]
    exact levelRing_sum _ _ fun l _ => levelRing_mul (hadj k l) (levelRing_mul (levelRing_neg hQ) (he l r0))
  have hd0 := toLevelFractionField_ne_zero hG hd (gramMatrix_det_ne_zero_of_frame hF)
  refine ⟨fun k => toLevelFractionField hG ((planeGramMatrix₂ g).det * io2 (μ k)) / toLevelFractionField hG (planeGramMatrix₂ g).det, ?_, ?_⟩
  · ext i
    simp only [mulVec, dotProduct, map_apply, ← mul_div_assoc, ← Finset.sum_div]
    rw [div_eq_iff hd0, ← toFractionField_one hG, ← toLevelFractionField_neg hG hQ, ← toLevelFractionField_mul hG (levelRing_neg hQ) (he i r0),
      ← toLevelFractionField_mul hG (levelRing_mul (levelRing_neg hQ) (he i r0)) hd, ← congrFun e1 i, mulVec, dotProduct, Finset.sum_mul]
    simp only [fun k => (toLevelFractionField_mul hG (hA i k) (ht k)).symm]
    rw [← toLevelFractionField_sum hG _ _ fun k _ => levelRing_mul (hA i k) (ht k)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r => ?_
    have hd' := (D.A_io2 hd).1
    have ht' : ∀ k, D.A n D.F (io2 ((planeGramMatrix₂ g).det * io2 (μ k)) * wg D.cu (e k) r) := fun k =>
      levelRing_mul (D.A_io2 (ht k)).1 (he k r)
    have e2 : (∑ k, fractionFieldInvolution hG (toLevelFractionField hG ((planeGramMatrix₂ g).det * io2 (μ k)) / toLevelFractionField hG (planeGramMatrix₂ g).det) • fun r => toLevelFractionField hG (wg D.cu (e k) r)) r =
        toLevelFractionField hG (∑ k, io2 ((planeGramMatrix₂ g).det * io2 (μ k)) * wg D.cu (e k) r) / toLevelFractionField hG (io2 (planeGramMatrix₂ g).det) := by
      rw [toLevelFractionField_sum hG _ _ fun k _ => ht' k, Finset.sum_div, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, map_div₀, fractionFieldInvolution_j hG (ht k), fractionFieldInvolution_j hG hd,
        toLevelFractionField_mul hG (D.A_io2 (ht k)).1 (he k r), div_mul_eq_mul_div]
    have e3 : ∑ k, io2 ((planeGramMatrix₂ g).det * io2 (μ k)) * wg D.cu (e k) r = io2 (planeGramMatrix₂ g).det * wg D.cu (∑ k, μ k • e k) r := by
      rw [wedge_sum_smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, planeInvolution_planeInvolution, mul_assoc]
    have hpos : 0 < D.sp n (io2 (planeGramMatrix₂ g).det) :=
      hG.2 _ hd' fun h0 => gramMatrix_det_ne_zero_of_frame hF (by rw [← planeInvolution_planeInvolution (planeGramMatrix₂ g).det, h0, map_zero])
    obtain ⟨S, hS⟩ := D.A_ring n (le_top : D.F ≤ ⊤)
    have hu : D.A n ⊤ (wg D.cu (∑ k, μ k • e k) r) := by
      rw [wedge_sum_smul_apply]
      exact (hS _).1 (S.sum_mem fun k _ => S.mul_mem ((hS _).2 (hμ k)) ((hS _).2 (levelRing_top_of_levelRing (he k r))))
    rw [e2, norm_div, norm_toLevelFractionField hG (levelRing_sum _ _ fun k _ => ht' k), norm_toLevelFractionField hG hd', e3, div_le_iff₀ hpos, mul_comm]
    refine (D.levelSpectralNorm_mul_le hu (levelRing_top_of_levelRing hd')).trans (mul_le_mul_of_nonneg_right ((hsp r).trans ?_) hpos.le)
    gcongr
    exact le_abs_self _

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
