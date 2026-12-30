import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.BoundedBasis.DualVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.BoundedBasis.GramMatrix

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {D : ConstantClassModuloVectorDataAtEveryPrime p h R} {n : ℕ}
variable (hG : spectralNormMultiplicativeAtEveryPrime D.toPBAtEveryPrime n) {CE : ℝ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K}
  {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}

theorem exists_dual_vector_norm_le₂_atEveryPrime (hF : D.Frame n D.F CE e g) (r0 : Fin (R * R)) :
    ∃ z : Fin D.m → bkΦAtEveryPrime hG, ((planeGramMatrix₂AtEveryPrime g).map (toLevelFractionFieldAtEveryPrime hG) *ᵥ z = fun i => -1 * toLevelFractionFieldAtEveryPrime hG (wg D.cu (e i) r0)) ∧
      ‖∑ k, fractionFieldInvolutionAtEveryPrime hG (z k) • fun r => toLevelFractionFieldAtEveryPrime hG (wg D.cu (e k) r)‖ ≤ |CE| * (p : ℝ) ^ n := by
  obtain ⟨μ, hμ, hb, hsp⟩ := hF.2.2.2.2 r0
  have hQ : D.A n D.F (1 : IteratedPowerSeries D.K) := levelRing_one_atEveryPrime
  have hA : ∀ i k, D.A n D.F (planeGramMatrix₂AtEveryPrime g i k) := fun i k => levelRing_of_convergent_atEveryPrime (OP_gramMatrix_entry_atEveryPrime hF i k)
  have he : ∀ i r, D.A n D.F (wg D.cu (e i) r) := fun i r => (hF.1 i).1.2.2.2 r
  have e1 : planeGramMatrix₂AtEveryPrime g *ᵥ (fun k => io2 (μ k)) = fun i => -1 * wg D.cu (e i) r0 := by
    ext1 i
    have := hb i
    rw [fr_b_right] at this
    simp only [hF.2.2.2.1] at this
    refine mul_left_cancel₀ (PowerSeries.X_ne_zero (R := PowerSeries D.K)) ?_
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (this.symm.trans (by ring))
    show _ = io2 (μ k) * (PowerSeries.X * planeGramMatrix₂AtEveryPrime g i k)
    ring
  obtain ⟨M', -, d1, d2⟩ := exists_subring_matrix_det_adjugate (bkSAtEveryPrime D.toPBAtEveryPrime n) (planeGramMatrix₂AtEveryPrime g) (fun i k => (mem_levelSubring_iff_atEveryPrime _ n).2 (hA i k))
  have hd : D.A n D.F (planeGramMatrix₂AtEveryPrime g).det := d1 ▸ (mem_levelSubring_iff_atEveryPrime _ n).1 M'.det.2
  have hadj : ∀ i k, D.A n D.F ((planeGramMatrix₂AtEveryPrime g).adjugate i k) := fun i k => d2 i k ▸ (mem_levelSubring_iff_atEveryPrime _ n).1 (M'.adjugate i k).2
  have ht : ∀ k, D.A n D.F ((planeGramMatrix₂AtEveryPrime g).det * io2 (μ k)) := by
    intro k
    have : (planeGramMatrix₂AtEveryPrime g).adjugate *ᵥ (planeGramMatrix₂AtEveryPrime g *ᵥ fun k => io2 (μ k)) = (planeGramMatrix₂AtEveryPrime g).det • fun k => io2 (μ k) := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rw [show (planeGramMatrix₂AtEveryPrime g).det * io2 (μ k) = _ from (congrFun this k).symm, e1, mulVec, dotProduct]
    exact levelRing_sum_atEveryPrime _ _ fun l _ => levelRing_mul_atEveryPrime (hadj k l) (levelRing_mul_atEveryPrime (levelRing_neg_atEveryPrime hQ) (he l r0))
  have hd0 := toLevelFractionField_ne_zero_atEveryPrime hG hd (gramMatrix_det_ne_zero_of_frame_atEveryPrime hF)
  refine ⟨fun k => toLevelFractionFieldAtEveryPrime hG ((planeGramMatrix₂AtEveryPrime g).det * io2 (μ k)) / toLevelFractionFieldAtEveryPrime hG (planeGramMatrix₂AtEveryPrime g).det, ?_, ?_⟩
  · ext i
    simp only [mulVec, dotProduct, map_apply, ← mul_div_assoc, ← Finset.sum_div]
    rw [div_eq_iff hd0, ← toFractionField_one_atEveryPrime hG, ← toLevelFractionField_neg_atEveryPrime hG hQ, ← toLevelFractionField_mul_atEveryPrime hG (levelRing_neg_atEveryPrime hQ) (he i r0),
      ← toLevelFractionField_mul_atEveryPrime hG (levelRing_mul_atEveryPrime (levelRing_neg_atEveryPrime hQ) (he i r0)) hd, ← congrFun e1 i, mulVec, dotProduct, Finset.sum_mul]
    simp only [fun k => (toLevelFractionField_mul_atEveryPrime hG (hA i k) (ht k)).symm]
    rw [← toLevelFractionField_sum_atEveryPrime hG _ _ fun k _ => levelRing_mul_atEveryPrime (hA i k) (ht k)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r => ?_
    have hd' := (D.A_io2 hd).1
    have ht' : ∀ k, D.A n D.F (io2 ((planeGramMatrix₂AtEveryPrime g).det * io2 (μ k)) * wg D.cu (e k) r) := fun k =>
      levelRing_mul_atEveryPrime (D.A_io2 (ht k)).1 (he k r)
    have e2 : (∑ k, fractionFieldInvolutionAtEveryPrime hG (toLevelFractionFieldAtEveryPrime hG ((planeGramMatrix₂AtEveryPrime g).det * io2 (μ k)) / toLevelFractionFieldAtEveryPrime hG (planeGramMatrix₂AtEveryPrime g).det) • fun r => toLevelFractionFieldAtEveryPrime hG (wg D.cu (e k) r)) r =
        toLevelFractionFieldAtEveryPrime hG (∑ k, io2 ((planeGramMatrix₂AtEveryPrime g).det * io2 (μ k)) * wg D.cu (e k) r) / toLevelFractionFieldAtEveryPrime hG (io2 (planeGramMatrix₂AtEveryPrime g).det) := by
      rw [toLevelFractionField_sum_atEveryPrime hG _ _ fun k _ => ht' k, Finset.sum_div, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, map_div₀, fractionFieldInvolution_j_atEveryPrime hG (ht k), fractionFieldInvolution_j_atEveryPrime hG hd,
        toLevelFractionField_mul_atEveryPrime hG (D.A_io2 (ht k)).1 (he k r), div_mul_eq_mul_div]
    have e3 : ∑ k, io2 ((planeGramMatrix₂AtEveryPrime g).det * io2 (μ k)) * wg D.cu (e k) r = io2 (planeGramMatrix₂AtEveryPrime g).det * wg D.cu (∑ k, μ k • e k) r := by
      rw [wedge_sum_smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, planeInvolution_planeInvolution, mul_assoc]
    have hpos : 0 < D.sp n (io2 (planeGramMatrix₂AtEveryPrime g).det) :=
      hG.2 _ hd' fun h0 => gramMatrix_det_ne_zero_of_frame_atEveryPrime hF (by rw [← planeInvolution_planeInvolution (planeGramMatrix₂AtEveryPrime g).det, h0, map_zero])
    obtain ⟨S, hS⟩ := D.A_ring n (le_top : D.F ≤ ⊤)
    have hu : D.A n ⊤ (wg D.cu (∑ k, μ k • e k) r) := by
      rw [wedge_sum_smul_apply]
      exact (hS _).1 (S.sum_mem fun k _ => S.mul_mem ((hS _).2 (hμ k)) ((hS _).2 (levelRing_top_of_levelRing_atEveryPrime (he k r))))
    rw [e2, norm_div, norm_toLevelFractionField_atEveryPrime hG (levelRing_sum_atEveryPrime _ _ fun k _ => ht' k), norm_toLevelFractionField_atEveryPrime hG hd', e3, div_le_iff₀ hpos, mul_comm]
    refine (D.levelSpectralNorm_mul_le hu (levelRing_top_of_levelRing_atEveryPrime hd')).trans (mul_le_mul_of_nonneg_right ((hsp r).trans ?_) hpos.le)
    gcongr
    exact le_abs_self _

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
