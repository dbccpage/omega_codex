import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.ClearingDenominators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.BoundedBasis.DualVectors

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {D : PDc p h R} {n : ℕ} (hG : spectralNormMultiplicative D.toPB n)

theorem exists_matrix_clearing_denominators {m : ℕ} (W : Matrix (Fin m) (Fin m) (bkΦ hG)) (hW : ∀ i k, W i k ∈ convergentFractionSubfield hG) :
    ∃ (V : Matrix (Fin m) (Fin m) (IteratedPowerSeries D.K)) (q : IteratedPowerSeries D.K), (∀ i k, D.IsConvergentOverSubfield n (V i k)) ∧ D.IsConvergentOverSubfield n q ∧ q ≠ 0 ∧
      V.map (toLevelFractionField hG) = toLevelFractionField hG q • W := by
  classical
  choose a b ha hb hb0 hab using hW
  have hO : ∀ s : Finset (Fin m × Fin m), D.IsConvergentOverSubfield n (∏ x ∈ s, b x.1 x.2) := fun s => convergent_prod _ _ fun x _ => hb _ _
  refine ⟨Matrix.of fun i k => a i k * ∏ x ∈ Finset.univ.erase (i, k), b x.1 x.2, ∏ x : Fin m × Fin m, b x.1 x.2,
    fun i k => convergent_mul (ha i k) (hO _), hO _, Finset.prod_ne_zero_iff.2 fun x _ => hb0 _ _, ?_⟩
  ext i k
  rw [map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hab,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i, k)), toLevelFractionField_mul hG (levelRing_of_convergent (ha i k)) (levelRing_of_convergent (hO _)),
    toLevelFractionField_mul hG (levelRing_of_convergent (hb i k)) (levelRing_of_convergent (hO _))]
  have := toLevelFractionField_ne_zero hG (levelRing_of_convergent (hb i k)) (hb0 i k)
  field_simp

theorem OP_io2 {f : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) : D.IsConvergentOverSubfield n (io2 f) := by
  refine ⟨(twoVarTate_planeInvolution_iff_and_gaussNorm f).1.2 hf.1, fun i j => ?_⟩
  rw [planeCoeff_planeInvolution]
  exact D.F.mul_mem (D.F.pow_mem (D.F.neg_mem D.F.one_mem) _) (hf.2 i j)

variable {n' : ℕ} {CE : ℝ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}

theorem exists_tri_of_gram_inv_norm_le (hF : D.Frame n n' D.F CE e g) {C : ℝ} (hC : 0 ≤ C) (hD : spectralNormBoundsComponents D.toPB n C)
    (W : Matrix (Fin D.m) (Fin D.m) (bkΦ hG)) (hW : ∀ i k, W i k ∈ convergentFractionSubfield hG) (hd : W.det ≠ 0)
    (hup : ∀ k, ‖∑ i, W i k • fun r => toLevelFractionField hG (e i r)‖ ≤ 1)
    (hinv : ∀ i k, ‖(Wᵀ * (gramMatrixInPlane g).map (toLevelFractionField hG) * W.map (fractionFieldInvolution hG))⁻¹ i k‖ ≤ C * (p : ℝ) ^ n) :
    ∃ V q, D.Tri n C e g V q := by
  obtain ⟨V, q, hV, hq, hq0, hVW⟩ := exists_matrix_clearing_denominators hG W hW
  have he : ∀ i r, D.A n D.F (e i r) := fun i r => (hF.1 i).1.1 r
  have hVA : ∀ i k, D.A n D.F (V i k) := fun i k => levelRing_of_convergent (hV i k)
  have hj : ∀ i k, toLevelFractionField hG (V i k) = toLevelFractionField hG q * W i k := fun i k => congrFun (congrFun hVW i) k
  have hq1 := toLevelFractionField_ne_zero hG (levelRing_of_convergent hq) hq0
  have hqp := ga_pos_of_T2 hq.1 hq0
  refine ⟨V, q, hV, hq, hq0, fun h0 => ?_, fun k r T u hu hT a ha => ?_, ?_⟩
  · have := (toLevelFractionField_det_and_adjugate hG V hVA).1
    rw [h0, toLevelFractionField_zero, hVW, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ hq1) hd this.symm
  · refine (hD _ _ _ hu hT a ha).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hA : ∀ i, D.A n D.F (V i k * e i r) := fun i => levelRing_mul (hVA i k) (he i r)
    have e1 : toLevelFractionField hG (∑ i, V i k * e i r) = toLevelFractionField hG q * (∑ i, W i k • fun r => toLevelFractionField hG (e i r)) r := by
      rw [toLevelFractionField_sum hG _ _ fun i _ => hA i, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [toLevelFractionField_mul hG (hVA i k) (he i r), hj, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← norm_toLevelFractionField hG (levelRing_sum _ _ fun i _ => hA i), e1, norm_mul, norm_toLevelFractionField_of_convergent hG hq]
    exact mul_le_of_le_one_right hqp.le ((norm_le_pi_norm _ r).trans (hup k))
  · intro G hGe i k
    have hGe' : G = Vᵀ * gramMatrixInPlane g * V.map io2 := hGe
    have m1 : ∀ i k, D.IsConvergentOverSubfield n ((Vᵀ * gramMatrixInPlane g) i k) := fun i k => by
      rw [mul_apply]
      exact convergent_sum _ _ fun l _ => convergent_mul (hV l i) (gramMatrixInPlane_O hF l k)
    have hGO : ∀ i k, D.IsConvergentOverSubfield n (G i k) := fun i k => by
      rw [hGe', mul_apply]
      exact convergent_sum _ _ fun l _ => convergent_mul (m1 i l) (OP_io2 (hV l k))
    set Gr := Wᵀ * (gramMatrixInPlane g).map (toLevelFractionField hG) * W.map (fractionFieldInvolution hG) with hGr
    set c := toLevelFractionField hG q * fractionFieldInvolution hG (toLevelFractionField hG q) with hc
    have e1 : G.map (toLevelFractionField hG) = c • Gr := by
      have a1 : (V.map io2).map (toLevelFractionField hG) = fractionFieldInvolution hG (toLevelFractionField hG q) • W.map (fractionFieldInvolution hG) := by
        ext i k
        rw [map_apply, map_apply, ← fractionFieldInvolution_j hG (hVA i k), hj, map_mul]
        rfl
      rw [hGe', matrix_map_mul_toLevelFractionField hG (Vᵀ * gramMatrixInPlane g) (V.map io2) (fun i k => levelRing_of_convergent (m1 i k)) (fun i k => levelRing_of_convergent (OP_io2 (hV i k))),
        matrix_map_mul_toLevelFractionField hG Vᵀ (gramMatrixInPlane g) (fun i k => hVA k i) (fun i k => levelRing_of_convergent (gramMatrixInPlane_O hF i k)), a1, transpose_map, hVW,
        transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hc0 : c ≠ 0 := mul_ne_zero hq1 ((map_ne_zero _).2 hq1)
    have hcn : ‖c‖ = D.ga n q ^ 2 := by rw [hc, norm_mul, fractionFieldInvolution_norm, norm_toLevelFractionField_of_convergent hG hq, sq]
    have hGd : IsUnit Gr.det := by
      have : (W.map (fractionFieldInvolution hG)).det = fractionFieldInvolution hG W.det := ((fractionFieldInvolution hG).map_det W).symm
      rw [hGr, det_mul, det_mul, det_transpose, this]
      exact (mul_ne_zero (mul_ne_zero hd (gramMatrixInPlane_leftMulJacobian hG hF)) ((map_ne_zero _).2 hd)).isUnit
    have e2 : c • (c • Gr).adjugate = (c • Gr).det • Gr⁻¹ := by
      have a1 := adjugate_mul (c • Gr)
      have a2 := congrArg (· * Gr⁻¹) a1
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, mul_nonsing_inv Gr hGd, Matrix.mul_one,
        Matrix.one_mul] at a2
      exact a2
    obtain ⟨M', -, d1, d2⟩ := exists_subring_matrix_det_adjugate (convergentSeriesSubring D.toPB n) G (fun i k => mem_convergentSeriesSubring.2 (hGO i k))
    have o1 : D.IsConvergentOverSubfield n G.det := d1 ▸ mem_convergentSeriesSubring.1 M'.det.2
    have o2 : D.IsConvergentOverSubfield n (G.adjugate i k) := d2 i k ▸ mem_convergentSeriesSubring.1 (M'.adjugate i k).2
    obtain ⟨j1, j2⟩ := toLevelFractionField_det_and_adjugate hG G (fun i k => levelRing_of_convergent (hGO i k))
    have e3 := congrArg norm (congrFun (congrFun e2 i) k)
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul, hcn, norm_mul, ← e1, ← j1, ← j2,
      norm_toLevelFractionField_of_convergent hG o1, norm_toLevelFractionField_of_convergent hG o2] at e3
    rw [mul_comm, e3, mul_comm]
    exact mul_le_mul_of_nonneg_right (hinv i k) (g2_nonneg (D.r_pos n) (D.ρ_pos n) _)

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
