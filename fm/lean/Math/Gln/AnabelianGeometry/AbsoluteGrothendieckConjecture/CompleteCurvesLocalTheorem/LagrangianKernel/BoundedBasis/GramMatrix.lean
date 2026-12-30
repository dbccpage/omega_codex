import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.EigensectionRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.BoundedBasis.TwistedWedgeAction

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {D : ConstantClassModuloVectorData p h R} {n : ℕ}

theorem InF_of_A₂ {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : InF D.F f := by
  obtain ⟨S, hS⟩ := exists_subring_coeffs_mem_subfield D.F
  obtain ⟨T, g, rfl, hg⟩ := hf
  exact (hS _).1 (S.sum_mem fun a ha => S.mul_mem ((hS _).2 (planeExp_coeffs_mem_subfield (D.β_F a) (D.γ_F a))) ((hS _).2 (hg a ha).2))

theorem bP_eq_sum₂ (v w : Fin R → IteratedPowerSeries D.K) : bP D.Bm v w = ∑ r, v r * ∑ s, D.Bm r s * io2 (w s) := rfl

theorem A_sum_Bm_mul_io2₂ {w : Fin R → IteratedPowerSeries D.K} (hw : ∀ r, D.A n D.F (w r)) (r : Fin R) :
    D.A n D.F (∑ s, D.Bm r s * io2 (w s)) :=
  levelRing_sum _ _ fun s _ => levelRing_mul (D.B_A n r s).1 (D.A_io2 (hw s)).1

theorem A_subfield_cuspVector (r : Fin R) : D.A n D.F (D.cu r) := by
  rw [D.classVectorEqSum]
  exact levelRing_sum _ _ fun a _ => levelRing_mul (levelRing_of_convergent (planeConst_mem_and_gaussNorm_eq_norm (D.io_mem_field _)).1) (D.bracket_mem_levelRing n _ _)

theorem OP_X : D.IsConvergentOverSubfield n (PowerSeries.X : IteratedPowerSeries D.K) := by
  refine ⟨(T2_X (D.r_pos n) (D.ρ_pos n)).1, fun i j => ?_⟩
  simp only [co, PowerSeries.coeff_X]
  split_ifs
  · rw [PowerSeries.coeff_one]
    split_ifs
    exacts [D.F.one_mem, D.F.zero_mem]
  · rw [map_zero]
    exact D.F.zero_mem

theorem bP_wedge_contraction {v w : Fin R → IteratedPowerSeries D.K} (hv : D.d v = 0) (hw : D.d w = 0) (s : Fin R) :
    bP D.Bm (fun r => wg D.cu v (finProdFinEquiv (r, s))) (fun r => wg D.cu w (finProdFinEquiv (r, s))) =
      D.cu s * io2 (D.cu s) * bP D.Bm v w := by
  have e : ∀ u : Fin R → IteratedPowerSeries D.K,
      (fun r => wg D.cu u (finProdFinEquiv (r, s))) = D.cu s • u + (-u s) • D.cu := fun u => by
    ext1 r
    rw [wedge_apply_pair, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hv' : dP D.β D.γ D.δ (D.cu s • v + (-v s) • D.cu) = 0 := by
    rw [fr_d_add, fr_d_smul, fr_d_smul, D.classVectorDerivEqZero, show dP D.β D.γ D.δ v = 0 from hv]
    ring
  have h1 : bP D.Bm D.cu w = 0 := by
    rw [(D.D0 _ _ D.classVectorDerivEqZero hw).1, (D.D0 _ _ hw hw).2, map_zero, neg_zero]
  have h2 : bP D.Bm (D.cu s • v + (-v s) • D.cu) w = D.cu s * bP D.Bm v w + (-v s) * bP D.Bm D.cu w := by
    simp only [bP, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [e, e, fr_b_add, fr_b_smul, fr_b_smul, (D.D0 _ _ hv' hv').2, h2, h1]
  ring

def planeGramMatrix₂ {m : ℕ} (g : Matrix (Fin m) (Fin m) (TT D.K (D.ρ n))) : Matrix (Fin m) (Fin m) (IteratedPowerSeries D.K) :=
  g.map (fun f => (PowerSeries.C (f : PowerSeries D.K) : IteratedPowerSeries D.K))

variable {CE : ℝ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}

theorem exists_cu_mul_io2_cu_mul_X_ne_zero (hF : D.Frame n D.F CE e g) (i : Fin D.m) :
    ∃ s, D.cu s * io2 (D.cu s) * PowerSeries.X ≠ 0 ∧ D.A n D.F (D.cu s * io2 (D.cu s) * PowerSeries.X) := by
  have : ∃ s, D.cu s ≠ 0 := by
    by_contra h0
    push Not at h0
    refine hF.2.1.ne_zero i ?_
    ext1 q
    simp [wg, h0]
  obtain ⟨s, hs⟩ := this
  refine ⟨s, mul_ne_zero (mul_ne_zero hs fun h0 => hs ?_) PowerSeries.X_ne_zero,
    levelRing_mul (levelRing_mul (A_subfield_cuspVector s) (D.A_io2 (A_subfield_cuspVector s)).1) (levelRing_of_convergent OP_X)⟩
  rw [← planeInvolution_planeInvolution (D.cu s), h0, map_zero]

theorem mul_gramMatrix_eq_sum_wedge (hF : D.Frame n D.F CE e g) (s : Fin R) (i k : Fin D.m) :
    D.cu s * io2 (D.cu s) * PowerSeries.X * planeGramMatrix₂ g i k = ∑ r, wg D.cu (e i) (finProdFinEquiv (r, s)) *
      ∑ t, D.Bm r t * io2 (wg D.cu (e k) (finProdFinEquiv (t, s))) := by
  have := bP_wedge_contraction (hF.1 i).1.2.2.1 (hF.1 k).1.2.2.1 s
  rw [hF.2.2.2.1 i k, bP_eq_sum₂, ← mul_assoc] at this
  exact this.symm

theorem OP_gramMatrix_entry (hF : D.Frame n D.F CE e g) (i k : Fin D.m) : D.IsConvergentOverSubfield n (planeGramMatrix₂ g i k) := by
  constructor
  · refine (T2_C (D.r_pos n) (D.ρ_pos n) _).1.2 ?_
    have := (mem_TT _).1 (g i k).2
    rwa [abs_of_pos (D.ρ_pos n)] at this
  · obtain ⟨s, s1, s2⟩ := exists_cu_mul_io2_cu_mul_X_ne_zero hF i
    refine InF_of_InF_mul (InF_of_A₂ s2) s1 (InF_of_A₂ (n := n) ?_)
    rw [mul_gramMatrix_eq_sum_wedge hF]
    exact levelRing_sum _ _ fun r _ => levelRing_mul ((hF.1 i).1.2.2.2 _) (A_sum_Bm_mul_io2₂ (fun t => (hF.1 k).1.2.2.2 _) r)

theorem gramMatrix_det_ne_zero_of_frame (hF : D.Frame n D.F CE e g) : (planeGramMatrix₂ g).det ≠ 0 := by
  have := (hF.2.2.1.map ((PowerSeries.C (R := PowerSeries D.K)).comp (TT D.K (D.ρ n)).subtype)).ne_zero
  rwa [RingHom.map_det] at this

variable (hG : spectralNormMultiplicative D.toPB n)

theorem gramMatrix_map_det_ne_zero_of_frame (hF : D.Frame n D.F CE e g) : ((planeGramMatrix₂ g).map (toLevelFractionField hG)).det ≠ 0 := by
  have hA : ∀ i k, D.A n D.F (planeGramMatrix₂ g i k) := fun i k => levelRing_of_convergent (OP_gramMatrix_entry hF i k)
  obtain ⟨M', -, h2, -⟩ := exists_subring_matrix_det_adjugate (bkS D.toPB n) (planeGramMatrix₂ g) (fun i k => (mem_levelSubring_iff _ n).2 (hA i k))
  rw [← (toLevelFractionField_det_and_adjugate hG _ hA).1]
  exact toLevelFractionField_ne_zero hG (h2 ▸ (mem_levelSubring_iff _ n).1 M'.det.2) (gramMatrix_det_ne_zero_of_frame hF)

theorem linearIndependent_wedge_of_frame (hF : D.Frame n D.F CE e g) :
    LinearIndependent (bkΦ hG) (fun i => fun q => toLevelFractionField hG (wg D.cu (e i) q)) := by
  refine Fintype.linearIndependent_iff.2 fun la hla => ?_
  have he : ∀ i q, D.A n D.F (wg D.cu (e i) q) := fun i q => (hF.1 i).1.2.2.2 q
  have h0 : la ᵥ* (planeGramMatrix₂ g).map (toLevelFractionField hG) = 0 := by
    ext k
    obtain ⟨s, s1, s2⟩ := exists_cu_mul_io2_cu_mul_X_ne_zero hF k
    refine mul_left_cancel₀ (toLevelFractionField_ne_zero hG s2 s1) ?_
    have hB := A_sum_Bm_mul_io2₂ (fun t => he k (finProdFinEquiv (t, s)))
    have e1 : ∀ i, toLevelFractionField hG (D.cu s * io2 (D.cu s) * PowerSeries.X) * toLevelFractionField hG (planeGramMatrix₂ g i k) =
        ∑ r, toLevelFractionField hG (wg D.cu (e i) (finProdFinEquiv (r, s))) *
          toLevelFractionField hG (∑ t, D.Bm r t * io2 (wg D.cu (e k) (finProdFinEquiv (t, s)))) := by
      intro i
      rw [← toLevelFractionField_mul hG s2 (levelRing_of_convergent (OP_gramMatrix_entry hF i k)), mul_gramMatrix_eq_sum_wedge hF,
        toLevelFractionField_sum hG _ _ fun r _ => levelRing_mul (he i _) (hB r)]
      exact Finset.sum_congr rfl fun r _ => toLevelFractionField_mul hG (he i _) (hB r)
    have e2 : ∀ q, ∑ i, la i * toLevelFractionField hG (wg D.cu (e i) q) = 0 := fun q => by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hla q
    simp only [vecMul, dotProduct, map_apply, Pi.zero_apply, mul_zero]
    rw [Finset.mul_sum]
    simp only [mul_left_comm _ (la _), e1]
    simp only [Finset.mul_sum Finset.univ _ (la _)]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul, e2, zero_mul]
  exact fun i => congrFun (eq_zero_of_vecMul_eq_zero (gramMatrix_map_det_ne_zero_of_frame hG hF) h0) i

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
