import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.DualVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.ConvergentDenominators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FrameGramMatrix

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {D : PlaneClassDataAtEveryPrime p h R} {n : ℕ}

theorem exists_pow_smul_near_boundary_atEveryPrime {a : Fin h → ℤ_[p]} (ha : ¬ D.InLevelSublattice n a) : ∃ k : ℕ, D.IsConvergentOverSubfield n (D.br ((p : ℤ_[p]) ^ k • a) - 1) ∧
    expConvergenceRadius p / p ≤ D.ga n (D.br ((p : ℤ_[p]) ^ k • a) - 1) := by
  classical
  have hex := exists_Tn_pow_smul_atEveryPrime D.toPBAtEveryPrime n a
  have h1 := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := fun h0 => by
    rw [h0, pow_zero, one_smul] at h1
    exact ha h1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h2 := Nat.find_min hex (m := k) (by omega)
  have hO := convergent_sub_atEveryPrime (D.br_OP_and_ga_eq_one n h1).1 convergent_one_atEveryPrime
  refine ⟨_, hO, le_trans ?_ (g2_le (D.r_pos n) (D.ρ_pos n) hO.1 1 0)⟩
  have e : co (D.br ((p : ℤ_[p]) ^ Nat.find hex • a) - 1) 1 0 = D.β ((p : ℤ_[p]) ^ Nat.find hex • a) := by
    have := co_ex (D.β ((p : ℤ_[p]) ^ Nat.find hex • a)) (D.γ ((p : ℤ_[p]) ^ Nat.find hex • a)) 1 0
    simp only [co, map_sub] at this ⊢
    unfold PBAtEveryPrime.br
    rw [this]
    simp [PowerSeries.coeff_one]
  rw [e, norm_beta_pow_smul_atEveryPrime, hk]
  unfold PBAtEveryPrime.InLevelSublattice at h2
  rw [norm_beta_pow_smul_atEveryPrime, not_lt] at h2
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_le_iff₀ hp]
  refine h2.trans (le_of_eq ?_)
  rw [pow_succ]
  field_simp
variable (hG : spectralNormMultiplicativeAtEveryPrime D.toPBAtEveryPrime n) {n' : ℕ} {CE : ℝ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K}
  {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}

theorem exists_dual_vector_norm_le₃_atEveryPrime (hF : D.Frame n n' D.F CE e g) {Q : IteratedPowerSeries D.K} (hQ : D.A n D.F Q) (r0 : Fin R) {η : Fin R → IteratedPowerSeries D.K}
    (h1 : ∀ r, D.A n' D.F (η r) ∧ D.gn n' (η r) ≤ 1) (h2 : D.d η = 0)
    (h3 : ∀ v, D.d v = 0 → bP D.Bm v η = Q * v r0) :
    ∃ z : Fin D.m → bkΦAtEveryPrime hG, ((planeGramMatrixAtEveryPrime g).map (toLevelFractionFieldAtEveryPrime hG) *ᵥ z = fun i => -toLevelFractionFieldAtEveryPrime hG Q * toLevelFractionFieldAtEveryPrime hG (e i r0)) ∧
      ‖∑ k, fractionFieldInvolutionAtEveryPrime hG (z k) • fun r => toLevelFractionFieldAtEveryPrime hG (e k r)‖ ≤ |CE| * (p : ℝ) ^ n := by
  obtain ⟨μ, hμ, hb, hsp⟩ := hF.2.2.2.2 η (fun r => ⟨levelRing_top_of_levelRing_atEveryPrime (h1 r).1, (h1 r).2⟩) h2
  have hA : ∀ i k, D.A n D.F (planeGramMatrixAtEveryPrime g i k) := fun i k => levelRing_of_convergent_atEveryPrime (gram_entry_convergent_atEveryPrime hF i k)
  have he : ∀ i r, D.A n D.F (e i r) := fun i r => (hF.1 i).1.1 r
  have e1 : planeGramMatrixAtEveryPrime g *ᵥ (fun k => io2 (μ k)) = fun i => -Q * e i r0 := by
    ext1 i
    have := hb i
    rw [bP_X_smul_right₂_atEveryPrime, bP_sum_smul_right₂_atEveryPrime, h3 _ (hF.1 i).1.2.2] at this
    simp only [hF.2.2.2.1] at this
    refine mul_left_cancel₀ (PowerSeries.X_ne_zero (R := PowerSeries D.K)) ?_
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (this.symm.trans (by ring))
    show _ = io2 (μ k) * (PowerSeries.X * planeGramMatrixAtEveryPrime g i k)
    ring
  obtain ⟨M', -, d1, d2⟩ := exists_subring_matrix_det_adjugate (bkSAtEveryPrime D.toPBAtEveryPrime n) (planeGramMatrixAtEveryPrime g) (fun i k => (mem_levelSubring_iff_atEveryPrime _ n).2 (hA i k))
  have hd : D.A n D.F (planeGramMatrixAtEveryPrime g).det := d1 ▸ (mem_levelSubring_iff_atEveryPrime _ n).1 M'.det.2
  have hadj : ∀ i k, D.A n D.F ((planeGramMatrixAtEveryPrime g).adjugate i k) := fun i k => d2 i k ▸ (mem_levelSubring_iff_atEveryPrime _ n).1 (M'.adjugate i k).2
  have ht : ∀ k, D.A n D.F ((planeGramMatrixAtEveryPrime g).det * io2 (μ k)) := by
    intro k
    have : (planeGramMatrixAtEveryPrime g).adjugate *ᵥ (planeGramMatrixAtEveryPrime g *ᵥ fun k => io2 (μ k)) = (planeGramMatrixAtEveryPrime g).det • fun k => io2 (μ k) := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rw [show (planeGramMatrixAtEveryPrime g).det * io2 (μ k) = _ from (congrFun this k).symm, e1, mulVec, dotProduct]
    exact levelRing_sum_atEveryPrime _ _ fun l _ => levelRing_mul_atEveryPrime (hadj k l) (levelRing_mul_atEveryPrime (levelRing_neg_atEveryPrime hQ) (he l r0))
  have hd0 := toLevelFractionField_ne_zero_atEveryPrime hG hd (det_planeGramMatrix_ne_zero_atEveryPrime hF)
  refine ⟨fun k => toLevelFractionFieldAtEveryPrime hG ((planeGramMatrixAtEveryPrime g).det * io2 (μ k)) / toLevelFractionFieldAtEveryPrime hG (planeGramMatrixAtEveryPrime g).det, ?_, ?_⟩
  · ext i
    simp only [mulVec, dotProduct, map_apply, ← mul_div_assoc, ← Finset.sum_div]
    rw [div_eq_iff hd0, ← toLevelFractionField_neg_atEveryPrime hG hQ, ← toLevelFractionField_mul_atEveryPrime hG (levelRing_neg_atEveryPrime hQ) (he i r0),
      ← toLevelFractionField_mul_atEveryPrime hG (levelRing_mul_atEveryPrime (levelRing_neg_atEveryPrime hQ) (he i r0)) hd, ← congrFun e1 i, mulVec, dotProduct, Finset.sum_mul]
    simp only [fun k => (toLevelFractionField_mul_atEveryPrime hG (hA i k) (ht k)).symm]
    rw [← toLevelFractionField_sum_atEveryPrime hG _ _ fun k _ => levelRing_mul_atEveryPrime (hA i k) (ht k)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r => ?_
    have hd' := (D.A_io2 hd).1
    have ht' : ∀ k, D.A n D.F (io2 ((planeGramMatrixAtEveryPrime g).det * io2 (μ k)) * e k r) := fun k =>
      levelRing_mul_atEveryPrime (D.A_io2 (ht k)).1 (he k r)
    have e2 : (∑ k, fractionFieldInvolutionAtEveryPrime hG (toLevelFractionFieldAtEveryPrime hG ((planeGramMatrixAtEveryPrime g).det * io2 (μ k)) / toLevelFractionFieldAtEveryPrime hG (planeGramMatrixAtEveryPrime g).det) • fun r => toLevelFractionFieldAtEveryPrime hG (e k r)) r =
        toLevelFractionFieldAtEveryPrime hG (∑ k, io2 ((planeGramMatrixAtEveryPrime g).det * io2 (μ k)) * e k r) / toLevelFractionFieldAtEveryPrime hG (io2 (planeGramMatrixAtEveryPrime g).det) := by
      rw [toLevelFractionField_sum_atEveryPrime hG _ _ fun k _ => ht' k, Finset.sum_div, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, map_div₀, fractionFieldInvolution_j_atEveryPrime hG (ht k), fractionFieldInvolution_j_atEveryPrime hG hd,
        toLevelFractionField_mul_atEveryPrime hG (D.A_io2 (ht k)).1 (he k r), div_mul_eq_mul_div]
    have e3 : ∑ k, io2 ((planeGramMatrixAtEveryPrime g).det * io2 (μ k)) * e k r = io2 (planeGramMatrixAtEveryPrime g).det * (∑ k, μ k • e k) r := by
      rw [Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, planeInvolution_planeInvolution, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hpos : 0 < D.sp n (io2 (planeGramMatrixAtEveryPrime g).det) :=
      hG.2 _ hd' fun h0 => det_planeGramMatrix_ne_zero_atEveryPrime hF (by rw [← planeInvolution_planeInvolution (planeGramMatrixAtEveryPrime g).det, h0, map_zero])
    obtain ⟨S, hS⟩ := D.A_ring n (le_top : D.F ≤ ⊤)
    have hu : D.A n ⊤ ((∑ k, μ k • e k) r) := by
      rw [Finset.sum_apply]
      exact (hS _).1 (S.sum_mem fun k _ => S.mul_mem ((hS _).2 (hμ k)) ((hS _).2 (levelRing_top_of_levelRing_atEveryPrime (he k r))))
    rw [e2, norm_div, norm_toLevelFractionField_atEveryPrime hG (levelRing_sum_atEveryPrime _ _ fun k _ => ht' k), norm_toLevelFractionField_atEveryPrime hG hd', e3, div_le_iff₀ hpos, mul_comm]
    refine (D.levelSpectralNorm_mul_le hu (levelRing_top_of_levelRing_atEveryPrime hd')).trans (mul_le_mul_of_nonneg_right ((hsp r).trans ?_) hpos.le)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

end

end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
