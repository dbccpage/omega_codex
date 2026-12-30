import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.CartanLemma.ExponentialBounds

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.AnnulusFactorization
open NormedSpace Metric AbsoluteGrothendieck.BanachHolomorphicSplitting.CartanLemmaStrips
noncomputable section

theorem bi_open (r : ℝ) : IsOpen (Out r) := isOpen_lt continuous_const continuous_norm

theorem bi_inter (r R : ℝ) : ball (0 : ℂ) R ∩ Out r = OpenAnnulus₂ r R :=
  Set.ext fun u => ⟨fun h => ⟨h.2, mem_ball_zero_iff.1 h.1⟩, fun h => ⟨mem_ball_zero_iff.2 h.2, h.1⟩⟩

theorem bi_bd {E : Type} [NormedRing E] (R0 r1 r2 R3 : ℝ) (h1 : R0 < r1) (h2 : r2 < R3) (N : ℂ → E)
    (hN : ContinuousOn N (OpenAnnulus₂ R0 R3)) : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ OpenAnnulus₂ r1 r2, ‖N u‖ ≤ C := by
  have hK : IsCompact (closedBall (0 : ℂ) r2 ∩ {u : ℂ | r1 ≤ ‖u‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := N) (hN.mono fun u hu =>
    ⟨h1.trans_le hu.2, (mem_closedBall_zero_iff.1 hu.1).trans_lt h2⟩)
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun u hu =>
    (hC u ⟨mem_closedBall_zero_iff.2 hu.2.le, hu.1.le⟩).trans (le_max_left _ _)⟩

theorem bi_ann (hF : FactorisationProperty) (hS : AdditiveSplittingAnnulus) (hT : Tail_Cut) : BirkhoffFactorisationAnnulus := by
  intro E _ _ _ R0 R1 R2 R3 M h0 h1 h2 h3 hM hMu
  set r1 : ℝ := (R0 + R1) / 2 with hr1
  set r2 : ℝ := (R2 + R3) / 2 with hr2
  have a1 : R0 < r1 := by linarith
  have a2 : r1 < R1 := by linarith
  have a3 : R2 < r2 := by linarith
  have a4 : r2 < R3 := by linarith
  have hN : DifferentiableOn ℂ (fun u : ℂ => Ring.inverse (M u)) (OpenAnnulus₂ R0 R3) := fun u hu =>
    (differentiableAt_inverse (hMu u hu)).comp_differentiableWithinAt u (hM u hu)
  have s1 : OpenAnnulus₂ r1 r2 ⊆ OpenAnnulus₂ R0 R3 := fun u hu => ⟨a1.trans hu.1, hu.2.trans a4⟩
  have s2 : OpenAnnulus₂ R1 R2 ⊆ OpenAnnulus₂ r1 r2 := fun u hu => ⟨a2.trans hu.1, hu.2.trans a3⟩
  obtain ⟨C, -, hC⟩ := bi_bd R0 r1 r2 R3 a1 a4 _ hN.continuousOn
  obtain ⟨D, hD, hDM⟩ := bi_bd R0 r1 r2 R3 a1 a4 _ hM.continuousOn
  obtain ⟨l, r, hl, hr, hlr⟩ := hS E r1 r2 (h0.trans a1) (by linarith) (fun u : ℂ => Ring.inverse (M u))
    (by rw [bi_inter]; exact ⟨hN.mono s1, C, hC⟩)
  rw [bi_inter] at hlr
  obtain ⟨ε, hε, hfac⟩ := hF E _ _ isOpen_ball (bi_open R1) (hS E R1 R2 (h0.trans h1) h2)
  rw [bi_inter] at hfac
  obtain ⟨Q, k, hQ, hQr⟩ := hT E r1 R1 (ε / D) r (h0.trans a1) a2 (by positivity) hr
  have hne : ∀ u ∈ Out R1, u ^ k ≠ 0 := fun u hu =>
    pow_ne_zero _ (norm_pos_iff.1 ((h0.trans h1).trans hu))
  have hlb : DifferentiableOn ℂ l (ball 0 R2) := hl.1.mono (ball_subset_ball a3.le)
  have hP : DifferentiableOn ℂ (fun u : ℂ => l u + (u ^ k)⁻¹ • Q u) (OpenAnnulus₂ R1 R2) :=
    (hlb.mono fun u hu => mem_ball_zero_iff.2 hu.2).add
      (((differentiableOn_id.pow k).inv fun u hu => hne u hu.1).smul hQ.differentiableOn)
  obtain ⟨α, β, hα, hβ, h⟩ := hfac (fun u : ℂ => (l u + (u ^ k)⁻¹ • Q u) * M u)
    (hP.mul (hM.mono (s2.trans s1))) (fun u hu => by
      have e : (l u + (u ^ k)⁻¹ • Q u) * M u - 1 = ((u ^ k)⁻¹ • Q u - r u) * M u := by
        rw [← Ring.inverse_mul_cancel _ (hMu u (s1 (s2 hu))), hlr u (s2 hu)]
        noncomm_ring
      rw [e]
      refine (norm_mul_le _ _).trans ((mul_le_mul (hQr u hu.1) (hDM u (s2 hu)) (norm_nonneg _)
        (by positivity)).trans_eq ?_)
      field_simp)
  obtain ⟨Rβ, hRβ⟩ := hβ.2
  obtain ⟨B, hB, hBd⟩ := exists_bound_norm_banachExp (E := E) Rβ
  have hKu : ∀ u ∈ Out R1, IsUnit (u ^ k • exp (β u)) := fun u hu => by
    rw [Algebra.smul_def]
    exact ((hne u hu).isUnit.map _).mul (isUnit_banachExp _)
  have hHM : ∀ u ∈ OpenAnnulus₂ R1 R2, exp (-α u) * (u ^ k • l u + Q u) * M u = u ^ k • exp (β u) := fun u hu => by
    have e : u ^ k • l u + Q u = u ^ k • (l u + (u ^ k)⁻¹ • Q u) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ (hne u hu.1), one_smul]
    rw [e, mul_assoc, smul_mul_assoc, h u hu, mul_smul_comm, ← mul_assoc, (banachExp_neg_mul_and_mul_neg _).1, one_mul]
  refine ⟨fun u => exp (-α u) * (u ^ k • l u + Q u), fun u => u ^ k • exp (β u), k, B,
    (differentiable_banachExp.comp_differentiableOn hα.1.neg).mul
      (((differentiableOn_id.pow k).smul hlb).add hQ.differentiableOn),
    (differentiableOn_id.pow k).smul (differentiable_banachExp.comp_differentiableOn hβ.1), fun u hu => ?_, hKu,
    fun u hu => ⟨?_, hHM u hu⟩⟩
  · rw [norm_smul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hBd _ (hRβ u hu)) (by positivity)
  · have := hKu u hu.1
    rw [← hHM u hu] at this
    exact ((hMu u (s1 (s2 hu))).mul_right_iff).1 this

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.AnnulusFactorization
