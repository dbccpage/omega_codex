import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.SphericallyCompleteFrames.LiftingStep

namespace AbsoluteGrothendieck.WittFrames.SphericallyCompleteFrames
noncomputable section
open AbsoluteGrothendieck.WittFrames.IntegralWittVectors WittVector

theorem frameOverBigField_of_frameModP (p : ℕ) [Fact p.Prime] (h0 : FrameModP) : FrameOverBigField p := by
  intro K _ _ h μ ξ g gi hB hs
  have : IsUltrametricDist K := hB.ultra
  have : IsAlgClosed K := hB.alg
  have hp1 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨f0, fi0, hf0, hfr⟩ := h0 K h (fun j => (g j).map (constantCoeff : WittVector p K →+* K))
    (fun j => (gi j).map (constantCoeff : WittVector p K →+* K)) (fun j => (μ j).coeff 0) hB hs.mu_ne
    (fun j => by rw [← Matrix.map_mul, hs.inv j, map_cc_one])
    (fun i j hij => ⟨by rw [← Matrix.map_mul]; exact isIntegralMatrix_of_isIntegralWittMatrix (hs.le i j hij).1,
      by rw [← Matrix.map_mul, ← map_cc_smul]; exact isIntegralMatrix_of_isIntegralWittMatrix (hs.le i j hij).2⟩)
  have hm1 : ∀ j : ℕ, ‖(μ j).coeff 0‖ ≤ ‖(μ (j + 1)).coeff 0‖ := fun j => by
    rw [← hs.mu_frob j, coeff_frobenius_charP, norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) (hs.mu_int (j + 1) 0) hp1
  let P : ℕ → Matrix (Fin h) (Fin h) (WittVector p K) → Prop := fun ν f =>
    f.map (constantCoeff : WittVector p K →+* K) = f0 ∧ ∀ j : ℕ, MatrixEntriesInSubring (WittSubringOfLowCoeffs p (OO K) ν) (gi j * f)
  have h1 : P 1 (f0.map (teichmuller p)) := by
    refine ⟨map_cc_teich f0, fun j a b => mem_wittSubringOfLowCoeffs.2 fun n hn => ?_⟩
    obtain rfl : n = 0 := by omega
    have := (hfr j).1 a b
    beta_reduce at this
    rw [← map_cc_teich (p := p) f0, ← Matrix.map_mul] at this
    exact this
  have hstep : ∀ (ν : ℕ) (f : Matrix (Fin h) (Fin h) (WittVector p K)), P (ν + 1) f →
      ∃ f' : Matrix (Fin h) (Fin h) (WittVector p K), P (ν + 2) f' ∧
        f'.map (truncate (ν + 1)) = f.map (truncate (ν + 1)) := by
    intro ν f hf
    obtain ⟨y, hy⟩ := step hB.sph gi g μ f0 fi0 hs.mu_ne hm1 hs.mu_lim
      (fun j => (hs.le j (j + 1) (Nat.le_succ j)).1) hs.inv hf0 (fun j => (hfr j).1) (fun j => (hfr j).2)
      (ν + 1) f hf.1 hf.2
    have ht : (f + (p : WittVector p K) ^ (ν + 1) • (f * y.map (teichmuller p))).map (truncate (ν + 1)) =
        f.map (truncate (ν + 1)) := by
      refine (map_trunc_eq_iff _ _ _).2 fun a b n hn => ?_
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact coeff_add_low (ν + 1) _ _ (fun m hm => ppow_mul_coeff_low (ν + 1) _ m hm) n hn
    refine ⟨_, ⟨?_, hy⟩, ht⟩
    rw [← hf.1]
    exact Matrix.ext fun a b => (map_trunc_eq_iff _ _ _).1 ht a b 0 (Nat.succ_pos ν)
  obtain ⟨f, hf1, hfl⟩ := exists_lim P _ h1 hstep
  have hfc : f.map (constantCoeff : WittVector p K →+* K) = f0 := by
    rw [← map_cc_teich (p := p) f0]
    exact Matrix.ext fun a b => (map_trunc_eq_iff _ _ _).1 hf1 a b 0 Nat.one_pos
  refine ⟨f, ?_⟩
  unfold Fr
  refine ⟨fun j => isIntegralWittMatrix_iff.2 (matrix_MS_SW_iff_forall_MS_SN.2 fun ν => ?_), ?_⟩
  · obtain ⟨f', hP, ht⟩ := hfl ν
    have := (matrix_MS_SN_congr_of_truncate_eq (trunc_mul_left (ν + 1) (gi j) ht)).2 (hP.2 j)
    exact fun a b => mem_SN_of_mem_SN_succ (this a b)
  · have e : ∀ j : ℕ, (gi j * f).det.coeff 0 =
        ((gi j).map (constantCoeff : WittVector p K →+* K) * f0).det := by
      intro j
      rw [det_coeff_zero, Matrix.map_mul, hfc]
    simp only [e]
    exact det_lim (fun j => (gi j).map (constantCoeff : WittVector p K →+* K) * f0)
      (fun j => fi0 * (g j).map (constantCoeff : WittVector p K →+* K)) (fun j => (μ j).coeff 0)
      hs.mu_lim (fun j => map_constantCoeff_mul_mul_eq_one hf0 (hs.inv j)) (fun j => (hfr j).1) (fun j => (hfr j).2)

end
end AbsoluteGrothendieck.WittFrames.SphericallyCompleteFrames
