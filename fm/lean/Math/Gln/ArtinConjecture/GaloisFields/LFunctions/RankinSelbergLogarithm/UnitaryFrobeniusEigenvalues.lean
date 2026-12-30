import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.RestrictionCharpoly
set_option autoImplicit false
noncomputable section
open Matrix Module LocalCorrespondence LocalCorrespondence.LF

namespace ArtinGaloisProofs.i2
variable {x : LocalCorrespondence.LF} {n m l : ℕ}

theorem nrm_real (w : x.W) (r : ℝ) : nrm (r : ℂ) w = (((x.q : ℝ) ^ ((deg w : ℝ) * r) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _), nrm]
  push_cast
  rfl

theorem nrm_conj (Φ : x.W) (hΦ : deg Φ = -1) (r : ℝ) (k : ℕ) :
    (starRingEnd ℂ) (nrm (-(r : ℂ)) (Φ ^ k)) = nrm (r : ℂ) (Φ⁻¹ ^ k) := by
  have e : -(r : ℂ) = ((-r : ℝ) : ℂ) := by push_cast; ring
  rw [e, nrm_real, nrm_real, Complex.conj_ofReal, ArtinGaloisProofs.WeilDeligneUnramifiedTwist.deg_pow, ArtinGaloisProofs.WeilDeligneUnramifiedTwist.deg_pow, ArtinGaloisProofs.WeilDeligneUnramifiedTwist.deg_inv, hΦ]
  congr 2
  push_cast
  ring

theorem ess_unit {V : WD x n} (hE : V.IsEssentiallyDiscreteParameter 0) (hN : V.N = 0) (Φ : x.W) (hΦ : deg Φ = -1) (k : ℕ) :
    (starRingEnd ℂ) ((V.ρ Φ ^ k).trace) = ((V.ρ Φ⁻¹) ^ k).trace := by
  obtain ⟨b, d, hb⟩ := exists_eigenbasis_of_isSemisimple (V.ρ Φ) (V.ss Φ)
  have hd : ∀ i, ‖d i‖ = 1 := fun i => by
    apply le_antisymm
    · exact (ArtinGaloisProofs.SmallParameterLocalFactorBounds.frobenius_eigenvalue_bounds_on_ker hE Φ hΦ (d i) (b i) (b.ne_zero i)).1 (by rw [hN, Matrix.zero_mulVec]) (hb i)
    · obtain ⟨a, ha, h⟩ := exists_transpose_eigenvector _ _ (b.ne_zero i) _ (hb i)
      exact (ArtinGaloisProofs.SmallParameterLocalFactorBounds.frobenius_eigenvalue_bounds_on_ker hE Φ hΦ (d i) a ha).2 (by rw [hN, Matrix.transpose_zero, Matrix.zero_mulVec]) h
  have hd0 : ∀ i, d i ≠ 0 := fun i h => by
    have := hd i; rw [h, norm_zero] at this; exact zero_ne_one this
  have hinv : ∀ i, V.ρ Φ⁻¹ *ᵥ b i = (d i)⁻¹ • b i := fun i => by
    have h1 : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ b i) = b i := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rw [hb, Matrix.mulVec_smul] at h1
    calc V.ρ Φ⁻¹ *ᵥ b i = ((d i)⁻¹ * d i) • (V.ρ Φ⁻¹ *ᵥ b i) := by rw [inv_mul_cancel₀ (hd0 i), one_smul]
      _ = (d i)⁻¹ • b i := by rw [← smul_smul, h1]
  rw [trace_pow _ b d hb, trace_pow _ b _ hinv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow]
  congr 1
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hd i]
  simp

theorem unit_tr {U : WD x n} (hU : ArtinGalois.Par.SmallF U) (hN : U.N = 0) (Φ : x.W) (hΦ : deg Φ = -1) (k : ℕ) :
    (starRingEnd ℂ) ((U.ρ Φ ^ k).trace) = ((U.ρ Φ⁻¹) ^ k).trace := by
  obtain ⟨K, d, V, t, hVt, h1, h2⟩ := hU
  obtain ⟨A1, B1, hAB1, hBA1, hρ1, hN1⟩ := ArtinGaloisProofs.WeilDeligneUnramifiedTwist.isSum_split h1
  obtain ⟨A2, B2, hAB2, hBA2, hρ2, -⟩ := ArtinGaloisProofs.WeilDeligneUnramifiedTwist.isSum_split h2
  have hVN : ∀ i, (V i).N = 0 := by
    have h0 : blockDiagonal' (fun i => (V i).N) = 0 := by
      have := congrArg (B1 * ·) hN1
      simp only [hN, Matrix.zero_mul, Matrix.mul_zero] at this
      rw [← Matrix.mul_assoc, hBA1, Matrix.one_mul] at this
      exact this.symm
    intro i; ext a b
    have := congrFun (congrFun h0 ⟨i, a⟩) ⟨i, b⟩
    simpa [blockDiagonal'_apply] using this
  have htr : ∀ (s : Fin K → ℂ) (A : Matrix (Fin n) (Σ i, Fin (d i)) ℂ) (B : Matrix (Σ i, Fin (d i)) (Fin n) ℂ),
      A * B = 1 → B * A = 1 → (∀ w, U.ρ w * A = A * blockDiagonal' (fun i => nrm (s i) w • (V i).ρ w)) →
      ∀ w, (U.ρ w).trace = ∑ i, nrm (s i) w * ((V i).ρ w).trace := by
    intro s A B hAB hBA hρ w
    have e1 : U.ρ w = A * blockDiagonal' (fun i => nrm (s i) w • (V i).ρ w) * B := by
      rw [← hρ w, Matrix.mul_assoc, hAB, Matrix.mul_one]
    rw [e1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hBA, Matrix.one_mul, trace_blockDiagonal']
    simp [Matrix.trace_smul]
  rw [← map_pow, ← map_pow, htr _ A2 B2 hAB2 hBA2 hρ2, htr _ A1 B1 hAB1 hBA1 hρ1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_pow, ess_unit (hVt i).1 (hVN i) Φ hΦ k]
  congr 1
  exact nrm_conj Φ hΦ (t i) k

end ArtinGaloisProofs.i2
