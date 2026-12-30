import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.UnitaryFrobeniusEigenvalues
set_option autoImplicit false
noncomputable section
open Matrix Module LocalCorrespondence LocalCorrespondence.LF

namespace ArtinGaloisProofs.i2
variable {x : LocalCorrespondence.LF} {n m l : ℕ}

theorem dual_tr {G G' : WD x m} (hd : G.IsDual G') (w : x.W) : (G'.ρ w).trace = (G.ρ w⁻¹).trace := by
  obtain ⟨M, -, hM⟩ := hd
  have e : M.val * G'.ρ w = (G.ρ w⁻¹)ᵀ * M.val := by
    have h1 : (G.ρ w⁻¹)ᵀ * ((G.ρ w)ᵀ * M.val * G'.ρ w) = (G.ρ w⁻¹)ᵀ * M.val := by rw [hM w]
    rw [← h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.transpose_one, Matrix.one_mul]
  have e2 : G'.ρ w = (M⁻¹ : GL (Fin m) ℂ).val * ((G.ρ w⁻¹)ᵀ * M.val) := by
    rw [← e, ← Matrix.mul_assoc]; simp
  rw [e2, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Matrix.trace_transpose]

theorem local_main {V : WD x n} {G G' : WD x m} {T : WD x l}
    (hV : V.Unr) (hG : G.Unr) (hsV : ArtinGalois.Par.SmallF V) (hsG : ArtinGalois.Par.SmallF G)
    (hd : G.IsDual G') (ht : V.IsTensorProductWD G' T) (Φ : x.W) (hΦ : deg Φ = -1)
    (Pf Pg : ℕ → ℂ) (hPf : ∀ k, Pf k = (V.ρ Φ ^ k).trace) (hPg : ∀ k, Pg k = (G.ρ Φ ^ k).trace)
    (z : ℂ) (hz : 0 < z.re) :
    Summable (fun k : ℕ+ => Pf k / (Real.sqrt ((k : ℕ) * (x.q : ℝ) ^ (k : ℕ)) : ℂ) *
        (starRingEnd ℂ) (Pg k / (Real.sqrt ((k : ℕ) * (x.q : ℝ) ^ (k : ℕ)) : ℂ)) * (((x.q ^ (k : ℕ) : ℕ) : ℂ)) ^ (-z)) ∧
    Complex.exp (∑' k : ℕ+, Pf k / (Real.sqrt ((k : ℕ) * (x.q : ℝ) ^ (k : ℕ)) : ℂ) *
        (starRingEnd ℂ) (Pg k / (Real.sqrt ((k : ℕ) * (x.q : ℝ) ^ (k : ℕ)) : ℂ)) * (((x.q ^ (k : ℕ) : ℕ) : ℂ)) ^ (-z)) *
      T.WeilDeligneLFactorInv Φ (1 + z) = 1 := by
  obtain ⟨b, d, hb⟩ := exists_eigenbasis_of_isSemisimple (V.ρ Φ) (V.ss Φ)
  obtain ⟨c, e, hc⟩ := exists_eigenbasis_of_isSemisimple (G'.ρ Φ) (G'.ss Φ)
  have hG' : G'.Unr := dual_unr hd hG
  have hT : T.Unr := unramified_tensor ht hV hG'
  obtain ⟨B, hB⟩ := exists_eigenbasis_tensor ht Φ b d hb c e hc
  have hq1 : (1 : ℝ) < x.q := ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt x
  have hq0 : (0 : ℝ) < x.q := by linarith
  have hqn : 0 < x.q := by exact_mod_cast hq0
  have hqc : (x.q : ℂ) ≠ 0 := by exact_mod_cast hqn.ne'
  set X : ℂ := ((x.q : ℂ))⁻¹ * (x.q : ℂ) ^ (-z) with hX
  have hdb : ∀ i, ‖d i‖ < (x.q : ℝ) ^ (1/2 : ℝ) := fun i =>
    (ArtinGaloisProofs.SmallParameterLocalFactorBounds.small_bounds hsV Φ hΦ (d i) (b i) (b.ne_zero i)).1 (by rw [hV.1, Matrix.zero_mulVec]) (hb i)
  have heb : ∀ j, ‖e j‖ < (x.q : ℝ) ^ (1/2 : ℝ) := fun j => by
    obtain ⟨a, ha, h, he⟩ := dual_eig hd Φ (e j) (c j) (c.ne_zero j) (hc j)
    have := (ArtinGaloisProofs.SmallParameterLocalFactorBounds.small_bounds hsG Φ hΦ (e j)⁻¹ a ha).2
      (by rw [hG.1, Matrix.transpose_zero, Matrix.zero_mulVec]) h
    rw [norm_inv] at this
    have hpos : 0 < ‖e j‖ := norm_pos_iff.2 he
    rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hq0.le] at this
    exact (inv_lt_inv₀ (Real.rpow_pos_of_pos hq0 _) hpos).1 this
  have hXn : ‖X‖ = (x.q : ℝ)⁻¹ * (x.q : ℝ) ^ (-z.re) := by
    rw [hX, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hqn]
    simp
  have hy : ∀ p : Fin n × Fin m, ‖d p.1 * e p.2 * X‖ < 1 := fun p => by
    rw [norm_mul, norm_mul, hXn]
    have h1 : ‖d p.1‖ * ‖e p.2‖ < (x.q : ℝ) := by
      calc ‖d p.1‖ * ‖e p.2‖ < (x.q : ℝ) ^ (1/2 : ℝ) * (x.q : ℝ) ^ (1/2 : ℝ) :=
            mul_lt_mul'' (hdb _) (heb _) (norm_nonneg _) (norm_nonneg _)
        _ = x.q := by rw [← Real.rpow_add hq0]; norm_num
    have h2 : (x.q : ℝ) ^ (-z.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
    have h3 : 0 < (x.q : ℝ)⁻¹ * (x.q : ℝ) ^ (-z.re) := by positivity
    calc ‖d p.1‖ * ‖e p.2‖ * ((x.q : ℝ)⁻¹ * (x.q : ℝ) ^ (-z.re))
        ≤ (x.q : ℝ) * ((x.q : ℝ)⁻¹ * (x.q : ℝ) ^ (-z.re)) := mul_le_mul_of_nonneg_right h1.le h3.le
      _ = (x.q : ℝ) ^ (-z.re) := by rw [← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul]
      _ < 1 := h2
  have hPfk : ∀ k : ℕ, Pf k = ∑ i, d i ^ k := fun k => by rw [hPf, trace_pow _ b d hb]
  have hPgk : ∀ k : ℕ, (starRingEnd ℂ) (Pg k) = ∑ j, e j ^ k := fun k => by
    rw [hPg, unit_tr hsG hG.1 Φ hΦ k, ← trace_pow _ c e hc, ← map_pow, ← map_pow, dual_tr hd, inv_pow]
  have hterm : ∀ k : ℕ+, Pf k / (Real.sqrt ((k : ℕ) * (x.q : ℝ) ^ (k : ℕ)) : ℂ) *
        (starRingEnd ℂ) (Pg k / (Real.sqrt ((k : ℕ) * (x.q : ℝ) ^ (k : ℕ)) : ℂ)) * (((x.q ^ (k : ℕ) : ℕ) : ℂ)) ^ (-z)
      = ∑ p : Fin n × Fin m, (d p.1 * e p.2 * X) ^ (k : ℕ) / ((k : ℕ) : ℂ) := by
    intro k
    set s : ℝ := Real.sqrt ((k : ℕ) * (x.q : ℝ) ^ (k : ℕ)) with hsdef
    have hs : (s : ℂ) * s = (k : ℕ) * (x.q : ℂ) ^ (k : ℕ) := by
      rw [← Complex.ofReal_mul, hsdef, Real.mul_self_sqrt (by positivity)]; push_cast; ring
    have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.pos.ne'
    have hQ : (((x.q ^ (k : ℕ) : ℕ) : ℂ)) ^ (-z) = ((x.q : ℂ) ^ (-z)) ^ (k : ℕ) := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    have hR : ∑ p : Fin n × Fin m, (d p.1 * e p.2 * X) ^ (k : ℕ) / ((k : ℕ) : ℂ) =
        (∑ i, d i ^ (k : ℕ)) * (∑ j, e j ^ (k : ℕ)) * X ^ (k : ℕ) / ((k : ℕ) : ℂ) := by
      simp only [Fintype.sum_prod_type, mul_pow, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_comm
    rw [hR, map_div₀, Complex.conj_ofReal, hPgk, hPfk, hQ, div_mul_div_comm, div_mul_eq_mul_div, hs, hX, mul_pow]
    field_simp
    have hqk : (x.q : ℂ) ^ (k : ℕ) * (1 / (x.q : ℂ)) ^ (k : ℕ) = 1 := by
      rw [← mul_pow, mul_one_div_cancel hqc, one_pow]
    linear_combination (-(((∑ i, d i ^ (k : ℕ)) * ∑ j, e j ^ (k : ℕ)) * ((x.q : ℂ) ^ (-z)) ^ (k : ℕ))) * hqk
  simp only [hterm]
  obtain ⟨hsum, hexp⟩ := log_prod (fun p : Fin n × Fin m => d p.1 * e p.2 * X) hy
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq, Linv_eq_det_of_unr T hT Φ, det_one_sub _ B _ hB]
  convert hexp using 2
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [hX, neg_add, Complex.cpow_add _ _ hqc, Complex.cpow_neg_one]
  ring

end ArtinGaloisProofs.i2
