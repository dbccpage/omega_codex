import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Interpolation.Main

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
  AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pow_prime_pow_eq_one_of_mem_piFinset_nthRoots {d n : ℕ} {ζ : Fin d → ℂ_[p]}
    (hζ : ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])))
    (k : Fin d) : ζ k ^ (p ^ n) = 1 :=
  (mem_nthRootsFinset (pow_pos (Fact.out : p.Prime).pos n) 1).1 (Fintype.mem_piFinset.1 hζ k)

theorem rootsOfUnity_pairing_add {d n : ℕ} {ζ : Fin d → ℂ_[p]}
    (hζ : ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])))
    (a b : Fin d → ZMod (p ^ n)) :
    ∏ k, ζ k ^ ((a + b) k).val = (∏ k, ζ k ^ (a k).val) * ∏ k, ζ k ^ (b k).val := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Pi.add_apply, ZMod.val_add, pow_mod_prime_pow_eq_of_pow_eq_one p (pow_prime_pow_eq_one_of_mem_piFinset_nthRoots p hζ k), pow_add]

open Classical in
theorem sum_subgroup_prod_pow_val_eq_ite {d n : ℕ} (K : Finset (Fin d → ZMod (p ^ n))) (h0 : 0 ∈ K)
    (hsub : ∀ a ∈ K, ∀ b ∈ K, a - b ∈ K) {ζ : Fin d → ℂ_[p]}
    (hζ : ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p]))) :
    ∑ b ∈ K, ∏ k, ζ k ^ (b k).val =
      if ∀ b ∈ K, ∏ k, ζ k ^ (b k).val = 1 then (K.card : ℂ_[p]) else 0 := by
  by_cases hall : ∀ b ∈ K, ∏ k, ζ k ^ (b k).val = 1
  · rw [if_pos hall, Finset.sum_congr rfl hall, Finset.sum_const, nsmul_one]
  · rw [if_neg hall]
    obtain ⟨b0, hb0, hc⟩ : ∃ b0 ∈ K, ¬ ∏ k, ζ k ^ (b0 k).val = 1 := by
      by_contra h
      exact hall fun b hb => by
        by_contra h'
        exact h ⟨b, hb, h'⟩
    have hadd : ∀ b ∈ K, b + b0 ∈ K := fun b hb => by
      have := hsub b hb (0 - b0) (hsub 0 h0 b0 hb0)
      rwa [zero_sub, sub_neg_eq_add] at this
    have key : ∑ b ∈ K, (∏ k, ζ k ^ (b0 k).val) * ∏ k, ζ k ^ (b k).val =
        ∑ b ∈ K, ∏ k, ζ k ^ (b k).val := by
      refine Finset.sum_nbij' (fun b => b + b0) (fun b => b - b0) hadd
        (fun b hb => hsub b hb b0 hb0) (fun b _ => add_sub_cancel_right b b0)
        (fun b _ => sub_add_cancel b b0) (fun b _ => ?_)
      rw [rootsOfUnity_pairing_add p hζ, mul_comm]
    rw [← Finset.mul_sum] at key
    have h1 : (1 - ∏ k, ζ k ^ (b0 k).val) * ∑ b ∈ K, ∏ k, ζ k ^ (b k).val = 0 := by
      rw [sub_mul, one_mul, key, sub_self]
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm hc))

theorem sum_nthRoots_prod_pow_val_eq_ite {d n : ℕ} (b : Fin d → ZMod (p ^ n)) :
    ∑ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])),
      ∏ k, ζ k ^ (b k).val = if b = 0 then (p : ℂ_[p]) ^ (n * d) else 0 := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hN.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  rw [← Finset.prod_univ_sum (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p]))
      (fun k z => z ^ (b k).val)]
  simp only [sum_nthRootsFinset_pow_eq_ite p hN hω]
  by_cases hb : b = 0
  · rw [if_pos hb]
    subst hb
    simp only [Pi.zero_apply, ZMod.val_zero, dvd_zero, if_true]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, ← pow_mul]
  · rw [if_neg hb]
    have : ∃ k, ¬ p ^ n ∣ (b k).val := by
      by_contra hc
      apply hb
      funext k
      exact (ZMod.val_eq_zero _).1
        (Nat.eq_zero_of_dvd_of_lt (not_not.1 fun h => hc ⟨k, h⟩) (ZMod.val_lt _))
    obtain ⟨k, hk⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

theorem card_mul_sum_annihilator_eq_sum_sum {d n : ℕ} (K : Finset (Fin d → ZMod (p ^ n))) (h0 : 0 ∈ K)
    (hsub : ∀ a ∈ K, ∀ b ∈ K, a - b ∈ K) (S : Finset (Fin d → ℂ_[p]))
    (hS : ∀ ζ, ζ ∈ S ↔ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])) ∧
       ∀ b ∈ K, ∏ k, ζ k ^ (b k).val = 1) (G : (Fin d → ℂ_[p]) → ℂ_[p]) :
    (K.card : ℂ_[p]) * ∑ ζ ∈ S, G ζ =
      ∑ b ∈ K, ∑ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])),
        G ζ * ∏ k, ζ k ^ (b k).val := by
  classical
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hSf : S = (Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p]))).filter
      (fun ζ => ∀ b ∈ K, ∏ k, ζ k ^ (b k).val = 1) := by
    ext ζ
    rw [Finset.mem_filter, hS]
  rw [hSf, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ hζ => ?_
  rw [sum_subgroup_prod_pow_val_eq_ite p K h0 hsub hζ]
  by_cases hc : ∀ b ∈ K, ∏ k, ζ k ^ (b k).val = 1
  · rw [if_pos hc, if_pos hc, mul_comm]
  · rw [if_neg hc, if_neg hc, mul_zero, mul_zero]

theorem card_annihilator_mul_card_eq_pow {d n : ℕ} (K : Finset (Fin d → ZMod (p ^ n))) (h0 : 0 ∈ K)
    (hsub : ∀ a ∈ K, ∀ b ∈ K, a - b ∈ K) (S : Finset (Fin d → ℂ_[p]))
    (hS : ∀ ζ, ζ ∈ S ↔ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])) ∧
       ∀ b ∈ K, ∏ k, ζ k ^ (b k).val = 1) :
    (S.card : ℂ_[p]) * (K.card : ℂ_[p]) = (p : ℂ_[p]) ^ (n * d) := by
  have h := card_mul_sum_annihilator_eq_sum_sum p K h0 hsub S hS (fun _ => 1)
  simp only [one_mul, Finset.sum_const, nsmul_one] at h
  rw [mul_comm (S.card : ℂ_[p]), h, Finset.sum_congr rfl fun b _ => sum_nthRoots_prod_pow_val_eq_ite p b]
  simp [h0]

theorem inv_pow_mul_pow_val_eq_inv_pow_sub_val {n : ℕ} {z : ℂ_[p]} (hz : z ^ (p ^ n) = 1) (A : ℕ) (b : ZMod (p ^ n)) :
    (z ^ A)⁻¹ * z ^ b.val = (z ^ (((A : ZMod (p ^ n)) - b).val))⁻¹ := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at hz
    exact zero_ne_one hz
  have he : z ^ (((A : ZMod (p ^ n)) - b).val) * z ^ b.val = z ^ A := by
    rw [← pow_add, ← pow_mod_prime_pow_eq_of_pow_eq_one p hz, ← ZMod.val_add, sub_add_cancel, ZMod.val_natCast,
      pow_mod_prime_pow_eq_of_pow_eq_one p hz]
  rw [← he, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz0), mul_one]

theorem norm_annihilator_fourier_average_le {d n : ℕ} (K : Finset (Fin d → ZMod (p ^ n))) (h0 : 0 ∈ K)
    (hsub : ∀ a ∈ K, ∀ b ∈ K, a - b ∈ K) (S : Finset (Fin d → ℂ_[p]))
    (hS : ∀ ζ, ζ ∈ S ↔ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])) ∧
       ∀ b ∈ K, ∏ k, ζ k ^ (b k).val = 1)
    (f : MvPowerSeries (Fin d) ℂ_[p]) (P : ℝ) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n))
    (hP : polyradiusGaussNorm (fun _ => torsionPointRadius p n) f ≤ P) (A : Fin d → ℕ) :
    ‖((S.card : ℂ_[p]))⁻¹ * ∑ ζ ∈ S, evalCpPowerSeries p (fun k => ζ k - 1) f * ∏ k, (ζ k ^ A k)⁻¹‖ ≤
      (p : ℝ) ^ d * P := by
  have hpc : ((p : ℂ_[p]) ^ (n * d)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hcard := card_annihilator_mul_card_eq_pow p K h0 hsub S hS
  have hK0 : (K.card : ℂ_[p]) ≠ 0 := fun h => hpc (by rw [← hcard, h, mul_zero])
  have hSinv : ((S.card : ℂ_[p]))⁻¹ = ((p : ℂ_[p]) ^ (n * d))⁻¹ * (K.card : ℂ_[p]) := by
    rw [← hcard, mul_inv, mul_assoc, inv_mul_cancel₀ hK0, mul_one]
  have hfs := card_mul_sum_annihilator_eq_sum_sum p K h0 hsub S hS
    (fun ζ => evalCpPowerSeries p (fun k => ζ k - 1) f * ∏ k, (ζ k ^ A k)⁻¹)
  beta_reduce at hfs
  have hsplit : ((S.card : ℂ_[p]))⁻¹ *
      ∑ ζ ∈ S, evalCpPowerSeries p (fun k => ζ k - 1) f * ∏ k, (ζ k ^ A k)⁻¹ =
      ∑ b ∈ K, ((p : ℂ_[p]) ^ (n * d))⁻¹ *
        ∑ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])),
          evalCpPowerSeries p (fun k => ζ k - 1) f *
            ∏ k, (ζ k ^ (((A k : ZMod (p ^ n)) - b k).val))⁻¹ := by
    rw [hSinv, mul_assoc, hfs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun ζ hζ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun k _ => inv_pow_mul_pow_val_eq_inv_pow_sub_val p (pow_prime_pow_eq_one_of_mem_piFinset_nthRoots p hζ k) (A k) (b k)
  rw [hsplit]
  have hb : ∀ b ∈ K, ‖((p : ℂ_[p]) ^ (n * d))⁻¹ *
      ∑ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])),
        evalCpPowerSeries p (fun k => ζ k - 1) f *
          ∏ k, (ζ k ^ (((A k : ZMod (p ^ n)) - b k).val))⁻¹‖ ≤ (p : ℝ) ^ d * P :=
    fun b _ => Four_thm p d n f P hf hP (fun k => (((A k : ZMod (p ^ n)) - b k).val))
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hb 0 h0)) hb

end
end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
