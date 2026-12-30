import Gln.ArtinConjecture.GaloisFields.LFunctions.Continuation.CutoffIntegralFormula
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Tail
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.EmptyConfigurationTerm ArtinGalois.HankelTransformContinuation

set_option maxHeartbeats 800000 in
theorem tail : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction → ArtinGalois.MeanValueIntermediateSteps.Tail := by
  intro hT B c W hW M
  obtain ⟨K0, hK0⟩ := hW.g1.bd (M + 1) (by omega)
  set q : ℕ := W.N * (B.C₀ * (M + 1)) with hqdef
  refine ⟨q + 2, (|K0| * 5 ^ q * (2 ^ (q + 2) * (2 * (A₁ B : ℝ))) * Real.pi) + 1, 2, by positivity, fun i hTi η hη hs hd τ hτ u hu hui => ?_⟩
  set X := W.X i with hX
  set L := ArtinGalois.A9.lX W i with hLdef
  have hX1 : 1 ≤ X := one_le_pow₀ (by linarith)
  have hX0 : 0 < X := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hX1
  have hLX : L ≤ X := (Real.log_le_sub_one_of_pos hX0).trans (by linarith)
  have haa : (aa B : ℝ) - 1 = 2 * B.C₀ + 1 := by simp [aa]; ring
  have hA : (aa B : ℝ) - 1 ≤ A₁ B := by simp [A₁]; linarith [(aa B).cast_nonneg (α := ℝ)]
  set lo := ((aa B : ℝ) - 1) * L with hlo
  set hi := (A₁ B : ℝ) * L with hhi
  have hab : lo ≤ hi := mul_le_mul_of_nonneg_right hA hL0
  have hlo0 : 0 ≤ lo := mul_nonneg (by rw [haa]; positivity) hL0
  have hlen : hi - lo ≤ A₁ B * X := by
    have : (A₁ B : ℝ) * L ≤ A₁ B * X := by gcongr
    linarith
  have hN : (1 : ℝ) ≤ W.N := by exact_mod_cast (show 1 ≤ W.N by unfold TowerWithFamilies.N; omega)
  have hσ : 0 ≤ u.re ∧ u.re ≤ 1 := by
    rw [hu]
    have hδ : 0 ≤ δ₁ B ∧ δ₁ B ≤ 1 := by
      unfold δ₁
      have : (1 : ℝ) ≤ 10 * A₁ B := by simp [A₁]; linarith [(aa B).cast_nonneg (α := ℝ)]
      exact ⟨by positivity, (div_le_one (by linarith)).2 this⟩
    unfold ArtinGalois.A9.σ
    exact ⟨div_nonneg hδ.1 (by linarith), (div_le_one (by linarith)).2 (hδ.2.trans hN)⟩
  have hu5 : 1 + ‖u‖ ≤ 5 * W.T i := by
    have := Complex.norm_le_abs_re_add_abs_im u
    rw [abs_of_nonneg hσ.1] at this
    linarith [hσ.2]
  set P := |K0| * (5 ^ q * X ^ (2 * (B.C₀ * (M + 1)))) with hP
  have hP0 : 0 ≤ P := by positivity
  set G : ℂ → ℂ := fun z => hat η z * W.L i τ (u + z) with hG
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by exact_mod_cast Nat.le_add_left 2 q)
  have hc : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport η).trans hs)
  have hGb : ∀ z : ℂ, -((M : ℝ) + 1) ≤ z.re → ∀ E, (∀ ν ∈ Icc lo hi, Real.exp (z.re * ν) ≤ E) →
      ‖G z‖ ≤ P * (2 ^ (q + 2) * (2 * (E * (hi - lo)))) * w1 z.im := by
    intro z hz E hE
    refine G_bd (Lf := fun z => W.L i τ (u + z)) hab hP0 z hη hs hd hE ?_
    have h1 : 1 + ‖u + z‖ ≤ 5 * W.T i * (1 + ‖z‖) := by
      calc 1 + ‖u + z‖ ≤ (1 + ‖u‖) * (1 + ‖z‖) := by
            linarith [norm_add_le u z, mul_nonneg (norm_nonneg u) (norm_nonneg z)]
        _ ≤ _ := by gcongr
    refine (hK0 i τ hτ (u + z) (by push_cast; simp; linarith [hσ.1])).trans ?_
    calc K0 * (W.X i * (1 + ‖u + z‖) ^ W.N) ^ (B.C₀ * (M + 1))
        ≤ |K0| * (W.X i * (5 * W.T i * (1 + ‖z‖)) ^ W.N) ^ (B.C₀ * (M + 1)) := by
          have : 0 ≤ W.X i := hX0.le
          gcongr
          exact le_abs_self K0
      _ = P * (1 + ‖z‖) ^ q := by
          have hXT : W.T i ^ W.N = X := rfl
          simp only [hP, hqdef, mul_pow, hXT, ← hX, pow_mul]
          ring
  have hm : -((M : ℝ) + 1) ≤ 2 := by linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]
  have hshift := ArtinGaloisProofs.EmptyConfigurationTerm.shift1 G (-((M : ℝ) + 1)) 2 (P * (2 ^ (q + 2) * (2 * (Real.exp (2 * hi) * (hi - lo))))) hm
    (fun z _ _ => ((hat_differentiable hη.continuous hc) z).mul
      (((hW.g1.ent i τ hτ).comp (differentiable_id.const_add u)) z))
    (fun z h1 h2 => hGb z h1 _ fun ν hν => Real.exp_le_exp.2 (by
      nlinarith [mul_le_mul_of_nonneg_right h2 (hlo0.trans hν.1), hν.2]))
  have heq := act_eq W hT.1 hW i hab hη2 hs (fun k hk => hd k (hk.trans (by omega))) hτ (u := u) hσ.1
  rw [show (∫ t : ℝ, hat η ((2 : ℝ) + t * I) * W.L i τ (u + ((2 : ℝ) + t * I))) = ∫ t : ℝ, G ((-((M : ℝ) + 1) : ℝ) + t * I)
    from hshift.symm] at heq
  set E₀ : ℝ := ((X ^ (2 * B.C₀ + 1)) ^ (M + 1))⁻¹ with hE₀
  have hbd : ∀ t : ℝ, ‖G ((-((M : ℝ) + 1) : ℝ) + t * I)‖ ≤ P * (2 ^ (q + 2) * (2 * (E₀ * (hi - lo)))) * w1 t := by
    intro t
    have h := hGb ((-((M : ℝ) + 1) : ℝ) + t * I) (by simp) E₀ (fun ν hν => ?_)
    · simpa using h
    · have e : E₀ = Real.exp (-((M : ℝ) + 1) * lo) := by
        rw [hE₀, ← pow_mul, ← Real.exp_log hX0, ← Real.exp_nat_mul, ← Real.exp_neg, hlo, haa, hLdef, ArtinGalois.A9.lX, ← hX]
        push_cast
        ring_nf
      rw [e]
      refine Real.exp_le_exp.2 ?_
      have : (((-((M : ℝ) + 1) : ℝ) : ℂ) + t * I).re = -((M : ℝ) + 1) := by simp
      rw [this]
      exact mul_le_mul_of_nonpos_left hν.1 (by linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  have hint := norm_integral_le_of_norm_le (w1_int.const_mul _) (Eventually.of_forall hbd)
  have hpi : ∫ t, w1 t = Real.pi := integral_univ_inv_one_add_sq
  rw [integral_const_mul, hpi, ← heq, norm_mul] at hint
  have h1 : 1 ≤ ‖(2 * Real.pi : ℂ)‖ := by
    rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.two_le_pi]
  refine (le_mul_of_one_le_left (norm_nonneg _) h1).trans (hint.trans ?_)
  have hfin : X ^ (2 * (B.C₀ * (M + 1))) * E₀ * X = X ^ (-(M : ℝ)) := by
    rw [Real.rpow_neg hX0.le, Real.rpow_natCast, hE₀]
    field_simp
    ring
  have hK : |K0| * 5 ^ q * (2 ^ (q + 2) * (2 * (A₁ B : ℝ))) * Real.pi ≤
      |K0| * 5 ^ q * (2 ^ (q + 2) * (2 * (A₁ B : ℝ))) * Real.pi + 1 := by linarith
  have hE0 : 0 ≤ E₀ := by positivity
  calc P * (2 ^ (q + 2) * (2 * (E₀ * (hi - lo)))) * Real.pi
      ≤ P * (2 ^ (q + 2) * (2 * (E₀ * (A₁ B * X)))) * Real.pi := by gcongr
    _ = |K0| * 5 ^ q * (2 ^ (q + 2) * (2 * (A₁ B : ℝ))) * Real.pi * (X ^ (2 * (B.C₀ * (M + 1))) * E₀ * X) := by
        rw [hP]; ring
    _ ≤ _ := by rw [hfin]; gcongr

end ArtinGaloisProofs.A6Tail

theorem ArtinGalois.MeanValueTheory.tail_holds : ArtinGalois.MeanValueTheory.Tail := by
  unfold ArtinGalois.MeanValueTheory.Tail
  exact ArtinGaloisProofs.A6Tail.tail
