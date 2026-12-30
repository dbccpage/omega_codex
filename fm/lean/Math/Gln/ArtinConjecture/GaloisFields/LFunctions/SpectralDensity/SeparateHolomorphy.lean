import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.PolynomialBoxBounds
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.ProductIntegrands
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGaloisProofs.EmptyConfigurationTerm ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem differentiableAt_update {ι : Type} [Fintype ι] {F : (ι → ℂ) → ℂ} {q : ι → ℂ} (hF : DifferentiableAt ℂ F q) (k : ι) :
    DifferentiableAt ℂ (fun z => F (Function.update q k z)) (q k) := by
  have h1 := (hasFDerivAt_update (𝕜 := ℂ) q (i := k) (q k)).differentiableAt
  have h2 : Function.update q k (q k) = q := Function.update_eq_self k q
  rw [← h2] at hF
  exact hF.comp (q k) h1

variable {m : ℕ}

theorem prod_one_add_le (s : Fin m → ℝ) (a : Fin m) : 1 + |s a| ≤ ∏ c, (1 + |s c|) :=
  single_le_prod_univ_of_one_le (fun c => 1 + |s c|) (fun c => by linarith [abs_nonneg (s c)]) a

theorem PolynomiallyBoundedOnBox.pair {lo hi : Fin m → ℝ} (a b : Fin m) (h : ℂ → ℂ → ℂ) (C N : ℝ) (hN : 0 ≤ N)
    (hh : ∀ σ ∈ Icc lo hi, ∀ s, ‖h (ln σ s a) (ln σ s b)‖ ≤ C * ((1 + ‖ln σ s a‖) * (1 + ‖ln σ s b‖)) ^ N) :
    PolynomiallyBoundedOnBox lo hi fun v => h (v a) (v b) := by
  refine ⟨C * ((1 + bx lo hi) ^ 2) ^ N, 2 * N, by linarith, fun σ hσ s => ?_⟩
  have h1 := hh σ hσ s
  have c0 : 0 ≤ C := by
    have : 0 < ((1 + ‖ln σ s a‖) * (1 + ‖ln σ s b‖)) ^ N := Real.rpow_pos_of_pos (by positivity) _
    nlinarith [norm_nonneg (h (ln σ s a) (ln σ s b))]
  have hb0 := zero_le_bx lo hi
  have ha := one_add_norm_verticalLine_le hσ s a
  have hb := one_add_norm_verticalLine_le hσ s b
  have pa := prod_one_add_le s a
  have pb := prod_one_add_le s b
  have hP : 1 ≤ ∏ c, (1 + |s c|) := one_le_prod_of_forall_mem_one_le _ _ fun c _ => by linarith [abs_nonneg (s c)]
  have e1 : (1 + ‖ln σ s a‖) * (1 + ‖ln σ s b‖) ≤ (1 + bx lo hi) ^ 2 * (∏ c, (1 + |s c|)) ^ 2 := by
    have q1 : 1 + ‖ln σ s a‖ ≤ (1 + bx lo hi) * ∏ c, (1 + |s c|) :=
      le_trans ha (mul_le_mul_of_nonneg_left pa (by linarith))
    have q2 : 1 + ‖ln σ s b‖ ≤ (1 + bx lo hi) * ∏ c, (1 + |s c|) :=
      le_trans hb (mul_le_mul_of_nonneg_left pb (by linarith))
    calc (1 + ‖ln σ s a‖) * (1 + ‖ln σ s b‖) ≤ ((1 + bx lo hi) * ∏ c, (1 + |s c|)) * ((1 + bx lo hi) * ∏ c, (1 + |s c|)) :=
          mul_le_mul q1 q2 (by positivity) (by positivity)
      _ = _ := by ring
  have e2 : ((1 + bx lo hi) ^ 2 * (∏ c, (1 + |s c|)) ^ 2) ^ N = ((1 + bx lo hi) ^ 2) ^ N * ∏ c, (1 + |s c|) ^ (2 * N) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.finsetProd_rpow _ _ (fun c _ => by positivity)]
    norm_num [mul_comm]
  calc ‖h (ln σ s a) (ln σ s b)‖ ≤ C * ((1 + ‖ln σ s a‖) * (1 + ‖ln σ s b‖)) ^ N := h1
    _ ≤ C * ((1 + bx lo hi) ^ 2 * (∏ c, (1 + |s c|)) ^ 2) ^ N :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) e1 hN) c0
    _ = _ := by rw [e2]; ring

theorem norm_asaiProduct_le_exp_tsum {B : Base} (hB : B.toPlaces.HasBoundedNormMultiplicity) (c : ℤˣ) (a : B.P → ℂ) (K : ℝ)
    (hs : Summable fun p => ‖a p‖) (hb : ∀ p, ‖a p‖ ≤ K) :
    ‖Apm c a‖ ≤ Real.exp (∑' p, ‖a p‖ + K * ∑' p, ‖a p‖) := by
  unfold Apm
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 (le_trans (Complex.re_le_norm _) ?_)
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [norm_mul]
    have hc : ‖(((c : ℤ) : ℂ))‖ = 1 := by
      rcases Int.units_eq_one_or c with h | h <;> simp [h]
    rw [hc, one_mul]
    have hle : ∀ p, ‖mu p * a p / (Real.sqrt (deg p) : ℂ)‖ ≤ ‖a p‖ := fun p => by
      rw [mul_div_right_comm, norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (mu_norm p) (norm_nonneg _)) (by rw [one_mul])
    have sL : Summable fun p => ‖mu p * a p / (Real.sqrt (deg p) : ℂ)‖ :=
      Summable.of_nonneg_of_le (fun p => norm_nonneg _) hle hs
    exact le_trans (norm_tsum_le_tsum_norm sL) (sL.tsum_le_tsum hle hs)
  · rw [norm_div, Complex.norm_ofNat]
    have hsP : Summable fun p => ‖a p * a (bar p)‖ :=
      Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
        (hs.mul_right K)
    have h1 : ‖pr a a‖ ≤ K * ∑' p, ‖a p‖ := by
      unfold pr
      refine le_trans (norm_tsum_le_tsum_norm hsP) ?_
      rw [← tsum_mul_left]
      refine hsP.tsum_le_tsum (fun p => ?_) (hs.mul_left K)
      rw [norm_mul, mul_comm K]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    have h2 : 0 ≤ K * ∑' p, ‖a p‖ := le_trans (norm_nonneg _) h1
    linarith

theorem diag_null (a b : Fin m) (hab : a ≠ b) : volume {t : Fin m → ℝ | t a = t b} = 0 := by
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj a : (Fin m → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj b : (Fin m → ℝ) →ₗ[ℝ] ℝ)
  have hs : ({t : Fin m → ℝ | t a = t b} : Set (Fin m → ℝ)) = (LinearMap.ker L : Set (Fin m → ℝ)) := by
    ext t; simp [L, sub_eq_zero]
  rw [hs]
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  have : (Pi.single a 1 : Fin m → ℝ) ∈ LinearMap.ker L := by rw [htop]; trivial
  simp [L, Pi.single_apply, hab.symm] at this

theorem ae_offdiag (P : Fin m → Fin m → Prop) : ∀ᵐ t : Fin m → ℝ, ∀ a b, a ≠ b → P a b → t a ≠ t b := by
  have h : ∀ a b, a ≠ b → ∀ᵐ t : Fin m → ℝ, t a ≠ t b := by
    intro a b hab
    rw [ae_iff]
    simpa using diag_null a b hab
  have h2 : ∀ᵐ t : Fin m → ℝ, ∀ a b, a ≠ b → t a ≠ t b := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hab : a = b
    · exact Eventually.of_forall fun t h => absurd hab h
    · filter_upwards [h a b hab] with t ht using fun _ => ht
  filter_upwards [h2] with t ht a b hab _ using ht a b hab

end ArtinGaloisProofs.a12_s4
