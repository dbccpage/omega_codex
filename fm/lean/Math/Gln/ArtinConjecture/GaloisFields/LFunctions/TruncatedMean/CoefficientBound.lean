import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncatedMean.ContinuedMeanLinear
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCutContour
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

theorem cutoff_log_div_eq_zero {Y : ℝ} (hY : 0 < Y) {L : ℝ} (hL : 0 < L) (h : Real.exp 1 * Y ≤ L) :
    η₀ (Real.log (L / Y)) = 0 := by
  unfold η₀
  apply Real.smoothTransition.zero_of_nonpos
  have : 1 ≤ Real.log (L / Y) := by
    rw [Real.le_log_iff_exp_le (div_pos hL hY), le_div_iff₀ hY]; exact h
  linarith

variable {B : Base} (W : TowerWithFamilies B)

theorem cut_expand {R : Type} [CommRing R] [Algebra ℂ R] (hq : ∀ v, 1 ≤ B.q v) {Y : ℝ} (hY : 0 < Y)
    (Fs : Finset (B.P →₀ ℕ))
    (hFs : ∀ μ : B.P →₀ ℕ, (len μ : ℝ) < Real.exp 1 * Y → (∀ p ∈ μ.support, pl p ∉ W.S) → μ ∈ Fs)
    (Φ : MvPowerSeries B.P R) (a : B.P → ℂ) (ha : ∀ p, pl p ∈ W.S → a p = 0) :
    cut Φ a Y = ∑ μ ∈ Fs, ((η₀ (Real.log (len μ / Y)) : ℂ) * mono a μ) • MvPowerSeries.coeff μ Φ := by
  unfold cut
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
  rw [Function.mem_support] at hμ
  have h0 : (η₀ (Real.log (len μ / Y)) : ℂ) * mono a μ ≠ 0 := fun h => hμ (by rw [h, zero_smul])
  have hlp : (0 : ℝ) < len μ := Nat.cast_pos.2 (one_le_len hq μ)
  refine hFs μ ?_ fun p hp hS => ?_
  · by_contra hc
    exact h0 (by rw [cutoff_log_div_eq_zero hY hlp (not_lt.1 hc), ofReal_zero, zero_mul])
  · refine h0 ?_
    rw [mul_eq_zero]; right
    unfold mono Finsupp.prod
    exact Finset.prod_eq_zero hp (by simp only []; rw [ha p hS, zero_pow (Finsupp.mem_support_iff.1 hp)])

theorem sum_sh_S {m : ℕ} (π : Fin m → B.Form) (u : Fin m → ℂ) (p : B.P) (hp : pl p ∈ W.S) :
    (∑ a, sh (W.dat (π a)) (u a)) p = 0 := by
  simp [Finset.sum_apply, sh, TowerWithFamilies.dat, off, hp]

theorem sh_le {a : B.P → ℂ} {Kd e₀ : ℝ} (p : B.P) (hnm : 1 ≤ nm p) (ha : ‖a p‖ ≤ Kd * (nm p : ℝ) ^ (-e₀))
    (u : ℂ) {e₁ : ℝ} (hu : e₁ ≤ u.re) : ‖sh a u p‖ ≤ Kd * (nm p : ℝ) ^ (-(e₀ + e₁)) := by
  have hpos : (0 : ℝ) < nm p := by exact_mod_cast hnm
  have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast hnm
  unfold sh
  rw [norm_mul, norm_natCast_cpow_of_pos (by omega), neg_re]
  have hKd : 0 ≤ Kd * (nm p : ℝ) ^ (-e₀) := (norm_nonneg _).trans ha
  have hK : 0 ≤ Kd := by
    by_contra h
    have : Kd * (nm p : ℝ) ^ (-e₀) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (Real.rpow_pos_of_pos hpos _)
    linarith
  calc ‖a p‖ * (nm p : ℝ) ^ (-u.re) ≤ Kd * (nm p : ℝ) ^ (-e₀) * (nm p : ℝ) ^ (-e₁) :=
        mul_le_mul ha (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (by positivity) hKd
    _ = Kd * (nm p : ℝ) ^ (-(e₀ + e₁)) := by
        rw [mul_assoc, ← Real.rpow_add hpos]; ring_nf

theorem dat_le (π : B.Form) (p : B.P) : ‖W.dat π p‖ ≤ ‖B.dat π p‖ := by
  unfold TowerWithFamilies.dat off; split_ifs <;> simp

theorem sum_sh_le {m : ℕ} (π : Fin m → B.Form) {Kd e₀ : ℝ} (p : B.P) (hnm : 1 ≤ nm p)
    (hd : ∀ a, ‖B.dat (π a) p‖ ≤ Kd * (nm p : ℝ) ^ (-e₀)) (u : Fin m → ℂ) {e₁ : ℝ} (hu : ∀ a, e₁ ≤ (u a).re) :
    ‖(∑ a, sh (W.dat (π a)) (u a)) p‖ ≤ m * (Kd * (nm p : ℝ) ^ (-(e₀ + e₁))) := by
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ a ∈ (Finset.univ : Finset (Fin m)), ‖sh (W.dat (π a)) (u a) p‖ ≤ Kd * (nm p : ℝ) ^ (-(e₀ + e₁)) :=
    fun a _ => sh_le p hnm ((dat_le W (π a) p).trans (hd a)) (u a) (hu a)
  refine (Finset.sum_le_sum this).trans ?_
  simp

end ArtinGaloisProofs.MeanCutContour
