import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.ExponentialSums
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.CutoffOfProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.CompactSupport
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.DerivativeBounds
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.SecondCutoffEquation
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.FirstCutoffEquation

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

theorem exp_neg_add_mul (a b : ℝ) (v : ℂ) : exp (-(((a + b : ℝ) : ℂ) * v)) = exp (-(a * v)) * exp (-(b * v)) := by
  rw [← exp_add]; congr 1; push_cast; ring

theorem inv_mul_series_eq (hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (c : Consts) (e₂ : ℝ) :
    BiasedQuadraticExpSeries W c i e₂ = V0i W c i e₂ * powerSeriesExp (lin fun p (z : W.Pt i) => W.tracePowerAtPrime i p z.2 / (Real.sqrt (deg p) : ℂ)) := by
  rw [← V0_mul_Ws_eq_mexp_lin W i hX c e₂, ← mul_assoc]
  have h1 : V0i W c i e₂ * V0 W c i e₂ = 1 := by
    simp only [V0i, V0, QuadraticExpSeries]
    obtain ⟨hm, hz, -⟩ := hX B.toPlaces (W.Pt i → ℂ)
    have hq : MvPowerSeries.constantCoeff (quad : MvPowerSeries B.P (W.Pt i → ℂ)) = 0 := coeff0_quad (B := B)
    rw [← hm _ _ (by simp only [map_neg, map_sub, coeff0_lin]; simp [hq])
      (by simp only [map_sub, coeff0_lin]; simp [hq]), neg_add_cancel, hz]
  rw [h1, one_mul]

theorem op_act_act (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (η η₁ η₂ : ℝ → ℂ) (hs : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (Λ : ℝ) (h0 : ∀ ν, Λ < ν → η ν = 0 ∧ η₁ ν = 0 ∧ η₂ ν = 0)
    (hw : ∀ l l' : ℝ, 0 ≤ l → 0 ≤ l' → η (l + l') * (η₁ l * η₂ l') = η (l + l'))
    (Φ Ψ : MvPowerSeries B.P (W.Pt i → ℂ)) (z : W.Pt i) (σ' : ℝ) (u : ℂ) (hu : u.re = σ') :
    op η (fun v => act W i η₁ Φ v z * act W i η₂ Ψ v z) u = act W i η (Φ * Ψ) u z := by
  obtain ⟨-, hfin, -, hlen, -, -⟩ := hM _ hB
  set S := (hfin (Real.exp Λ)).2.toFinset with hSdef
  have hS : ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ Real.exp Λ := fun μ => by simp [hSdef]
  have hl0 : ∀ μ : B.P →₀ ℕ, 0 ≤ Real.log (len μ) := fun μ =>
    Real.log_nonneg (by exact_mod_cast (hlen μ 0).2.1)
  rw [act_mul W i hM hB η Λ (fun ν hν => (h0 ν hν).1) S hS,
    op_expSum' η hs hc σ' (S ×ˢ S) (fun q => Real.log (len q.1) + Real.log (len q.2))
      (fun q => (η₁ (Real.log (len q.1)) * mono W.φ q.1 * MvPowerSeries.coeff q.1 Φ z) *
        (η₂ (Real.log (len q.2)) * mono W.φ q.2 * MvPowerSeries.coeff q.2 Ψ z)) _ ?_ u hu,
    Finset.sum_product]
  · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun μ' _ => ?_
    have e := hw _ _ (hl0 μ) (hl0 μ')
    rw [exp_neg_add_mul]
    linear_combination (mono W.φ μ * MvPowerSeries.coeff μ Φ z * mono W.φ μ' * MvPowerSeries.coeff μ' Ψ z *
      exp (-(Real.log (len μ) * u)) * exp (-(Real.log (len μ') * u))) * e
  · intro v _
    rw [act_eq_sum W i hM hB η₁ Λ (fun ν hν => (h0 ν hν).2.1) S (fun μ h => (hS μ).2 h),
      act_eq_sum W i hM hB η₂ Λ (fun ν hν => (h0 ν hν).2.2) S (fun μ h => (hS μ).2 h),
      Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun μ' _ => ?_
    rw [exp_neg_add_mul]; ring

theorem op_sum_act (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (η η₂ : ℝ → ℂ) (hs : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (Λ : ℝ) (h0 : ∀ ν, Λ < ν → η₂ ν = 0) (s : Finset ℝ) (f : ℝ → ℂ)
    (Ψ : MvPowerSeries B.P (W.Pt i → ℂ)) (z : W.Pt i) (σ' : ℝ) (G : ℂ → ℂ)
    (hG : ∀ v : ℂ, v.re = σ' → G v = (∑ ν ∈ s, f ν * exp (-(ν * v))) * act W i η₂ Ψ v z)
    (u : ℂ) (hu : u.re = σ') :
    op η G u = ∑ ν ∈ s, f ν * exp (-(ν * u)) * act W i (fun w => η (w + ν) * η₂ w) Ψ u z := by
  obtain ⟨-, hfin, -, -, -, -⟩ := hM _ hB
  set S := (hfin (Real.exp Λ)).2.toFinset with hSdef
  have hS : ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ Real.exp Λ := fun μ => by simp [hSdef]
  rw [op_expSum' η hs hc σ' (s ×ˢ S) (fun q => q.1 + Real.log (len q.2))
      (fun q => f q.1 * (η₂ (Real.log (len q.2)) * mono W.φ q.2 * MvPowerSeries.coeff q.2 Ψ z)) G ?_ u hu,
    Finset.sum_product]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    rw [act_eq_sum W i hM hB _ Λ (fun w hw => by simp [h0 w hw]) S (fun μ h => (hS μ).2 h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [exp_neg_add_mul, add_comm ν (Real.log (len μ))]; ring
  · intro v hv
    rw [hG v hv, act_eq_sum W i hM hB η₂ Λ h0 S (fun μ h => (hS μ).2 h), Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [exp_neg_add_mul]; ring

theorem op_congr (η : ℝ → ℂ) (σ' : ℝ) (F G : ℂ → ℂ) (h : ∀ v : ℂ, v.re = σ' → F v = G v) (u : ℂ) (hu : u.re = σ') :
    op η F u = op η G u := by
  simp only [op]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only
  rw [h _ (by simp [hu])]

def win (x y y' ρ w : ℝ) : ℂ := ηP W i x (w + ρ) * (ηP W i y w - ηP W i y' w)

theorem contDiff_win (x y y' ρ : ℝ) : ContDiff ℝ ∞ (win W i x y y' ρ) :=
  ((ηP_smooth W i x).comp (contDiff_id.add contDiff_const)).mul ((ηP_smooth W i y).sub (ηP_smooth W i y'))

theorem mem_interval_of_win_ne_zero (x y y' ρ : ℝ) (hy' : 0 ≤ y' * lX W i) (hy : y' * lX W i ≤ y * lX W i) (w : ℝ)
    (h : win W i x y y' ρ w ≠ 0) : y' * lX W i ≤ w ∧ w ≤ y * lX W i + 1 := by
  constructor
  · by_contra h'
    push Not at h'
    apply h
    simp only [win, ηP]
    rw [e0_one (w - y * lX W i) (by linarith), e0_one (w - y' * lX W i) (by linarith)]
    simp
  · by_contra h'
    push Not at h'
    apply h
    simp only [win]
    rw [ηP_hi W i y w h'.le, ηP_hi W i y' w (by linarith)]
    simp

theorem exists_bound_iteratedDeriv_win (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (i : W.Fam) (x y y' ρ : ℝ), 0 ≤ x * lX W i → 0 ≤ y * lX W i →
    0 ≤ y' * lX W i → ∀ k ≤ r, ∀ w, ‖iteratedDeriv k (win W i x y y' ρ) w‖ ≤ C := by
  obtain ⟨C, hC1, hC⟩ := ηP_deriv_bdd W r
  refine ⟨2 ^ r * (2 * C) * (4 * C), by positivity, fun i x y y' ρ hx hy hy' k hk w => ?_⟩
  have d1 : ContDiff ℝ ∞ (fun w => ηP W i x (w + ρ)) := (ηP_smooth W i x).comp (contDiff_id.add contDiff_const)
  have d2 : ContDiff ℝ ∞ (fun w => ηP W i y w - ηP W i y' w) := (ηP_smooth W i y).sub (ηP_smooth W i y')
  have h := norm_iteratedFDeriv_mul_le d1 d2 w (n := k) (by exact_mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine le_trans h ?_
  have b2 : ∀ j ≤ r, ‖iteratedDeriv j (fun w => ηP W i y w - ηP W i y' w) w‖ ≤ 4 * C := by
    intro j hj
    have a1 := hC i y hy 0 j hj w
    have a2 := hC i y' hy' 0 j hj w
    simp only [add_zero] at a1 a2
    rw [iteratedDeriv_fun_sub ((ηP_smooth W i y).of_le (by exact_mod_cast le_top)).contDiffAt
      ((ηP_smooth W i y').of_le (by exact_mod_cast le_top)).contDiffAt]
    exact le_trans (norm_sub_le _ _) (by linarith)
  calc _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (2 * C) * (4 * C) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have a := hC i x hx ρ j (hjk.trans hk) w
        have b := b2 (k - j) ((Nat.sub_le _ _).trans hk)
        gcongr
    _ = 2 ^ k * (2 * C) * (4 * C) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose k
    _ ≤ _ := by
        gcongr
        norm_num

end ArtinGaloisProofs.SecondCutoffEquation
