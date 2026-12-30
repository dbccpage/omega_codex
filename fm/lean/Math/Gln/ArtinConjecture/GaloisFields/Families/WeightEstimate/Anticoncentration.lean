import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.PolynomialMajorant
import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.CrossTerms
set_option autoImplicit false
open MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

theorem trp_eq_sqrt_deg_mul_x_add_mu {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (g : W.K) :
    W.tracePowerAtPrime i p g = (Real.sqrt (deg p) : ℂ) * W.x i p g + mu p := by
  have hdeg : (Real.sqrt (deg p) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)]
    exact_mod_cast p.1.2.2.pos.ne'
  unfold TowerWithFamilies.x
  field_simp
  ring

theorem measurable_trp₂ {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) : Measurable fun g : W.K => W.tracePowerAtPrime i p g := by
  have : (fun g : W.K => W.tracePowerAtPrime i p g) = fun g => (Real.sqrt (deg p) : ℂ) * xf W i p (g (pl p)) + mu p := by
    funext g; rw [trp_eq_sqrt_deg_mul_x_add_mu, x_eq_xf_apply_place]
  rw [this]
  exact (measurable_const.mul ((continuous_xf W i p).measurable.comp (measurable_pi_apply (pl p)))).add measurable_const

theorem norm_trp_le_sqrt_deg_mul {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (p : B.P) (g : W.K) :
    ‖W.tracePowerAtPrime i p g‖ ≤ Real.sqrt (deg p) * (W.N + 1) + 1 := by
  have hP := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3
  have hx := ((hP.2 i).2.2.1 p g).2
  rw [trp_eq_sqrt_deg_mul_x_add_mu]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
  · unfold mu; split_ifs <;> simp


set_option maxHeartbeats 800000 in
theorem traceAnticoncentration_of_haarSmall (hH : HaarSmallW) : TraceAnticoncentration := by
  intro hWU hWS c
  obtain ⟨N₁, hE⟩ := e52_full c 0
  refine ⟨max N₁ 3, fun B W hN hW s b hsS hnm hb0 η hη => ?_⟩
  have hP := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3
  haveI := hP.1
  obtain ⟨δ, hδ, hsmall⟩ := hH hWU hWS c B W (le_trans (le_max_right _ _) hN) hW s b hsS hnm hb0 (η / 3)
    (by positivity)
  set c' := δ / 2 with hc'd
  have hc' : 0 < c' := by positivity
  set R₀ := ∑ p ∈ s, ‖b p‖ * (Real.sqrt (deg p) * (W.N + 1) + 1) with hR₀
  have hR₀0 : 0 ≤ R₀ := Finset.sum_nonneg fun p _ => by positivity
  have hFb : ∀ i g, ‖∑ p ∈ s, b p * W.tracePowerAtPrime i p g‖ ≤ R₀ := fun i g =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_trp_le_sqrt_deg_mul hW i p g) (norm_nonneg _))
  set D := (2 * R₀ + c') ^ 2 with hD
  obtain ⟨q, hq⟩ := majorant c' (η / 3) D hc' (by positivity)
  obtain ⟨p₀, hp₀, -⟩ := hb0
  set Q : ℝ := (nm p₀ : ℝ) with hQ
  have hQ1 : 1 ≤ Q := by
    have := (((ArtinGalois.MeanValueTheory.basicEstimates_holds).1.1 B.toPlaces hW.pl).1 p₀).2.2.2
    rw [hQ]; exact_mod_cast (by omega : 1 ≤ nm p₀)
  set K₀ := (Q * Q) ^ q.natDegree with hK₀
  obtain ⟨K, T₀, hK, hEW⟩ := hE B W (le_trans (le_max_left _ _) hN) hW K₀
  have hy := ArtinGaloisProofs.A6Mass.y_pos c
  set A := 3 * K * (1 + η / 3) / η with hAd
  have hA : 0 < A := by positivity
  set T₁ := max 1 (A ^ (2 / c.y)) with hT₁
  refine ⟨c', hc', 1, max T₀ T₁, one_pos, fun i hT z => ?_⟩
  have hT0 : T₀ ≤ W.T i := le_trans (le_max_left _ _) hT
  have hT1 : T₁ ≤ W.T i := le_trans (le_max_right _ _) hT
  have hTge1 : 1 ≤ W.T i := le_trans (le_max_left _ _) hT1
  have hmass : ∀ τ, 0 ≤ W.mass i τ := fun τ => hW.a5.pos i τ
  by_cases hz : R₀ + c' < ‖z‖
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun τ _ => ?_)) hη.le
    rw [if_neg]
    intro h
    have h1 := hFb i (W.ev i τ).2
    have h2 := norm_sub_norm_le z (∑ p ∈ s, b p * W.tracePowerAtPrime i p (W.ev i τ).2)
    rw [norm_sub_rev] at h2
    linarith
  · push Not at hz
    set Fz : W.K → ℂ := fun g => ∑ p ∈ s, b p * W.tracePowerAtPrime i p g - z with hFz
    have hFzb : ∀ g, ‖Fz g‖ ^ 2 ∈ Set.Icc (0 : ℝ) D := fun g => by
      refine ⟨by positivity, ?_⟩
      have : ‖Fz g‖ ≤ 2 * R₀ + c' := (norm_sub_le _ _).trans (by linarith [hFb i g])
      rw [hD]; exact pow_le_pow_left₀ (norm_nonneg _) this 2
    have hFzmem : Fz ∈ W.LenK i Q := by
      have hmono := (hP.2 i).1
      have e : Fz = (∑ p ∈ s, b p • (fun g => W.tracePowerAtPrime i p g)) - z • (fun _ => (1 : ℂ)) := by
        funext g; simp [hFz, Finset.sum_apply]
      rw [e]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ (hmono hQ1 (one_mem W i)))
      have := trp_mem_LenK hW i p (hsS p hp)
      rwa [show (nm p : ℝ) = Q by rw [hQ, hnm p hp p₀ hp₀]] at this
    have hsq : Fz * star Fz ∈ W.LenK i (Q * Q) :=
      ((hP.2 i).2.2.2.1 Q Fz hFzmem).2.2.2.2 Q (star Fz) ((hP.2 i).2.2.2.1 Q Fz hFzmem).2.2.1
    set φ : W.K → ℂ := fun g => ∑ k ∈ Finset.range (q.natDegree + 1), ((q.coeff k : ℝ) : ℂ) * (Fz * star Fz) g ^ k
      with hφd
    have hφmem : φ ∈ W.LenK i K₀ := polynomial_sum_mem_lenK hW i (Fz * star Fz) (Q * Q) (by nlinarith) hsq q
    have hφv : ∀ g, φ g = ((q.eval (‖Fz g‖ ^ 2) : ℝ) : ℂ) := fun g => by
      simp only [hφd, Pi.mul_apply, Pi.star_apply, mul_star_eq, Polynomial.eval_eq_sum_range]
      push_cast
      rfl
    have hqb : ∀ g, 0 ≤ q.eval (‖Fz g‖ ^ 2) ∧ q.eval (‖Fz g‖ ^ 2) ≤ 1 + η / 3 := fun g => by
      obtain ⟨-, h0, h1⟩ := hq _ (hFzb g)
      refine ⟨h0, h1.trans ?_⟩
      split_ifs <;> linarith
    have hφb : ∀ g, ‖φ g‖ ≤ 1 + η / 3 := fun g => by
      rw [hφv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hqb g).1]; exact (hqb g).2
    have hFzm : Measurable Fz := by
      rw [hFz]
      exact (Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_trp₂ W i p)).sub measurable_const
    have hqm : Measurable fun g => q.eval (‖Fz g‖ ^ 2) :=
      (Polynomial.continuous q).measurable.comp (hFzm.norm.pow_const 2)
    obtain ⟨o₀, -, -, hf₀⟩ := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.2.2.2.2 B c W hW i
    set F : W.Pt i → ℂ := fun zz => φ zz.2 with hFd
    obtain ⟨hn, hlen, -, hE₀⟩ := hf₀ F
    have hFl : F ∈ W.Len i (K₀ * W.T i ^ (0 : ℝ)) := by
      rw [Real.rpow_zero, mul_one]; exact (hlen K₀).2 hφmem
    have h1 := hEW i hT0 F hFl
    rw [hn 2, hE₀] at h1
    have hn2 : W.integralLpNorm 2 (fun g => F (o₀, g)) ≤ 1 + η / 3 := by
      unfold TowerWithFamilies.integralLpNorm
      have hint : ∫ g, ‖F (o₀, g)‖ ^ (2 : ℝ) ∂W.μK ≤ (1 + η / 3) ^ (2 : ℝ) := by
        have hb : ∀ g, ‖F (o₀, g)‖ ^ (2 : ℝ) ≤ (1 + η / 3) ^ (2 : ℝ) := fun g =>
          Real.rpow_le_rpow (norm_nonneg _) (hφb g) (by norm_num)
        calc ∫ g, ‖F (o₀, g)‖ ^ (2 : ℝ) ∂W.μK ≤ ∫ _g, (1 + η / 3) ^ (2 : ℝ) ∂W.μK :=
              integral_mono_of_nonneg (ae_of_all _ fun g => by positivity) (integrable_const _) (ae_of_all _ hb)
          _ = (1 + η / 3) ^ (2 : ℝ) := by simp
      calc (∫ g, ‖F (o₀, g)‖ ^ (2 : ℝ) ∂W.μK) ^ (1 / (2 : ℝ)) ≤ ((1 + η / 3) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
            Real.rpow_le_rpow (integral_nonneg fun g => by positivity) hint (by norm_num)
        _ = 1 + η / 3 := by rw [← Real.rpow_mul (by positivity)]; norm_num
    have hXb : K * W.X i ^ (-c.y / 2) * (1 + η / 3) ≤ η / 3 := by
      have hX1 : W.T i ≤ W.X i := by
        unfold TowerWithFamilies.X
        calc W.T i = W.T i ^ 1 := (pow_one _).symm
          _ ≤ W.T i ^ W.N := pow_le_pow_right₀ hTge1 (by unfold TowerWithFamilies.N; omega)
      have hAT : A ≤ W.T i ^ (c.y / 2) := by
        have : A ^ (2 / c.y) ≤ W.T i := le_trans (le_max_right _ _) hT1
        calc A = (A ^ (2 / c.y)) ^ (c.y / 2) := by rw [← Real.rpow_mul hA.le]; field_simp; simp
          _ ≤ W.T i ^ (c.y / 2) := Real.rpow_le_rpow (by positivity) this (by positivity)
      have hXA : W.X i ^ (-c.y / 2) ≤ 1 / A := by
        rw [show -c.y / 2 = -(c.y / 2) by ring, Real.rpow_neg (by linarith), one_div]
        exact inv_anti₀ hA (hAT.trans (Real.rpow_le_rpow (by linarith) hX1 (by positivity)))
      calc K * W.X i ^ (-c.y / 2) * (1 + η / 3) ≤ K * (1 / A) * (1 + η / 3) := by gcongr
        _ = η / 3 := by rw [hAd]; field_simp
    have hsum1 : ∑ τ, (if ‖∑ p ∈ s, b p * W.tracePowerAtPrime i p (W.ev i τ).2 - z‖ ≤ c' then W.mass i τ else 0) ≤
        ∑ τ, W.mass i τ * q.eval (‖Fz (W.ev i τ).2‖ ^ 2) := by
      refine Finset.sum_le_sum fun τ _ => ?_
      split_ifs with h
      · have := (hq _ (hFzb (W.ev i τ).2)).1 (pow_le_pow_left₀ (norm_nonneg _) h 2)
        nlinarith [hmass τ]
      · exact mul_nonneg (hmass τ) (hqb _).1
    have hEv : W.E i F = ((∑ τ, W.mass i τ * q.eval (‖Fz (W.ev i τ).2‖ ^ 2) : ℝ) : ℂ) := by
      unfold TowerWithFamilies.E
      push_cast
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hFd]; simp only; rw [hφv]
    have hI : (∫ g, F (o₀, g) ∂W.μK).re ≤ 2 * (η / 3) := by
      have hFo : (fun g => F (o₀, g)) = fun g => ((q.eval (‖Fz g‖ ^ 2) : ℝ) : ℂ) := by
        funext g; rw [hFd]; simp only; rw [hφv]
      rw [hFo, integral_complex_ofReal, Complex.ofReal_re]
      have hset : MeasurableSet {g : W.K | ‖Fz g‖ ≤ δ} := measurableSet_le hFzm.norm measurable_const
      have hpt : ∀ g, q.eval (‖Fz g‖ ^ 2) ≤ ({g : W.K | ‖Fz g‖ ≤ δ}.indicator (fun _ => (1 : ℝ)) g) + η / 3 := by
        intro g
        have h := (hq _ (hFzb g)).2.2
        suffices hle : (if ‖Fz g‖ ^ 2 ≤ 4 * c' ^ 2 then (1 : ℝ) else 0) ≤
            {g : W.K | ‖Fz g‖ ≤ δ}.indicator (fun _ => (1 : ℝ)) g by linarith
        split_ifs with ht
        · have : ‖Fz g‖ ≤ δ := by
            have h4 : ‖Fz g‖ ^ 2 ≤ δ ^ 2 := by
              have e : 4 * c' ^ 2 = δ ^ 2 := by rw [hc'd]; ring
              linarith
            exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero).1 h4
          rw [Set.indicator_of_mem (show g ∈ {g : W.K | ‖Fz g‖ ≤ δ} from this)]
        · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hqint : Integrable (fun g => q.eval (‖Fz g‖ ^ 2)) W.μK :=
        Integrable.of_bound hqm.aestronglyMeasurable (1 + η / 3) (ae_of_all _ fun g => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hqb g).1]; exact (hqb g).2)
      have hind : Integrable (fun g => {g : W.K | ‖Fz g‖ ≤ δ}.indicator (fun _ => (1 : ℝ)) g) W.μK :=
        (integrable_const (1 : ℝ)).indicator hset
      have hμS : W.μK.real {g : W.K | ‖Fz g‖ ≤ δ} ≤ η / 3 :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hsmall i z)
      calc ∫ g, q.eval (‖Fz g‖ ^ 2) ∂W.μK
          ≤ ∫ g, ({g : W.K | ‖Fz g‖ ≤ δ}.indicator (fun _ => (1 : ℝ)) g + η / 3) ∂W.μK :=
            integral_mono hqint (hind.add (integrable_const _)) hpt
        _ = W.μK.real {g : W.K | ‖Fz g‖ ≤ δ} + η / 3 := by
            rw [integral_add hind (integrable_const _), integral_indicator_const _ hset]; simp
        _ ≤ 2 * (η / 3) := by linarith
    have hX0 : 0 ≤ W.X i := by unfold TowerWithFamilies.X; exact pow_nonneg (by linarith) _
    have hKX : 0 ≤ K * W.X i ^ (-c.y / 2) := mul_nonneg hK.le (Real.rpow_nonneg hX0 _)
    calc ∑ τ, (if ‖∑ p ∈ s, b p * W.tracePowerAtPrime i p (W.ev i τ).2 - z‖ ≤ c' then W.mass i τ else 0)
        ≤ ∑ τ, W.mass i τ * q.eval (‖Fz (W.ev i τ).2‖ ^ 2) := hsum1
      _ = (W.E i F).re := by rw [hEv, Complex.ofReal_re]
      _ = (W.E i F - ∫ g, F (o₀, g) ∂W.μK).re + (∫ g, F (o₀, g) ∂W.μK).re := by simp
      _ ≤ ‖W.E i F - ∫ g, F (o₀, g) ∂W.μK‖ + 2 * (η / 3) := add_le_add (Complex.re_le_norm _) hI
      _ ≤ K * W.X i ^ (-c.y / 2) * W.integralLpNorm 2 (fun g => F (o₀, g)) + 2 * (η / 3) := by linarith [h1]
      _ ≤ K * W.X i ^ (-c.y / 2) * (1 + η / 3) + 2 * (η / 3) := by
          gcongr
      _ ≤ η := by linarith [hXb]

end ArtinGaloisProofs.TraceWeightEstimate
