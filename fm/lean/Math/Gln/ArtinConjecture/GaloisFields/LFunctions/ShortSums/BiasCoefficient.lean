import Gln.ArtinConjecture.GaloisFields.LFunctions.BiasBounds.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.CutoffSizes
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.MassBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Short
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.BiasLengthSymmetrySize

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

theorem data_bound (ax : W.Ax c) : ∃ K : ℝ, 1 ≤ K ∧ ∀ p : B.P, ‖W.φ p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ) ∧
    ∀ π, B.rank π ≤ c.R → ‖W.dat π p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ) := by
  obtain ⟨K, h1, h2⟩ := ax.a4.b41
  refine ⟨max K 1, le_max_right _ _, fun p => ⟨?_, fun π hπ => ?_⟩⟩
  · refine le_trans ?_ ((h2 p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    simp only [TowerWithFamilies.φ, off]; split <;> simp
  · refine le_trans ?_ ((h1 π hπ p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    simp only [TowerWithFamilies.dat, off]; split <;> simp

theorem chg_le (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ p : B.P, ∀ π, B.rank π ≤ c.R → ‖W.dat π p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ))
    {ξ : Ptc B} (h : B.rank ξ.1 ≤ c.R) {ι : ℝ} (hξ : ξ.2.re = ι) (h0 : 0 ≤ ι) (hι : ι ≤ c.ϑ) (p : B.P) :
    ‖W.chg ξ p‖ ≤ 2 * K := by
  have hp0 : 0 < nm p := by linarith [((hM B.toPlaces ax.pl).1 p).2.2.2]
  have hp : (1 : ℝ) ≤ nm p := by exact_mod_cast hp0
  have key : ∀ π, B.rank π ≤ c.R → ∀ u : ℂ, -c.ϑ ≤ u.re → ‖sh (W.dat π) u p‖ ≤ K := fun π hπ u hu => by
    rw [sh, norm_mul, Complex.norm_natCast_cpow_of_pos hp0, Complex.neg_re]
    calc _ ≤ K * (nm p : ℝ) ^ (-c.ϑ) * (nm p : ℝ) ^ (-u.re) :=
          mul_le_mul_of_nonneg_right (hd p π hπ) (by positivity)
      _ = K * (nm p : ℝ) ^ (-c.ϑ + -u.re) := by rw [mul_assoc, ← Real.rpow_add (by linarith)]
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hp (by linarith)) hK
      _ = K := mul_one K
  simp only [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, Pi.sub_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul]
  refine add_le_add (key _ ((ax.a4.star _).2.1.le.trans h) _ ?_) (key _ h _ ?_)
  · simp only [Complex.neg_re, hξ]; linarith
  · rw [hξ]; linarith [ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c]

theorem J_le (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ p : B.P, ∀ π, B.rank π ≤ c.R → ‖W.dat π p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ))
    {ι : ℝ} (h0 : 0 ≤ ι) (hι : ι ≤ c.ϑ) (p : B.P) (cf : List (Ptc B))
    (h : ∀ ξ ∈ cf, B.rank ξ.1 ≤ c.R ∧ ξ.2.re = ι) : ‖W.J cf p‖ ≤ cf.length * (2 * K) := by
  induction cf with
  | nil => simp [J_nil]
  | cons ξ l ih =>
    rw [J_cons, List.length_cons]
    refine (norm_add_le _ _).trans ((add_le_add (chg_le hM ax hK hd (h ξ (List.mem_cons_self ..)).1
      (h ξ (List.mem_cons_self ..)).2 h0 hι p) (ih fun η hη => h η (List.mem_cons_of_mem _ hη))).trans_eq ?_)
    push_cast; ring

theorem beta_bound (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (c : Consts) (e₂ : ℝ) (he₂ : 0 ≤ e₂) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B : Base) (W : TowerWithFamilies B), W.Ax c → ∃ K T₀ : ℝ, 1 ≤ K ∧ ∀ i, T₀ ≤ W.T i →
      (∀ p, ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p ∈ W.Len i (K * W.T i ^ C)) ∧ (∀ p z, ‖ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ ≤ K * W.T i ^ C) ∧
      ∀ z (s : Finset B.P), ∑ p ∈ s, ‖sh W.φ (ArtinGalois.A9.σ W : ℂ) p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ ≤ K * W.T i ^ C := by
  obtain ⟨⟨hM, hE, hP, hTr, -, -, -⟩, -, -, -, -, h61, hC⟩ := hT
  obtain ⟨Cm, hCm⟩ := ArtinGaloisProofs.A6Mass.mass c
  refine ⟨max Cm 0 + 1 + 3 * e₂, by positivity, fun B W ax => ?_⟩
  obtain ⟨Km, Tm, hKm, hm⟩ := hCm B W ax
  obtain ⟨Ka, Ta, -, hTa⟩ := (h61 B c W ax 1).2.1 1 one_pos
  obtain ⟨Tb, hTb⟩ := ax.a4.b43 c.C₁ 1 one_pos
  obtain ⟨Kc, hKc, hcut⟩ := norm_cutV_le hM hE hP hTr ax hC
  obtain ⟨Kd, hKd, hd⟩ := data_bound ax
  have hσ : 0 < ArtinGalois.A9.σ W := div_pos (ArtinGaloisProofs.CutoffMomentBound.consts B).2.1 (Nat.cast_pos.2 (by unfold TowerWithFamilies.N; omega))
  refine ⟨max 3 (Km * Kc * (2 * c.R * Kd + 2 * c.R + 1)),
    max (max Tm Ta) (max Tb (max (Real.exp (10 / c.ϑ)) (Real.exp (2 / ArtinGalois.A9.σ W)))),
    le_trans (by norm_num) (le_max_left _ _), fun i hTi => ?_⟩
  simp only [max_le_iff] at hTi
  obtain ⟨⟨hTm, hTa'⟩, hTb', hTe, hTσ⟩ := hTi
  have hθ := ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c
  have hθ1 : c.ϑ ≤ 1 := by
    unfold Consts.ϑ
    exact (div_le_one (by positivity)).2 (by nlinarith)
  have hT2 := ax.T1 i
  have hT0 : 0 < W.T i := by linarith
  have hT1 : 1 ≤ W.T i := by linarith
  have hLθ : 10 / c.ϑ ≤ W.𝓛 i := (Real.le_log_iff_exp_le hT0).2 hTe
  have hLσ : 2 / ArtinGalois.A9.σ W ≤ W.𝓛 i := (Real.le_log_iff_exp_le hT0).2 hTσ
  have tightHullExists₂ : 10 ≤ W.𝓛 i := le_trans (by rw [le_div_iff₀ hθ]; linarith) hLθ
  have hL0 : 0 < W.𝓛 i := by linarith
  have hι0 : 0 < W.ι i := one_div_pos.2 hL0
  rw [div_le_iff₀ hθ] at hLθ
  rw [div_le_iff₀ hσ] at hLσ
  have hιy : W.ι i ≤ 2 * c.y := by
    rw [TowerWithFamilies.ι, Consts.y, div_le_iff₀ hL0]
    linarith
  have hι1 : W.ι i ≤ 1 := by rw [TowerWithFamilies.ι, div_le_iff₀ hL0]; linarith
  have hιθ : W.ι i ≤ c.ϑ := by rw [TowerWithFamilies.ι, div_le_iff₀ hL0]; linarith
  have hισ : 2 * W.ι i ≤ ArtinGalois.A9.σ W := by rw [TowerWithFamilies.ι, ← mul_div_assoc, mul_one, div_le_iff₀ hL0]; linarith
  have hY : 1 ≤ W.T i ^ e₂ := Real.one_le_rpow hT1 he₂
  have core : ∀ (z : W.Pt i) (s : Finset B.P) (w : B.P → ℂ) (bJ : ℝ), 0 ≤ bJ →
      (∀ cf : List (Ptc B), cf.length ≤ c.R → (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i) →
        ∑ p ∈ s, ‖w p * W.J cf (bar p)‖ ≤ bJ) → (∀ p ∈ s, W.X i ^ (1 / 2 : ℝ) < nm p) →
      ‖∑ p ∈ s, w p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ ≤ Km * W.T i ^ Cm * (bJ * (Kc * (W.T i ^ e₂) ^ (3 : ℝ))) := by
    intro z s w bJ hbJ0 hbJ hs
    have e' : ∑ p ∈ s, w p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z = W.nu c i (W.ι i) fun cf =>
        ∑ p ∈ s, w p * (W.J cf (bar p) * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf (W.T i ^ e₂) z) := by
      rw [nu_sum ax i hι0 hιy s w (fun p cf => W.J cf (bar p) * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf (W.T i ^ e₂) z)
        fun p _ => continuousOnLine_J_mul_cutV hM ax hC i _ (by positivity) (bar p) z]
      exact Finset.sum_congr rfl fun p hp => by rw [ArtinGalois.LabelledConfigurationBounds.β, if_pos (hs p hp)]
    have hb := hm i hTm (W.ι i) le_rfl hιy (fun cf => if cf.length ≤ c.R then
        ∑ p ∈ s, w p * (W.J cf (bar p) * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf (W.T i ^ e₂) z) else 0)
      (bJ * (Kc * (W.T i ^ e₂) ^ (3 : ℝ))) 0 (fun cf hcf => ⟨?_, fun h => absurd h (Nat.not_lt_zero _)⟩)
    · rw [nu_congr ax i _ _ (fun cf => ∑ p ∈ s, w p * (W.J cf (bar p) * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf (W.T i ^ e₂) z))
        (fun k π t hk => by simp [hk]), ← e'] at hb
      simpa only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] using hb
    · split
      next hl =>
        simp only [← mul_assoc (w _), ← Finset.sum_mul, norm_mul]
        refine mul_le_mul ?_ (hcut i cf _ z hY hl fun ξ hξ => ⟨(hcf ξ hξ).1, by
          rw [(hcf ξ hξ).2.1, abs_of_pos hι0]; exact hι1⟩) (norm_nonneg _) hbJ0
        exact (norm_sum_le _ _).trans (hbJ cf hl fun ξ hξ => ⟨(hcf ξ hξ).1, (hcf ξ hξ).2.1⟩)
      next => rw [norm_zero]; positivity
  have fin : ∀ t : ℝ, 0 ≤ t → t ≤ (2 * c.R * Kd + 2 * c.R + 1) * W.T i →
      Km * W.T i ^ Cm * (t * (Kc * (W.T i ^ e₂) ^ (3 : ℝ))) ≤
        max 3 (Km * Kc * (2 * c.R * Kd + 2 * c.R + 1)) * W.T i ^ (max Cm 0 + 1 + 3 * e₂) := by
    intro t ht0 ht
    calc _ ≤ Km * W.T i ^ (max Cm 0) * ((2 * c.R * Kd + 2 * c.R + 1) * W.T i * (Kc * (W.T i ^ e₂) ^ (3 : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 (le_max_left _ _))
            hKm.le) (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity) (by positivity)
      _ = Km * Kc * (2 * c.R * Kd + 2 * c.R + 1) * W.T i ^ (max Cm 0 + 1 + 3 * e₂) := by
          rw [← Real.rpow_mul hT0.le, Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_one, mul_comm e₂ 3]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨fun p => ?_, fun p z => ?_, fun z s => ?_⟩
  · refine beta_mem hM hP ax hC i e₂ hιy hι0 ?_ p
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [le_max_right Cm 0]))
      (by positivity) (le_trans (by norm_num) (le_max_left _ _))
  · by_cases hp : W.X i ^ (1 / 2 : ℝ) < nm p
    · have := core z {p} 1 (2 * c.R * Kd) (by positivity) (fun cf hl hcf => ?_) (by simpa using hp)
      · simp only [Finset.sum_singleton, Pi.one_apply, one_mul] at this
        refine this.trans (fin _ (by positivity) ?_)
        calc 2 * (c.R : ℝ) * Kd ≤ (2 * c.R * Kd + 2 * c.R + 1) * 1 := by linarith [(Nat.cast_nonneg c.R : (0 : ℝ) ≤ c.R)]
          _ ≤ _ := mul_le_mul_of_nonneg_left hT1 (by positivity)
      · simp only [Finset.sum_singleton, Pi.one_apply, one_mul]
        refine (J_le hM ax (zero_le_one.trans hKd) (fun q => (hd q).2) hι0.le hιθ _ cf
          fun ξ hξ => ⟨(hcf ξ hξ).1.1, (hcf ξ hξ).2⟩).trans ?_
        calc (cf.length : ℝ) * (2 * Kd) ≤ c.R * (2 * Kd) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
          _ = _ := by ring
    · simp only [ArtinGalois.LabelledConfigurationBounds.β, if_neg hp, norm_zero]; positivity
  · have hsT : ∀ a, ArtinGalois.A6.Tame W c i 1 a → Summable (fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2) ∧
        nsq (sh a (W.ι i / 2 : ℝ)) ≤ W.𝓛 i := fun a ha => by
      obtain ⟨h1, h2, -⟩ := hTa i hTa' a ha
      exact ⟨h1, by simpa only [one_mul] using h2⟩
    have htame : ∀ d, ArtinGaloisProofs.CutoffMomentBound.T1 W c i d → ArtinGalois.A6.Tame W c i 1 d := fun d hd' => by
      have := ArtinGaloisProofs.CutoffMomentBound.tame_single hd' (u := 0) (by simp)
      have e : sh d 0 = d := funext fun p => by simp [sh]
      rwa [e] at this
    obtain ⟨hφs, hφn⟩ := hsT _ (htame _ (Or.inl rfl))
    let ph : B.P → ℂ := fun p => conj (sh W.φ (ArtinGalois.A9.σ W : ℂ) p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z) /
      (‖sh W.φ (ArtinGalois.A9.σ W : ℂ) p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ : ℂ)
    have hph : ∀ p, ‖ph p‖ ≤ 1 := fun p => by
      simp only [ph, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
      exact div_self_le_one _
    let t := s.filter fun p : B.P => W.X i ^ (1 / 2 : ℝ) < nm p
    have e0 : ∑ p ∈ s, ‖sh W.φ (ArtinGalois.A9.σ W : ℂ) p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ =
        ∑ p ∈ t, ‖sh W.φ (ArtinGalois.A9.σ W : ℂ) p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ := by
      refine (Finset.sum_filter_of_ne fun p _ h => ?_).symm
      by_contra hc
      exact h (by simp only [ArtinGalois.LabelledConfigurationBounds.β, if_neg hc, mul_zero, norm_zero])
    have e1 : ((∑ p ∈ t, ‖sh W.φ (ArtinGalois.A9.σ W : ℂ) p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ : ℝ) : ℂ) =
        ∑ p ∈ t, (ph p * sh W.φ (ArtinGalois.A9.σ W : ℂ) p) * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z := by
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_assoc]
      by_cases h0 : sh W.φ (ArtinGalois.A9.σ W : ℂ) p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z = 0
      · simp [h0]
      · simp only [ph]
        rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        push_cast
        field_simp
    rw [e0, ← abs_of_nonneg (Finset.sum_nonneg fun p _ => norm_nonneg _), ← Real.norm_eq_abs,
      ← Complex.norm_real, e1]
    refine (core z t _ (c.R * (2 * W.𝓛 i)) (by positivity) (fun cf hl hcf => ?_)
      (fun p hp => (Finset.mem_filter.1 hp).2)).trans (fin _ (by positivity) ?_)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hl) (by positivity))
      refine le_trans (Finset.sum_le_sum fun p _ => ?_) (sum_J hM ax i W.φ hι0.le _ hφs hφn
        (fun π hπ => hsT _ (htame _ (Or.inr (Or.inr ⟨π, hπ, rfl⟩)))) t cf hcf)
      have hp0 : 0 < nm p := by linarith [((hM B.toPlaces ax.pl).1 p).2.2.2]
      rw [norm_mul, norm_mul, sh, norm_mul, Complex.norm_natCast_cpow_of_pos hp0, Complex.neg_re, Complex.ofReal_re]
      refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by positivity) (hph p)).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp0) (by linarith))
        (norm_nonneg _)
    · calc (c.R : ℝ) * (2 * W.𝓛 i) ≤ (2 * c.R) * W.T i := by
            rw [← mul_assoc, mul_comm (c.R : ℝ) 2]
            exact mul_le_mul_of_nonneg_left (Real.log_le_self hT0.le) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
            have : (0 : ℝ) ≤ 2 * c.R * Kd := by positivity
            linarith) hT0.le

end ArtinGaloisProofs.A6Short
