import Gln.ArtinConjecture.GaloisFields.LFunctions.ShortSums.ShortBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Short
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.CutoffMomentBound ArtinGalois.HankelTransformContinuation

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

theorem neg_lq {R : Type} [CommRing R] [Algebra ℂ R] (b l : B.P → R) :
    -(lin (B := B.toPlaces) (fun p => l p - b p) - (1 / 2 : ℂ) • quad) =
      lin (fun p => b p + -l p) + (1 / 2 : ℂ) • quad := by
  rw [show lin (B := B.toPlaces) (fun p => b p + -l p) = -lin (fun p => l p - b p) from ?_]
  · abel
  · ext μ
    rw [map_neg]
    change lin _ μ = -lin _ μ
    simp only [lin, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp [sub_eq_add_neg]

theorem phi_le (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ p : B.P, ‖W.φ p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)) (p : B.P) : ‖W.φ p‖ ≤ K * nm p := by
  have hp : (1 : ℝ) ≤ nm p := by
    exact_mod_cast le_trans one_le_two ((hM B.toPlaces ax.pl).1 p).2.2.2
  refine (hd p).trans (mul_le_mul_of_nonneg_left (le_trans ?_ hp) hK)
  exact Real.rpow_le_one_of_one_le_of_nonpos hp (by linarith [ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c])

theorem mu_le (p : B.P) : ‖mu p / (Real.sqrt (deg p) : ℂ)‖ ≤ 1 := by
  unfold mu
  split
  next h =>
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs : 1 ≤ Real.sqrt (deg p) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 h.2.pos)
    exact (div_le_one (by linarith)).2 hs
  next => simp

theorem coeff_bound (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (c : Consts) (e₂ : ℝ) (he₂ : 0 ≤ e₂) (B : Base) (A D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TowerWithFamilies B, W.Ax c → ∀ M : ℝ, ∃ K T₀ : ℝ, 0 < K ∧ ∀ i, T₀ ≤ W.T i → ∀ z : W.Pt i,
      ∀ Φ ∈ [ArtinGalois.LabelledConfigurationBounds.V0 W c i e₂, ArtinGalois.A9.V0i W c i e₂, ArtinGalois.A9.BiasedQuadraticExpSeries W c i e₂], ∀ (a : B.P → ℂ),
        (∀ p, ‖a p‖ ≤ M * nm p) → W.X i ^ (A : ℝ) < (W.X i ^ (1 / 2 : ℝ)) ^ (D + 1) →
        ∀ S : Finset (B.P →₀ ℕ), (∀ μ ∈ S, (len μ : ℝ) ≤ W.X i ^ (A : ℝ)) →
          ∑ μ ∈ S, ‖mono a μ * MvPowerSeries.coeff μ Φ z‖ ≤ K * (W.X i ^ C) := by
  obtain ⟨C, hC0, hC⟩ := beta_bound hT c e₂ he₂
  obtain ⟨⟨hM, hE, hP, hTr, -, -, -⟩, -, -, -, -, -, -⟩ := hT
  refine ⟨C * D + 3 * A, by positivity, fun W ax M => ?_⟩
  obtain ⟨K, T₀, hK1, hK⟩ := hC B W ax
  obtain ⟨Ks, hKs0, hKs⟩ := series_bound hM ax.pl (max (max M 1) (W.N + 1 : ℝ))
  refine ⟨max 1 (Ks * K ^ D), max T₀ (Real.exp 3), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun i hTi z Φ hΦ a ha hYZ S hS => ?_⟩
  simp only [max_le_iff] at hTi
  obtain ⟨-, hsup, -⟩ := hK i hTi.1
  have L := lg ax i hTi.2
  have hT0 : 0 < W.T i := by linarith [ax.T1 i]
  have hKC : 1 ≤ K * W.T i ^ C :=
    one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_rpow (by linarith [ax.T1 i]) hC0)
  have hlx : ∀ p, ‖W.x i p z.2‖ ≤ max (max M 1) (W.N + 1 : ℝ) := fun p =>
    ((((hP B c W ax.pl ax.a3).2 i).2.2.1 p z.2).2).trans (le_max_right _ _)
  obtain ⟨b, l, s, hb, hbZ, hl, hs, he⟩ : ∃ (b l : B.P → ℂ) (s : ℂ), (∀ p, ‖b p‖ ≤ K * W.T i ^ C) ∧
      (∀ p, (nm p : ℝ) ≤ W.X i ^ (1 / 2 : ℝ) → b p = 0) ∧ (∀ p, ‖l p‖ ≤ max (max M 1) (W.N + 1 : ℝ)) ∧ ‖s‖ ≤ 1 ∧
      ∀ μ, MvPowerSeries.coeff μ Φ z = MvPowerSeries.coeff μ (powerSeriesExp (lin b) * powerSeriesExp (lin l + s • quad)) := by
    have hz : ∀ p, (nm p : ℝ) ≤ W.X i ^ (1 / 2 : ℝ) → ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z = 0 := fun p hp => by
      simp only [ArtinGalois.LabelledConfigurationBounds.β, if_neg (not_lt.2 hp)]
    have h2 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΦ
    rcases hΦ with rfl | rfl | rfl
    · refine ⟨fun p => -ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z, fun p => W.x i p z.2, -(1 / 2 : ℂ),
        fun p => by rw [norm_neg]; exact hsup p z, fun p hp => by simp [hz p hp], hlx, by rw [norm_neg]; exact h2,
        fun μ => ?_⟩
      rw [ArtinGalois.LabelledConfigurationBounds.V0, QuadraticExpSeries, sub_eq_add_neg, ← neg_smul, coeff_mexp_lin_add_quad_apply, ← lq_split]
      simp only [sub_eq_neg_add]
    · refine ⟨fun p => ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z, fun p => -W.x i p z.2, 1 / 2, fun p => hsup p z, hz,
        fun p => by rw [norm_neg]; exact hlx p, h2, fun μ => ?_⟩
      rw [ArtinGalois.A9.V0i]
      conv_lhs => rw [show (fun (p : B.P) (y : W.Pt i) => W.x i p y.2 - ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p y) =
        fun p => (fun y : W.Pt i => W.x i p y.2) - ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p from rfl, neg_lq, coeff_mexp_lin_add_quad_apply]
      rw [← lq_split]
      rfl
    · refine ⟨fun p => ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z, fun p => mu p / (Real.sqrt (deg p) : ℂ), 1 / 2, fun p => hsup p z, hz,
        fun p => (mu_le p).trans ((le_max_right _ _).trans (le_max_left _ _)), h2, fun μ => ?_⟩
      rw [ArtinGalois.A9.BiasedQuadraticExpSeries, coeff_mexp_lin_add_quad_apply, ← lq_split]
      simp only [add_comm]
  simp only [he]
  refine (hKs a b l s _ _ _ D S hKC (Real.one_lt_rpow L.X1 (by norm_num))
    (Real.one_le_rpow L.X1.le (Nat.cast_nonneg A)) hYZ hs hl
    (fun p => (ha p).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (Nat.cast_nonneg _)))
    hb hbZ hS).trans ?_
  have hX0 : 0 < W.X i := zero_lt_one.trans L.X1
  have hTX : W.T i ≤ W.X i := le_self_pow₀ (by linarith [ax.T1 i]) (by unfold TowerWithFamilies.N; omega)
  rw [Real.rpow_add hX0, mul_pow, ← mul_assoc Ks, mul_assoc]
  refine mul_le_mul (le_max_right _ _) (mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by positivity))
    (by positivity) (by positivity)
  · rw [← Real.rpow_natCast (W.T i ^ C) D, ← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow hT0.le hTX (by positivity)
  · rw [← Real.rpow_natCast (W.X i ^ (A : ℝ)) 3, ← Real.rpow_mul hX0.le]
    norm_num [mul_comm]

end ArtinGaloisProofs.A6Short
