import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.PropagationOfSmallness
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.GramVolume
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.WalkIteration

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem walk (hg : 0 < g) {W : Submodule ℝ (Ten ℝ J (g + g))} {b : Fin d → Mat ℝ (g + g)}
    (hb : LinearIndependent ℝ b) (hW : (lin b : Set _) = stabL W) {k₀ : Mat ℝ (g + g)}
    (hk : IsSymplecticMatrix k₀) {Φ} (hΦ : Hol Φ) (h₀ : Φ (cx k₀) ≠ 0) {A : ℝ} {a : ℕ}
    (hA : ∀ s, IsSymplecticMatrix s → ‖Φ (cx s)‖ ≤ A * nm s ^ a)
    (gain : ∀ r₀ > (0 : ℝ), ∃ r₁ r₂ c₀ c₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < r₂ ∧ r₂ ≤ r₀ ∧ 0 < c₀ ∧ 0 < c₁ ∧
      Gain b k₀ r₁ (2 * c₀) ∧ ∀ k, IsSymplecticMatrix k → uu b k₀ + c₀ ≤ uu b k → Gain b k r₂ c₁)
    {r : ℝ} (hr : 0 < r) : ∃ c C δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∃ k, Reach W r m k₀ k ∧ c * m - C ≤ uu b k ∧ ENNReal.ofReal (δ ^ d / 2) ≤ MeasureTheory.volume
        {y : Fin d → ℝ | ‖y‖ ≤ δ ∧ Real.exp (-C * (m + 1)) ≤ ‖Φ (cx (k * eb b y))‖} := by
  obtain ⟨ρ₀, Cn, hρ₀, hCn, hnear⟩ := exists_real_point_near_mul_exp g
  obtain ⟨r', hr'e⟩ : ∃ x : ℝ, x = min r 1 := ⟨_, rfl⟩
  have hr' : 0 < r' := by rw [hr'e]; exact lt_min hr one_pos
  have hr'1 : r' ≤ 1 := by rw [hr'e]; exact min_le_right _ _
  have hr'r : r' ≤ r := by rw [hr'e]; exact min_le_left _ _
  obtain ⟨ρs, hρse⟩ : ∃ x : ℝ, x = min ρ₀ (r' / (Cn + 2)) := ⟨_, rfl⟩
  have hρs : 0 < ρs := by rw [hρse]; exact lt_min hρ₀ (div_pos hr' (by linarith))
  have hρs0 : ρs ≤ ρ₀ := by rw [hρse]; exact min_le_left _ _
  have hρs2 : ρs * (Cn + 2) ≤ r' := by
    have h : ρs ≤ r' / (Cn + 2) := by rw [hρse]; exact min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at h
  obtain ⟨r₁, r₂, c₀, c₁, hr₁, hr₁', hr₂, hr₂', hc₀, hc₁, hG₁, hG₂⟩ := gain ρs hρs
  have hCρ := mul_pos hCn hρs
  have hr₁C : Cn * r₁ ≤ r' := by linarith [mul_le_mul_of_nonneg_left hr₁' hCn.le]
  have hr₁2 : 2 * r₁ ≤ r' := by linarith
  have hr₂C : Cn * r₂ ≤ r' := by linarith [mul_le_mul_of_nonneg_left hr₂' hCn.le]
  have hr₂2 : 2 * r₂ ≤ r' := by linarith
  obtain ⟨Cu, hCu, huu⟩ := logGramDet_le_log_matrixNorm hg hb
  obtain ⟨δ₁, hδ₁, hlow⟩ := exists_half_norm_le_norm_basisExp (b := b) hW hΦ hk h₀
  have hSb : 0 ≤ ∑ i, nm (b i) := Finset.sum_nonneg fun i _ => matrixNorm_nonneg₅ _
  obtain ⟨δ₀, hδ₀e⟩ : ∃ x : ℝ, x = min δ₁ (1 / (∑ i, nm (b i) + 1)) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := by rw [hδ₀e]; exact lt_min hδ₁ (by positivity)
  have hN : 1 ≤ nm k₀ := hk.one_le_matrixNorm_of_isSymplectic hg
  have hBn : 1 ≤ 2 + nm (1 : Mat ℝ (g + g)) := by
    have := matrixNorm_nonneg₅ (1 : Mat ℝ (g + g)); linarith
  have hp : 0 < ‖Φ (cx k₀)‖ := norm_pos_iff.2 h₀
  obtain ⟨CL, hCLe⟩ : ∃ x : ℝ, x = |Real.log (‖Φ (cx k₀)‖ ^ 2 / 4)| := ⟨_, rfl⟩
  have hCL : 0 ≤ CL := by rw [hCLe]; exact abs_nonneg _
  obtain ⟨C₀, hC₀e⟩ : ∃ x : ℝ, x = Real.log (A ^ 2 + 1) +
      2 * a * (Real.log (nm k₀) + Real.log (2 + nm (1 : Mat ℝ (g + g)))) := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁e⟩ : ∃ x : ℝ, x = 2 * a * Real.log 2 := ⟨_, rfl⟩
  have hC₀ : 0 ≤ C₀ := by
    rw [hC₀e]
    exact add_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg A]))
      (mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg hN) (Real.log_nonneg hBn)))
  have hC₁ : 0 ≤ C₁ := by
    rw [hC₁e]; exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  obtain ⟨ε₀, hε₀e⟩ : ∃ x : ℝ, x = min (c₀ / (CL + C₀ + C₁ + 1)) (c₁ / (2 * C₁ + 2)) :=
    ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := by
    rw [hε₀e]; exact lt_min (div_pos hc₀ (by linarith)) (div_pos hc₁ (by linarith))
  have hε₀1 : ε₀ * (CL + C₀ + C₁) ≤ c₀ := by
    have h : ε₀ ≤ c₀ / (CL + C₀ + C₁ + 1) := by rw [hε₀e]; exact min_le_left _ _
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  have hε₀2 : ε₀ * C₁ ≤ c₁ / 2 := by
    have h : ε₀ ≤ c₁ / (2 * C₁ + 2) := by rw [hε₀e]; exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  obtain ⟨K₀, hK₀e⟩ : ∃ x : ℝ, x = |uu b k₀| + ε₀ * CL + Cu * (1 + Real.log (nm k₀)) :=
    ⟨_, rfl⟩
  obtain ⟨K₁, hK₁e⟩ : ∃ x : ℝ, x = Cu * Real.log 2 := ⟨_, rfl⟩
  have hK₁ : 0 ≤ K₁ := by rw [hK₁e]; exact mul_nonneg hCu (Real.log_nonneg (by norm_num))
  have hK₀ : ε₀ * CL ≤ K₀ := by
    rw [hK₀e]
    have := abs_nonneg (uu b k₀)
    have := mul_nonneg hCu (add_nonneg zero_le_one (Real.log_nonneg hN))
    linarith
  obtain ⟨Lm, hLme⟩ : ∃ x : ℝ, x = (K₀ + K₁) / ε₀ := ⟨_, rfl⟩
  have hLm : Lm * ε₀ = K₀ + K₁ := by rw [hLme]; exact div_mul_cancel₀ _ hε₀.ne'
  have hCLLm : CL ≤ Lm := by
    by_contra h
    push_neg at h
    linarith [mul_lt_mul_of_pos_right h hε₀]
  have hLm0 : 0 ≤ Lm := hCL.trans hCLLm
  obtain ⟨Um, hUme⟩ : ∃ x : ℝ, x = C₀ + C₁ + 1 := ⟨_, rfl⟩
  have hUm : 1 ≤ Um := by rw [hUme]; linarith
  obtain ⟨L', hL'e⟩ : ∃ x : ℝ, x = 2 * Lm + Um := ⟨_, rfl⟩
  have hL' : 0 ≤ L' := by rw [hL'e]; linarith
  obtain ⟨Cf, hCfe⟩ : ∃ x : ℝ, x = max ((L' + 1) / 2) (|uu b k₀| + c₀ + c₁) := ⟨_, rfl⟩
  have hCf1 : (L' + 1) / 2 ≤ Cf := by rw [hCfe]; exact le_max_left _ _
  have hCf2 : |uu b k₀| + c₀ + c₁ ≤ Cf := by rw [hCfe]; exact le_max_right _ _
  refine ⟨c₁ / 2, Cf, δ₀, by positivity, hδ₀, ?_⟩
  intro m δ hδ hδδ₀
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨η, hηe⟩ : ∃ x : ℝ, x = Real.exp (-(L' * (m + 1) + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηe]; exact Real.exp_pos _
  have hη1 : η ≤ 1 := by
    rw [hηe, Real.exp_le_one_iff]
    have : 0 ≤ L' * ((m : ℝ) + 1) := mul_nonneg hL' (by linarith)
    linarith
  obtain ⟨V, hVe⟩ : ∃ x : ℝ, x = MeasureTheory.volume.real (Metric.closedBall (0 : Fin d → ℝ) δ) :=
    ⟨_, rfl⟩
  have hV : V = (2 * δ) ^ d := by rw [hVe]; exact volume_real_pi_closedBall hδ.le
  have hVpos : 0 < V := by rw [hV]; exact pow_pos (by linarith) _
  obtain ⟨ε, hεe⟩ : ∃ x : ℝ, x = ε₀ / V := ⟨_, rfl⟩
  have hεV : ε * V = ε₀ := by rw [hεe]; exact div_mul_cancel₀ _ hVpos.ne'
  have hε : 0 ≤ ε := by rw [hεe]; exact div_nonneg hε₀.le hVpos.le
  have hδ1 : δ ≤ δ₁ := hδδ₀.trans (by rw [hδ₀e]; exact min_le_left _ _)
  have hδS : δ * ∑ i, nm (b i) ≤ 1 := by
    have h : δ ≤ 1 / (∑ i, nm (b i) + 1) := hδδ₀.trans (by rw [hδ₀e]; exact min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  have hpt : ∀ (i : ℕ) (k : Mat ℝ (g + g)), Reach W r' i k₀ k → ∀ y : Fin d → ℝ, ‖y‖ ≤ δ →
      Real.log (‖Φ (cx (k * eb b y))‖ ^ 2 + η) ≤ C₀ + C₁ * i := by
    intro i k hR y hy
    have h := log_normSq_basisExp_le hg hA hW hη hη1 hδS (hR.isSymplectic_of_reach hk) hN (hR.matrixNorm_le_two_pow_mul_of_reach hr'1) hy
    rw [hC₀e, hC₁e]
    linarith
  have hupI : ∀ (i : ℕ) k, Reach W r' i k₀ k →
      ε * regularisedLogCubeIntegral Φ b η δ k ≤ ε₀ * C₀ + ε₀ * C₁ * i := by
    intro i k hR
    have h := integral_closedBall_le_mul_volume (continuous_log_normSq_basisExp hW hΦ hη (hR.isSymplectic_of_reach hk)) (hpt i k hR)
    rw [← hVe] at h
    have h2 : ε * regularisedLogCubeIntegral Φ b η δ k ≤ ε * ((C₀ + C₁ * i) * V) := mul_le_mul_of_nonneg_left h hε
    have e : ε * ((C₀ + C₁ * i) * V) = ε₀ * C₀ + ε₀ * C₁ * i := by rw [← hεV]; ring
    linarith
  have hlb : ∀ y : Fin d → ℝ, ‖y‖ ≤ δ → -CL ≤ Real.log (‖Φ (cx (k₀ * eb b y))‖ ^ 2 + η) := by
    intro y hy
    have h1 := hlow y (hy.trans hδ1)
    have h2 : (‖Φ (cx k₀)‖ / 2) ^ 2 ≤ ‖Φ (cx (k₀ * eb b y))‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : Real.log (‖Φ (cx k₀)‖ ^ 2 / 4) ≤ Real.log (‖Φ (cx (k₀ * eb b y))‖ ^ 2 + η) :=
      Real.log_le_log (div_pos (pow_pos hp 2) (by norm_num)) (by linarith)
    have h4 := neg_abs_le (Real.log (‖Φ (cx k₀)‖ ^ 2 / 4))
    rw [hCLe]
    linarith
  have hlowI0 : -CL * V ≤ regularisedLogCubeIntegral Φ b η δ k₀ := by
    have h := mul_volume_le_integral_closedBall (continuous_log_normSq_basisExp hW hΦ hη hk) hlb
    rw [← hVe] at h
    exact h
  have hlowI : -(ε₀ * CL) ≤ ε * regularisedLogCubeIntegral Φ b η δ k₀ := by
    have h := mul_le_mul_of_nonneg_left hlowI0 hε
    have e : ε * (-CL * V) = -(ε₀ * CL) := by rw [← hεV]; ring
    linarith
  have hwalk := stabilizer_orbit_walk_iteration hW hΦ hη hε hnear hk hr₁ (hr₁'.trans hρs0) hr₁C hr₁2 hr₂
    (hr₂'.trans hρs0) hr₂C hr₂2 hG₁ hG₂ hlowI hupI (by linarith) hε₀2 hc₁
  have hkm : ∃ k, Reach W r' m k₀ k ∧ c₁ / 2 * m - Cf ≤ uu b k ∧
      -(Lm * (m + 1)) * V ≤ regularisedLogCubeIntegral Φ b η δ k := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      refine ⟨k₀, walk_reach_zero W r' k₀, ?_, ?_⟩
      · have := neg_abs_le (uu b k₀)
        push_cast
        linarith
      · have := mul_le_mul_of_nonneg_right hCLLm hVpos.le
        push_cast
        linarith
    · obtain ⟨k, hR, hP⟩ := hwalk m hm
      have hk' := hR.isSymplectic_of_reach hk
      have hu := hupI m k hR
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      refine ⟨k, hR, ?_, ?_⟩
      · have hprod : 0 ≤ (c₁ / 2 - ε₀ * C₁) * ((m : ℝ) - 1) :=
          mul_nonneg (by linarith) (by linarith)
        have := neg_abs_le (uu b k₀)
        linarith
      · have hnk := hR.matrixNorm_le_two_pow_mul_of_reach hr'1
        have hnk1 : 1 ≤ nm k := hk'.one_le_matrixNorm_of_isSymplectic hg
        have hlog : Real.log (nm k) ≤ m * Real.log 2 + Real.log (nm k₀) := by
          calc Real.log (nm k) ≤ Real.log (2 ^ m * nm k₀) := Real.log_le_log (by linarith) hnk
            _ = m * Real.log 2 + Real.log (nm k₀) := by
              rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
        have huk := huu k hk'
        have hCl := mul_le_mul_of_nonneg_left hlog hCu
        have hP0 : 0 ≤ 2 * c₀ + c₁ * ((m : ℝ) - 1) := by
          have := mul_nonneg hc₁.le (by linarith : (0 : ℝ) ≤ m - 1); linarith
        have hεl : -(K₀ + K₁ * m) ≤ ε * regularisedLogCubeIntegral Φ b η δ k := by
          rw [hK₀e, hK₁e]
          have := neg_abs_le (uu b k₀)
          linarith
        have hK₀0 : 0 ≤ K₀ := (mul_nonneg hε₀.le hCL).trans hK₀
        have hεl2 : -(Lm * ε₀ * (m + 1)) ≤ ε * regularisedLogCubeIntegral Φ b η δ k := by
          rw [hLm]
          linarith [mul_nonneg hK₀0 hm0]
        have h5 := mul_le_mul_of_nonneg_left hεl2 hVpos.le
        have h6 : ε₀ * (-(Lm * (m + 1)) * V) ≤ ε₀ * regularisedLogCubeIntegral Φ b η δ k := by
          have e1 : V * (ε * regularisedLogCubeIntegral Φ b η δ k) = ε₀ * regularisedLogCubeIntegral Φ b η δ k := by
            rw [← hεV]; ring
          have e2 : V * (-(Lm * ε₀ * (m + 1))) = ε₀ * (-(Lm * (m + 1)) * V) := by ring
          linarith
        exact le_of_mul_le_mul_left h6 hε₀
  obtain ⟨k, hR, huk, hℓk⟩ := hkm
  have hk' := hR.isSymplectic_of_reach hk
  have hf := continuous_log_normSq_basisExp hW hΦ hη hk'
  have hU : ∀ y : Fin d → ℝ, ‖y‖ ≤ δ →
      Real.log (‖Φ (cx (k * eb b y))‖ ^ 2 + η) ≤ Um * (m + 1) := by
    intro y hy
    have h := hpt m k hR y hy
    rw [hUme]
    linarith [mul_nonneg hC₀ hm0, mul_nonneg hC₁ hm0]
  have hUL : 0 < Um * (m + 1) + Lm * (m + 1) := by
    linarith [mul_nonneg hLm0 hm0, mul_nonneg (by linarith : 0 ≤ Um - 1) hm0]
  have hmk := markov_half_volume_closedBall_le hf hUL hU (by rw [← hVe]; exact hℓk)
  have hsub : {y : Fin d → ℝ | ‖y‖ ≤ δ ∧ -(2 * (Lm * (m + 1)) + Um * (m + 1)) <
      Real.log (‖Φ (cx (k * eb b y))‖ ^ 2 + η)} ⊆
      {y : Fin d → ℝ | ‖y‖ ≤ δ ∧ Real.exp (-Cf * (m + 1)) ≤ ‖Φ (cx (k * eb b y))‖} := by
    rintro y ⟨hy, hlt⟩
    refine ⟨hy, ?_⟩
    have hx0 : 0 ≤ ‖Φ (cx (k * eb b y))‖ := norm_nonneg _
    have hpos : 0 < ‖Φ (cx (k * eb b y))‖ ^ 2 + η := add_pos_of_nonneg_of_pos (sq_nonneg _) hη
    have h1 : Real.exp (-(L' * (m + 1))) < ‖Φ (cx (k * eb b y))‖ ^ 2 + η := by
      rw [← Real.exp_log hpos]
      apply Real.exp_lt_exp.2
      rw [hL'e]
      linarith
    have he1 : Real.exp (-1) ≤ 1 / 2 := by
      have h := Real.add_one_le_exp 1
      have hmul : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
      linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-1)).le]
    have hE := Real.exp_pos (-(L' * (m + 1)))
    have hηle : η ≤ Real.exp (-(L' * (m + 1))) / 2 := by
      rw [hηe, neg_add, Real.exp_add]
      linarith [mul_le_mul_of_nonneg_left he1 hE.le]
    have hexp : Real.exp (-Cf * (m + 1) + -Cf * (m + 1)) ≤ Real.exp (-(L' * (m + 1)) + -1) :=
      Real.exp_le_exp.2 (by linarith [mul_nonneg (by linarith : 0 ≤ 2 * Cf - L' - 1) (by linarith : (0 : ℝ) ≤ m + 1)])
    rw [Real.exp_add, Real.exp_add] at hexp
    have h4 : Real.exp (-Cf * (m + 1)) ^ 2 ≤ ‖Φ (cx (k * eb b y))‖ ^ 2 := by
      rw [sq]
      linarith [mul_le_mul_of_nonneg_left he1 hE.le]
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le hx0 two_ne_zero).1 h4
  refine ⟨k, walk_reach_mono hR hr'r, huk, ?_⟩
  have hT : ENNReal.ofReal (MeasureTheory.volume.real (Metric.closedBall (0 : Fin d → ℝ) δ) / 2) ≤
      MeasureTheory.volume {y : Fin d → ℝ | ‖y‖ ≤ δ ∧ -(2 * (Lm * (m + 1)) + Um * (m + 1)) <
        Real.log (‖Φ (cx (k * eb b y))‖ ^ 2 + η)} := ENNReal.ofReal_le_of_le_toReal hmk
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hT.trans (MeasureTheory.measure_mono hsub))
  rw [← hVe, hV]
  have := pow_le_pow_left₀ hδ.le (by linarith : δ ≤ 2 * δ) d
  linarith

end MumfordTateTateForms
