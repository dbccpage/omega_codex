import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.SimplicityTransfer
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.Parameters
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FromAbsoluteConvergence
set_option autoImplicit false
open NumberField Complex Filter Topology Metric
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4e
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

set_option maxHeartbeats 800000 in
theorem main_of_GE (hGE : GramEntryBoundStatement) : ArtinGalois.PW.FirstPartOfContinuation := by
  unfold ArtinGalois.PW.FirstPartOfContinuation ArtinGalois.PW.LogDerivLemmaFirstPart
  intro hA4b hMS hSubgroupTreeOfCharts hMuellerSpehFixedFormBound hBTZ hHT hBr hL1D hOne hCompTw hConductorInfCharCompat k k' L K _ _ _ _ hS T hBase
  obtain ⟨CG, hCG, hPB⟩ := pair_bound hGE
  obtain ⟨A₀, hA₀⟩ := hA4b hSubgroupTreeOfCharts hMuellerSpehFixedFormBound hBTZ hHT hBr hL1D hOne hCompTw hConductorInfCharCompat k k' L K hS T hBase
  refine ⟨A₀, fun A hA => ⟨1, le_rfl, fun C₁ Tw n gc D => ?_⟩⟩
  obtain ⟨Cb, _, hb⟩ := hA₀ A hA
  obtain ⟨_, _, hsumm, _⟩ := hb C₁ Tw n gc D
  obtain ⟨CL, hCL⟩ := hL1D k k' L K hS T gc hBase (2 * A + 1)
  obtain ⟨K₁, hK₁⟩ := hCL Tw n 1 le_rfl
  intro W c E
  set W0 := ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc with hW0
  have hq : ∀ p : (base T).P, 0 < nm p := primePowerNorm_pos_of_twist T
  have hde : ∀ π π' : (base T).Form, (base T).rank π ≤ 2 * A + 1 → (base T).rank π' ≤ 2 * A + 1 →
      ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W0 π π' (pairEntireFunction W0 π π') ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 →
        ‖pairEntireFunction W0 π π' z‖ ≤ K₁ * ((base T).cond π * (base T).cond π' * (2 + ‖z‖)) ^ (CL * 1) := by
    intro π π' h h'
    obtain ⟨g, hg, hbd⟩ := hK₁ π π' h h'
    have hg' := isEntireRankinSelbergExtension_gfun W0 π π' ⟨g, hg⟩
    rw [isEntireRankinSelbergExtension_unique W0 π π' _ _ hg' hg]
    exact ⟨hg, hbd⟩
  have hsumm' : ∀ π : (base T).Form, (base T).rank π ≤ 2 * A + 1 →
      ∀ y > (0 : ℝ), Summable fun q => ‖sh (W0.dat π) y q‖ ^ 2 := fun π h => hsumm π h
  set K₁' := max K₁ 1 with hK₁'
  set C' := max (CL * 1) 0 with hC'
  have hK1 : 1 ≤ K₁' := le_max_right _ _
  have hC0 : 0 ≤ C' := le_max_right _ _
  set c₀ := Real.log 50 + 2 * Real.log K₁' + 2 * C' * Real.log 5 with hc₀
  set c₁ := 6 * C' * |E| with hc₁
  have hc0 : 0 ≤ c₀ := by
    have := Real.log_nonneg hK1
    have : 0 ≤ Real.log 50 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    positivity
  have hc1 : 0 ≤ c₁ := by positivity
  obtain ⟨s₀, hs₀6, hs₀⟩ := params CG c₀ c₁ ((2 * A + 1 : ℕ) : ℝ) hCG.le hc0 hc1
  refine ⟨Real.exp (s₀ ^ 10), fun T' hT' π π₁ π₂ z₁ z₂ hρ hz hz1 hz2 => ?_⟩
  set Lg := Real.log T' with hLg
  have hL : s₀ ^ 10 ≤ Lg := by
    rw [hLg, ← Real.log_exp (s₀ ^ 10)]
    exact Real.log_le_log (Real.exp_pos _) hT'
  have hs₀0 : 0 < s₀ := by linarith
  have hL0 : 0 < Lg := lt_of_lt_of_le (by positivity) hL
  set s := Lg ^ (1 / 10 : ℝ) with hs
  have hsL : s ^ 10 = Lg := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hss₀ : s₀ ≤ s := by
    have h1 := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h2 : (s₀ ^ 10) ^ (1 / 10 : ℝ) = s₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs₀0.le]; norm_num
    rwa [h2] at h1
  have hs6 : 6 ≤ s := le_trans hs₀6 hss₀
  have hs0 : 0 < s := by linarith
  have hLm2 : Real.log T' ^ (-2 : ℝ) = 1 / s ^ 20 := by
    rw [← hLg, Real.rpow_neg hL0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← hsL,
      ← pow_mul, one_div]
  set p : Fin 3 → (base T).Form := ![π, π₁, π₂] with hp
  have hpr : ∀ i, (base T).rank (p i) ≤ 2 * A + 1 ∧ (base T).cond (p i) ≤ T' ^ E := by
    intro i
    fin_cases i
    · exact hρ π (by simp)
    · exact hρ π₁ (by simp)
    · exact hρ π₂ (by simp)
  obtain ⟨hz1i, hz1r⟩ := hz z₁ (by simp)
  obtain ⟨hz2i, hz2r⟩ := hz z₂ (by simp)
  rw [hLm2] at hz1r hz2r
  set gf := pairEntireFunction W0 with hgf
  have hdeP : ∀ i j, ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W0 (p i) (p j) (gf (p i) (p j)) := fun i j => (hde _ _ (hpr i).1 (hpr j).1).1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs₀ s hss₀ 0 (by norm_num)
  have hreg : ∀ (ρ ρ' : (base T).Form) (z : ℂ), (base T).rank ρ ≤ 2 * A + 1 → (base T).rank ρ' ≤ 2 * A + 1 →
      -(1 / s ^ 20) ≤ z.re → -2 / ((max ((base T).rank ρ) ((base T).rank ρ') : ℝ) ^ 2 + 1) < z.re := by
    intro ρ ρ' z h h' hzr
    have hm : (max ((base T).rank ρ) ((base T).rank ρ') : ℝ) ≤ ((2 * A + 1 : ℕ) : ℝ) := by
      exact_mod_cast max_le h h'
    have hm0 : (0 : ℝ) ≤ (max ((base T).rank ρ) ((base T).rank ρ') : ℝ) := by positivity
    have : 2 / (((2 * A + 1 : ℕ) : ℝ) ^ 2 + 1) ≤ 2 / ((max ((base T).rank ρ) ((base T).rank ρ') : ℝ) ^ 2 + 1) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    rw [neg_div]
    linarith
  have hzero : ∀ (ρ ρ' : (base T).Form) (z : ℂ), (base T).rank ρ ≤ 2 * A + 1 → (base T).rank ρ' ≤ 2 * A + 1 →
      -(1 / s ^ 20) ≤ z.re → (worldOfWeightMass T Tw n gc D).DD ρ ρ' z = 0 → gf ρ ρ' z = 0 := by
    intro ρ ρ' z h h' hzr h0
    have hx := hreg ρ ρ' z h h' hzr
    have hd := continuedRankinSelberg_eq_ite_entire T Tw n gc D ρ ρ' (gf ρ ρ') (hde ρ ρ' h h').1 (rank_pos T ρ) z hx
    rw [hd] at h0
    have hz1 : z + 1 ≠ 0 := by
      intro he
      have := congrArg Complex.re he
      simp at this
      have hm : (1 : ℝ) ≤ (max ((base T).rank ρ) ((base T).rank ρ') : ℝ) := by
        exact_mod_cast le_trans (rank_pos T ρ) (le_max_left _ _)
      have : -1 ≤ -2 / ((max ((base T).rank ρ) ((base T).rank ρ') : ℝ) ^ 2 + 1) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    split_ifs at h0
    · exact (div_eq_zero_iff.1 h0).resolve_right hz1
    · exact h0
  have hg1 : gf π π₁ z₁ = 0 := hzero π π₁ z₁ (hpr 0).1 (hpr 1).1 hz1r hz1
  have hg2 : gf π π₂ z₂ = 0 := hzero π π₂ z₂ (hpr 0).1 (hpr 2).1 hz2r hz2
  set t : Fin 3 → ℝ := ![0, -z₁.im, -z₂.im] with ht
  have htb : ∀ i, |t i| ≤ T' ^ E := by
    intro i
    fin_cases i
    · simp [ht]; exact Real.rpow_nonneg (lt_of_lt_of_le (Real.exp_pos _) hT').le E
    · simp [ht]; exact hz1i
    · simp [ht]; exact hz2i
  have hanti : ∀ m : ℕ, 1 / s ^ (10 + 2 * (m + 1)) < 1 / s ^ (10 + 2 * m) := by
    intro m
    apply one_div_lt_one_div_of_lt (by positivity)
    exact pow_lt_pow_right₀ (by linarith) (by omega)
  obtain ⟨m, hm⟩ := free_window (fun m => 1 / s ^ (10 + 2 * m)) hanti ![|t 0 - t 1|, |t 0 - t 2|, |t 1 - t 2|]
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hs₀ s hss₀ m.val m.isLt
  set X := s ^ (10 + 2 * m.val) with hX
  have hXs : s ^ (10 + 2 * (m.val + 1)) = X * s ^ 2 := by rw [hX, ← pow_add]; ring_nf
  have hwin : ∀ i j, ¬ (1 / (X * s ^ 2) < |t i - t j| ∧ |t i - t j| < 1 / X) := by
    have hk : ∀ k : Fin 3, ¬ (1 / (X * s ^ 2) < ![|t 0 - t 1|, |t 0 - t 2|, |t 1 - t 2|] k ∧
        ![|t 0 - t 1|, |t 0 - t 2|, |t 1 - t 2|] k < 1 / X) := by
      intro k hk'
      apply hm k
      rw [hXs]
      exact hk'
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (simp only [sub_self, abs_zero]; intro h; have : (0 : ℝ) < 1 / (X * s ^ 2) := by positivity
         linarith [h.1])
      | exact hk 0 | exact hk 1 | exact hk 2
      | (rw [abs_sub_comm]; exact hk 0) | (rw [abs_sub_comm]; exact hk 1) | (rw [abs_sub_comm]; exact hk 2)
  have hT'0 : 0 < T' := lt_of_lt_of_le (Real.exp_pos _) hT'
  set TE := T' ^ E with hTE
  have hTE0 : 0 ≤ TE := Real.rpow_nonneg hT'0.le E
  have hcond : ∀ i, 1 ≤ (base T).cond (p i) := fun i => cond_one_le T (p i)
  have hTE1 : 1 ≤ TE := le_trans (hcond 0) (hpr 0).2
  set R₀ : ℝ := 1 + 2 * TE with hR₀
  set Q : ℝ := TE * TE * (2 + R₀) with hQ
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ TE * TE := one_le_mul_of_one_le_of_one_le hTE1 hTE1
    have : (1 : ℝ) ≤ 2 + R₀ := by rw [hR₀]; linarith
    exact one_le_mul_of_one_le_of_one_le (by assumption) this
  set M : ℝ := K₁' * Q ^ C' with hM
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_rpow hQ1 hC0)
  have hup : ∀ i j, ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 → ‖z‖ ≤ R₀ → ‖gf (p i) (p j) z‖ ≤ M := by
    intro i j z h1 h2 h3
    have hb := (hde (p i) (p j) (hpr i).1 (hpr j).1).2 z h1 h2
    have hci := hcond i
    have hcj := hcond j
    have hz2 : (2 : ℝ) ≤ 2 + ‖z‖ := by linarith [norm_nonneg z]
    have hb1 : 1 ≤ (base T).cond (p i) * (base T).cond (p j) * (2 + ‖z‖) := by
      have : (1 : ℝ) ≤ (base T).cond (p i) * (base T).cond (p j) := one_le_mul_of_one_le_of_one_le hci hcj
      nlinarith
    have hbQ : (base T).cond (p i) * (base T).cond (p j) * (2 + ‖z‖) ≤ Q := by
      rw [hQ]
      apply mul_le_mul (mul_le_mul (hpr i).2 (hpr j).2 (by linarith) hTE0) (by linarith) (by linarith)
        (by positivity)
    calc ‖gf (p i) (p j) z‖ ≤ K₁ * ((base T).cond (p i) * (base T).cond (p j) * (2 + ‖z‖)) ^ (CL * 1) := hb
      _ ≤ K₁' * Q ^ C' := by
          apply mul_le_mul (le_max_left _ _) (rpow_unif _ _ _ hb1 hbQ) (by positivity) (by linarith)
  set B : ℝ := Real.log (50 * M ^ 2) with hB
  have hB0 : 0 ≤ B := Real.log_nonneg (by nlinarith)
  have hBle : B ≤ c₀ + c₁ * s ^ 10 := by
    have hQl : Real.log Q ≤ 3 * |E| * Lg + Real.log 5 := by
      have hTEe : TE = Real.exp (E * Lg) := by rw [hTE, Real.rpow_def_of_pos hT'0, hLg]; ring_nf
      have e1 : Real.log Q = E * Lg + E * Lg + Real.log (3 + 2 * Real.exp (E * Lg)) := by
        rw [hQ, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), hR₀, hTEe,
          Real.log_exp]
        ring_nf
      rw [e1]
      have := log_three (E * Lg)
      have h' : E * Lg ≤ |E| * Lg := mul_le_mul_of_nonneg_right (le_abs_self E) hL0.le
      have h'' : |E * Lg| = |E| * Lg := by rw [abs_mul, abs_of_pos hL0]
      linarith
    have e2 : B = Real.log 50 + 2 * (Real.log K₁' + C' * Real.log Q) := by
      rw [hB, Real.log_mul (by norm_num) (by positivity), Real.log_pow, hM,
        Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
      push_cast; ring
    rw [e2, hc₀, hc₁, hsL]
    nlinarith [mul_le_mul_of_nonneg_left hQl hC0]
  have hgr : ∀ i j, ∀ w ∈ closedBall (((1 / 5 : ℝ)) : ℂ) (4 * (1 / 5)),
      ‖hh gf p t i j w‖ ≤ Real.exp B * ‖hh gf p t i j ((1 / 5 : ℝ) : ℂ)‖ := by
    intro i j w hw
    have hR : 1 + |t i - t j| ≤ R₀ := by
      have := abs_sub (t i) (t j)
      rw [hR₀]; linarith [htb i, htb j]
    have hup' : ∀ g ∈ [gf (p i) (p j), gf (p i) (p i), gf (p j) (p j)], ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 →
        ‖z‖ ≤ R₀ → ‖g z‖ ≤ M := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hup i j
      · exact hup i i
      · exact hup j j
    have := growth W0 hq (p i) (p j) (gf (p i) (p j)) (gf (p i) (p i)) (gf (p j) (p j)) (hdeP i j) (hdeP i i)
      (hdeP j j) (hsumm' _ (hpr i).1) (hsumm' _ (hpr j).1) M R₀ (t i - t j) (by linarith) hup' hR w hw
    simp only [hh]
    exact this
  have hc := core gf p t z₁ z₂ CG (1 / 5) B (1 / (X * s)) (3 / s) (1 / (X * s ^ 2)) (1 / X) (1 / s ^ 20) hCG hPB
    (fun i j => (hdeP i j).1) (fun i j z hz => isEntireRankinSelbergExtension_ne W0 _ _ _ (hdeP i j) z hz)
    (fun i j z => isEntireRankinSelbergExtension_conj W0 (p i) (p j) _ _ (hdeP i j) (hdeP j i) z) (by norm_num) hgr (by positivity) q4
    (by positivity) q3 (shiftedGramFunction_neg_logDeriv_posSemidef W0 hq p t hdeP (fun i => hsumm' _ (hpr i).1) _ (by positivity))
    (by simpa [hp] using hg1) (by simpa [hp] using hg2) (by simp [ht]) (by simp [ht]) (by simp [ht]) hz1r hz2r
    (by positivity) q1 q2 hwin hB0 (q6 B hB0 hBle)
  obtain ⟨hc1, hc2, hc3⟩ := hc
  refine ⟨by simpa [hp] using hc1, hc2, ?_⟩
  have hd : deriv (gf π π₁) z₁ ≠ 0 := by simpa [hp] using hc3
  have hdd01 : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W0 π π₁ (gf π π₁) := hdeP 0 1
  have hm : (1 : ℝ) ≤ (max ((base T).rank π) ((base T).rank π₁) : ℝ) := by
    exact_mod_cast le_trans (rank_pos T π) (le_max_left _ _)
  have hx1 : -1 ≤ -2 / ((max ((base T).rank π) ((base T).rank π₁) : ℝ) ^ 2 + 1) := by
    have hm2 : (1 : ℝ) ≤ (max ((base T).rank π) ((base T).rank π₁) : ℝ) ^ 2 := one_le_pow₀ hm
    rw [le_div_iff₀ (by positivity)]; linarith
  have hzU : z₁ ∈ {w : ℂ | -2 / ((max ((base T).rank π) ((base T).rank π₁) : ℝ) ^ 2 + 1) < w.re} :=
    hreg π π₁ z₁ (hpr 0).1 (hpr 1).1 hz1r
  have hF : ∀ w ∈ {w : ℂ | -2 / ((max ((base T).rank π) ((base T).rank π₁) : ℝ) ^ 2 + 1) < w.re},
      (worldOfWeightMass T Tw n gc D).DD π π₁ w = if π = π₁ then gf π π₁ w / (w + 1) else gf π π₁ w :=
    fun w hw => continuedRankinSelberg_eq_ite_entire T Tw n gc D π π₁ (gf π π₁) hdd01 (rank_pos T π) w hw
  have h1U : ∀ w ∈ {w : ℂ | -2 / ((max ((base T).rank π) ((base T).rank π₁) : ℝ) ^ 2 + 1) < w.re}, w + 1 ≠ 0 := by
    intro w hw he
    have := congrArg Complex.re he
    simp at this
    have : -2 / ((max ((base T).rank π) ((base T).rank π₁) : ℝ) ^ 2 + 1) < w.re := hw
    linarith
  exact deriv_transfer ((worldOfWeightMass T Tw n gc D).DD π π₁) (gf π π₁) _
    (isOpen_lt continuous_const Complex.continuous_re) z₁ hzU (π = π₁) hF h1U (hdd01.1 z₁) hg1 hd
end ArtinGaloisProofs.a4e
