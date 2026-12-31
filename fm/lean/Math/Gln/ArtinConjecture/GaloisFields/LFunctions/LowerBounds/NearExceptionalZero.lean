import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.ConclusionPart02
import Gln.ArtinConjecture.GaloisFields.LFunctions.LowerBounds.VerticalLineBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.LowerBounds.PointwiseBound
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowerBoundNearExceptionalZero
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

theorem cond_nonneg {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (π : (base T).Form) : 0 ≤ (base T).cond π := by
  show 0 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond _
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  refine mul_nonneg (finprod_nonneg fun v => pow_nonneg (by unfold RamanujanSelberg.q; positivity) _) (Finset.prod_nonneg fun τ _ => Multiset.prod_nonneg ?_)
  intro x hx
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.1 hx
  positivity

theorem pow_add_one_le (T E : ℝ) (hT : 2 ≤ T) : T ^ E + 1 ≤ T ^ (max E 0 + 1) ∧ T ^ E ≤ T ^ (max E 0 + 1) := by
  have hT1 : 1 ≤ T := by linarith
  have h1 : T ^ E ≤ T ^ max E 0 := Real.rpow_le_rpow_of_exponent_le hT1 (le_max_left _ _)
  have h2 : 1 ≤ T ^ max E 0 := Real.one_le_rpow hT1 (le_max_right _ _)
  have h3 : T ^ (max E 0 + 1) = T ^ max E 0 * T := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [h3]
  constructor <;> nlinarith

end ArtinGaloisProofs.LowerBoundNearExceptionalZero

open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW ArtinGaloisProofs.LowerBoundNearExceptionalZero

set_option maxHeartbeats 800000 in
theorem ArtinGalois.PW.secondPartOfFirstPart_holds : ArtinGalois.PW.SecondPartOfFirstPart := by
  unfold ArtinGalois.PW.SecondPartOfFirstPart ArtinGalois.PW.LogDerivLemmaSecondPart
  intro hb hc he1 hMS hSubgroupTreeOfCharts hMuellerSpehFixedFormBound hBTZ hHT hBr hL1D hOne hCompTw hConductorInfCharCompat k k' L K _ _ _ _ hS T hBF
  obtain ⟨Ab, hAb⟩ := hb hSubgroupTreeOfCharts hMuellerSpehFixedFormBound hBTZ hHT hBr hL1D hOne hCompTw hConductorInfCharCompat k k' L K hS T hBF
  obtain ⟨Ac, hAc⟩ := hc hSubgroupTreeOfCharts hMuellerSpehFixedFormBound hBTZ hHT hBr hL1D hOne hCompTw hConductorInfCharCompat k k' L K hS T hBF
  obtain ⟨Ae, hAe⟩ := he1 hMS hSubgroupTreeOfCharts hMuellerSpehFixedFormBound hBTZ hHT hBr hL1D hOne hCompTw hConductorInfCharCompat k k' L K hS T hBF
  refine ⟨max Ab (max Ac Ae), fun A hA => ?_⟩
  obtain ⟨Cb, -, hCb⟩ := hAb A (le_trans (le_max_left _ _) hA)
  obtain ⟨Cc, hCc1, hCc⟩ := hAc A (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA)
  obtain ⟨Ce, -, hCe⟩ := hAe A (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA)
  refine ⟨1, le_refl _, fun C₁ Tw n gc D => ?_⟩
  intro W c E ε hε
  obtain ⟨-, hbAn, hbSum, hbDL⟩ := hCb C₁ Tw n gc D
  obtain ⟨hgrow, hnsq⟩ := hCc C₁ Tw n gc D
  have hun := hCe C₁ Tw n gc D
  clear hAb hAc hAe hCb hCc hCe hb hc he1
  set E' : ℝ := max E 0 + 1 with hE'
  have hE'1 : 1 ≤ E' := by rw [hE']; linarith [le_max_right E 0]
  set P : ℝ := 3 * E' + 2 with hP
  have hP0 : 0 < P := by rw [hP]; linarith
  obtain ⟨T₁, hT₁⟩ := hun E'
  obtain ⟨K₀, hK₀⟩ := hgrow (ε / (4 * P)) (by positivity)
  obtain ⟨T₂, hT₂⟩ := hnsq E (ε / 4) (by positivity)
  set θ : ℝ := (⟨A, C₁, Cb⟩ : Consts).ϑ with hθdef
  have hθ : 0 < θ := by rw [hθdef]; unfold Consts.ϑ; positivity
  set Kp : ℝ := max K₀ 1 with hKp
  have hKp1 : 1 ≤ Kp := le_max_right _ _
  set B₀ : ℝ := Real.log (2 * Kp) + P * Cc with hB₀
  have hB0 : 0 ≤ B₀ := by
    have : 0 ≤ Real.log (2 * Kp) := Real.log_nonneg (by linarith)
    have : 0 ≤ P * Cc := by positivity
    linarith
  obtain ⟨T₃, hT₃⟩ := Filter.eventually_atTop.1 (ev_T B₀ ε θ hε hB0 hθ)
  refine ⟨max T₁ (max T₂ T₃), fun T' hT' π π' hρ z hzre hzim m hm => ?_⟩
  have hT'1 : T₁ ≤ T' := le_trans (le_max_left _ _) hT'
  have hT'2 : T₂ ≤ T' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT'
  have hT'3 : T₃ ≤ T' := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT'
  obtain ⟨h2T, hL24, hθL, hmain⟩ := hT₃ T' hT'3
  have hT0 : 0 < T' := by linarith
  have hT1 : 1 ≤ T' := by linarith
  have hLpos : 0 < Real.log T' := by linarith
  have hL1 : 1 ≤ Real.log T' := by linarith
  have e3 : Real.log T' ^ (-3 : ℝ) = 1 / Real.log T' ^ 3 := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num]; exact rpow_neg_nat _ hLpos 3
  have e2 : Real.log T' ^ (-2 : ℝ) = 1 / Real.log T' ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num]; exact rpow_neg_nat _ hLpos 2
  have e10 : Real.log T' ^ (-10 : ℝ) = 1 / Real.log T' ^ 10 := by
    rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num]; exact rpow_neg_nat _ hLpos 10
  rw [e3] at hzre
  rw [e2] at hm
  have hρ1 := hρ π (by simp)
  have hρ2 := hρ π' (by simp)
  obtain ⟨hEE1, hEE2⟩ := pow_add_one_le T' E h2T
  rw [← hE'] at hEE1 hEE2
  have hr1 : T' ^ (-ε) = Real.exp (-(ε * Real.log T')) := by
    rw [Real.rpow_def_of_pos hT0]; ring_nf
  have hr2 : T' ^ ε = Real.exp (ε * Real.log T') := by
    rw [Real.rpow_def_of_pos hT0, mul_comm]
  have hθθ : (⟨A, C₁, Cc⟩ : Consts).ϑ = θ := rfl
  have hCeq : (⟨A, C₁, Cc⟩ : Consts).C = Cc := rfl
  have hfd : DifferentiableOn ℂ (W.DD π π') {w | -θ < w.re} :=
    (hbAn π π' hρ1.1 hρ2.1).differentiableOn.mono
      (fun w (hw : -θ < w.re) => show -θ ≤ w.re from le_of_lt hw)
  have hU : ∀ w : ℂ, -(1 / Real.log T' ^ 2) ≤ w.re → w.re ≤ 1 → |w.im| ≤ T' ^ E + 1 →
      ‖W.DD π π' w‖ ≤ Kp * Real.exp (P * Cc) * Real.exp (ε / 4 * Real.log T') := by
    intro w hw1 hw2 hw3
    have hθ2 : 1 / Real.log T' ^ 2 < θ := by
      have : 1 / Real.log T' ^ 2 ≤ 2 / Real.log T' ^ 2 := by
        apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hK := hK₀ π π' hρ1.1 hρ2.1 w (by rw [hθθ]; linarith)
    rw [hCeq] at hK
    set Q := (base T).cond π * (base T).cond π' * (1 + ‖w‖) with hQdef
    set y := Cc * max (-w.re) 0 + ε / (4 * P) with hydef
    have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg (cond_nonneg T π) (cond_nonneg T π')) (by positivity)
    have hy0 : 0 ≤ y := by positivity
    have hEp : 1 ≤ T' ^ E' := Real.one_le_rpow hT1 (by linarith)
    have hT2 : T' ^ (E' + 2) = T' ^ E' * T' ^ 2 := by
      rw [Real.rpow_add hT0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnw : 1 + ‖w‖ ≤ T' ^ (E' + 2) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im w
      have h2 : |w.re| ≤ 1 := by
        rw [abs_le]; constructor
        · have : 1 / Real.log T' ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
          linarith
        · exact hw2
      have h4 : (4 : ℝ) ≤ T' ^ 2 := by nlinarith
      rw [hT2]; nlinarith
    have hQ : Q ≤ T' ^ P := by
      have hP' : T' ^ P = T' ^ E' * T' ^ E' * T' ^ (E' + 2) := by
        rw [← Real.rpow_add hT0, ← Real.rpow_add hT0, hP]; ring_nf
      rw [hP', hQdef]
      have hc1 : (base T).cond π ≤ T' ^ E' := hρ1.2.trans hEE2
      have hc2 : (base T).cond π' ≤ T' ^ E' := hρ2.2.trans hEE2
      have h0 := cond_nonneg T π
      have h0' := cond_nonneg T π'
      apply mul_le_mul (mul_le_mul hc1 hc2 h0' (by linarith)) hnw (by positivity) (by positivity)
    have hQy : Q ^ y ≤ (T' ^ P) ^ y := Real.rpow_le_rpow hQ0 hQ hy0
    rw [← Real.rpow_mul hT0.le] at hQy
    have hyb : y ≤ Cc * (1 / Real.log T' ^ 2) + ε / (4 * P) := by
      rw [hydef]
      have : max (-w.re) 0 ≤ 1 / Real.log T' ^ 2 := max_le (by linarith) (by positivity)
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ Cc)
      linarith
    have hexp : T' ^ (P * y) ≤ Real.exp (P * Cc) * Real.exp (ε / 4 * Real.log T') := by
      calc T' ^ (P * y) ≤ T' ^ (P * (Cc * (1 / Real.log T' ^ 2) + ε / (4 * P))) :=
            Real.rpow_le_rpow_of_exponent_le hT1 (mul_le_mul_of_nonneg_left hyb hP0.le)
        _ = Real.exp (P * Cc / Real.log T' + ε / 4 * Real.log T') := by
            rw [Real.rpow_def_of_pos hT0]; congr 1; field_simp <;> ring
        _ ≤ Real.exp (P * Cc + ε / 4 * Real.log T') := by
            apply Real.exp_le_exp.2
            have : P * Cc / Real.log T' ≤ P * Cc := div_le_self (by positivity) hL1
            linarith
        _ = Real.exp (P * Cc) * Real.exp (ε / 4 * Real.log T') := Real.exp_add _ _
    calc ‖W.DD π π' w‖ ≤ K₀ * Q ^ y := hK
      _ ≤ Kp * Q ^ y := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0 _)
      _ ≤ Kp * (Real.exp (P * Cc) * Real.exp (ε / 4 * Real.log T')) :=
          mul_le_mul_of_nonneg_left (hQy.trans hexp) (by linarith)
      _ = Kp * Real.exp (P * Cc) * Real.exp (ε / 4 * Real.log T') := by ring
  have hUB : Real.log (2 * (Kp * Real.exp (P * Cc) * Real.exp (ε / 4 * Real.log T'))) ≤
      B₀ + ε / 4 * Real.log T' := by
    rw [show 2 * (Kp * Real.exp (P * Cc) * Real.exp (ε / 4 * Real.log T')) =
      2 * Kp * Real.exp (P * Cc) * Real.exp (ε / 4 * Real.log T') by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_exp, hB₀]
  have hlow : ∀ y : ℝ, |y| ≤ T' ^ E → 1 / Real.log T' ^ 3 * Real.exp (-(ε / 4 * Real.log T')) ≤
      ‖W.DD π π' (((2 / Real.log T' ^ 3 : ℝ) : ℂ) + (y : ℂ) * I)‖ := fun y _ =>
    low_line W π π' (Real.log T') ε (by linarith) (hbDL π π' hρ1.1 hρ2.1) (hbSum π hρ1.1) (hbSum π' hρ2.1)
      (fun x hx => (hT₂ T' hT'2 x (by rw [e10]; exact hx)).2 π hρ1.1 hρ1.2)
      (fun x hx => (hT₂ T' hT'2 x (by rw [e10]; exact hx)).2 π' hρ2.1 hρ2.2) y
  have hzero : ∀ ζ₁ ζ₂ : ℂ, -(1 / Real.log T' ^ 2) ≤ ζ₁.re → |ζ₁.im| ≤ T' ^ E + 1 →
      -(1 / Real.log T' ^ 2) ≤ ζ₂.re → |ζ₂.im| ≤ T' ^ E + 1 →
      W.DD π π' ζ₁ = 0 → W.DD π π' ζ₂ = 0 → ζ₁ = ζ₂ ∧ deriv (W.DD π π') ζ₁ ≠ 0 := by
    intro ζ₁ ζ₂ h1r h1i h2r h2i hf1 hf2
    have := hT₁ T' hT'1 π π' π' ζ₁ ζ₂ ?_ ?_ hf1 hf2
    · exact this.2
    · intro ρ hρ'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ'
      rcases hρ' with rfl | rfl | rfl
      · exact ⟨hρ1.1, hρ1.2.trans hEE2⟩
      · exact ⟨hρ2.1, hρ2.2.trans hEE2⟩
      · exact ⟨hρ2.1, hρ2.2.trans hEE2⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rw [e2]
      rcases hw with rfl | rfl
      · exact ⟨by linarith, h1r⟩
      · exact ⟨by linarith, h2r⟩
  have hpt := pointwise (W.DD π π') (Real.log T') (T' ^ E) ε θ B₀
    (Kp * Real.exp (P * Cc) * Real.exp (ε / 4 * Real.log T')) z m hε hB0 hL24 hθL hmain hzre hzim
    hfd hU hUB hlow hzero hm
  rw [hr1, hr2]
  exact hpt
