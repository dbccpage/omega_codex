import Gln.ArtinConjecture.GaloisFields.Parts.Part07
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.Fz

theorem analyticOnNhd_asai_continuation {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (c : ℤˣ) (π : (ArtinGalois.PW.base T).Form) (h : ∃ g, ArtinGalois.AsaiFamilyMasses.IsAs (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) c π g) :
    AnalyticOnNhd ℂ (ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) c π)
      {u | -1 / (((ArtinGalois.PW.base T).rank π : ℝ) ^ 2 + 1) < u.re} := by
  have e : ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) c π = h.choose := by
    unfold ArtinGalois.AsaiFamilyMasses.AsC; rw [dif_pos h]
  rw [e]
  exact h.choose_spec.1


theorem div_bd (v s : ℂ) (Ka Q : ℝ) (hQ : 0 ≤ Q) (h0 : 0 < s.re) (h1 : s.re ≤ 1)
    (hv : ‖v‖ ≤ |Ka| * (1 + 2 * ‖s‖) * Q) : ‖v / s‖ ≤ |Ka| * (3 / s.re) * Q := by
  have hn : s.re ≤ ‖s‖ := Complex.re_le_norm s
  have hsp : 0 < ‖s‖ := by linarith
  rw [norm_div, div_le_iff₀ hsp]
  have h2 : 1 + 2 * ‖s‖ ≤ 3 / s.re * ‖s‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h0]; nlinarith
  have hK : 0 ≤ |Ka| * Q := mul_nonneg (abs_nonneg _) hQ
  calc ‖v‖ ≤ |Ka| * (1 + 2 * ‖s‖) * Q := hv
    _ = (|Ka| * Q) * (1 + 2 * ‖s‖) := by ring
    _ ≤ (|Ka| * Q) * (3 / s.re * ‖s‖) := mul_le_mul_of_nonneg_left h2 hK
    _ = _ := by ring

theorem base_bd (H cd : ℝ) (s : ℂ) (hH : 1 ≤ H) (hc1 : 1 ≤ cd) (hc : cd ≤ 3 * H)
    (h1 : s.re ≤ 1) (h0 : 0 ≤ s.re) (hi : |s.im| ≤ 3 * H) :
    1 ≤ cd * (1 + ‖(2 : ℂ) * s‖) ∧ cd * (1 + ‖(2 : ℂ) * s‖) ≤ 27 * H ^ 2 := by
  have hs : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
  have hre : |s.re| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have h2 : ‖(2 : ℂ) * s‖ = 2 * ‖s‖ := by rw [norm_mul]; simp
  rw [h2]
  have hn : 0 ≤ ‖s‖ := norm_nonneg _
  constructor
  · nlinarith
  · have : 1 + 2 * ‖s‖ ≤ 9 * H := by linarith
    nlinarith

theorem q_bd (B p p' U : ℝ) (hB : 1 ≤ B) (hBU : B ≤ U) (hp : p ≤ p') (hp' : 0 ≤ p') : B ^ p ≤ U ^ p' :=
  (Real.rpow_le_rpow_of_exponent_le hB hp).trans (Real.rpow_le_rpow (by linarith) hBU hp')


theorem u_bd (t C₁ C CA ε x : ℝ) (ht : 1 ≤ t) (hC₁ : 0 < C₁) (hC : 4 * C₁ * |CA| ≤ C) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hε : 0 < ε) :
    (27 * (t ^ C₁) ^ 2) ^ (ε / (4 * C₁)) * (27 * (t ^ C₁) ^ 2) ^ (2 * |CA| * x + ε / (4 * C₁)) ≤
      (27 : ℝ) ^ (2 * |CA| + 2 * (ε / (4 * C₁))) * t ^ (C * x) * t ^ ε := by
  have t0 : 0 < t := by linarith
  have hU : 27 * (t ^ C₁) ^ 2 = 27 * t ^ (2 * C₁) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul t0.le]; ring_nf
  rw [hU, ← Real.rpow_add (by positivity), Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul t0.le]
  have hca := abs_nonneg CA
  have h1 : (27 : ℝ) ^ (ε / (4 * C₁) + (2 * |CA| * x + ε / (4 * C₁))) ≤ 27 ^ (2 * |CA| + 2 * (ε / (4 * C₁))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h2 : t ^ (2 * C₁ * (ε / (4 * C₁) + (2 * |CA| * x + ε / (4 * C₁)))) ≤ t ^ (C * x) * t ^ ε := by
    rw [← Real.rpow_add t0]
    apply Real.rpow_le_rpow_of_exponent_le ht
    have : 2 * C₁ * (ε / (4 * C₁) + (2 * |CA| * x + ε / (4 * C₁))) = 4 * C₁ * |CA| * x + ε := by
      field_simp; ring
    rw [this]; nlinarith
  calc _ ≤ (27 : ℝ) ^ (2 * |CA| + 2 * (ε / (4 * C₁))) * (t ^ (C * x) * t ^ ε) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

theorem x_bd (t : ℝ) (ht : 0 < t) (N r : ℕ) (x v : ℝ) (hx : 0 ≤ x) :
    max (t ^ r) v ^ (-((N : ℝ) * x)) ≤ (t ^ N) ^ (-(r : ℝ) * x) := by
  calc max (t ^ r) v ^ (-((N : ℝ) * x)) ≤ (t ^ r) ^ (-((N : ℝ) * x)) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos ht r) (le_max_left _ _) (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg N) hx))
    _ = (t ^ N) ^ (-(r : ℝ) * x) := by
      rw [← Real.rpow_natCast t r, ← Real.rpow_natCast t N, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
      ring_nf

theorem th_le (R r : ℕ) (h : r ≤ R) : (1 : ℝ) / ((R : ℝ) ^ 2 + 1) ≤ 1 / ((r : ℝ) ^ 2 + 1) := by
  apply one_div_le_one_div_of_le (by positivity)
  have : (r : ℝ) ≤ R := by exact_mod_cast h
  have : (0 : ℝ) ≤ r := by positivity
  nlinarith

set_option maxHeartbeats 800000 in
theorem pW : PW := by
  intro hH k k' L K _ _ _ _ hS T hb A hA1 C₁ hC₁
  obtain ⟨hA, hP⟩ := hH
  let gc₀ : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants := ⟨0, 0, fun _ => 0, ∅, 0, 0⟩
  obtain ⟨⟨CA, hCA⟩, -⟩ := hP (2 * A + 1) (2 * A + 1) le_rfl k k' L K hS T gc₀ hb
  refine ⟨max 1 (4 * C₁ * |CA|), le_max_left _ _, fun C hC => ⟨2 * A + 3, fun n hn Tw gc m hN => ?_⟩⟩
  have hRN : 2 * A + 1 < Tw.N := by omega
  have hth : (⟨A, C₁, C⟩ : Consts).ϑ = ArtinGalois.AsaiFamilyMasses.th (2 * A + 1) := by
    simp only [Consts.ϑ, Consts.R, ArtinGalois.AsaiFamilyMasses.th]
  have hy : 2 * (⟨A, C₁, C⟩ : Consts).y = ArtinGalois.AsaiFamilyMasses.th (2 * A + 1) / 10 := by
    simp only [Consts.y]; rw [hth]; ring
  have hthp : 0 < ArtinGalois.AsaiFamilyMasses.th (2 * A + 1) := by unfold ArtinGalois.AsaiFamilyMasses.th; positivity
  have hb41 := (hA.b41 k k' L K hS T gc hb).2
  refine ⟨?_, ?_, ?_⟩
  · intro i π hr
    show AnalyticOnNhd ℂ (fun s => ArtinGalois.AsaiFamilyMasses.eps Tw i π s * ArtinGalois.AsaiFamilyMasses.gam Tw π s *
      (ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) 1 (ArtinGalois.PW.conjugateDualForm π) (-s) / (-s)) *
      (ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) (-1) π s / s) / ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).Res π : ℂ)) _
    have hr' : (ArtinGalois.PW.base T).rank π < Tw.N := lt_of_le_of_lt hr hRN
    obtain ⟨K₁, -, heps⟩ := (hA.functionalEquation₃ k k' L K hS T gc hb Tw n π hN hr').2 0
    obtain ⟨A', K₂, J, descentField2⟩ := (hA.epsG k k' L K hS T gc hb (2 * A + 1) Tw hRN 0).2
    have hg := ((descentField2 π hr).1).analyticOnNhd (isOpen_lt Complex.continuous_re continuous_const)
    have ha1 := analyticOnNhd_asai_continuation T Tw n gc (-1) π (hA.as k k' L K hS T gc hb Tw n (-1) π).1
    have ha2 := analyticOnNhd_asai_continuation T Tw n gc 1 (ArtinGalois.PW.conjugateDualForm π) (hA.as k k' L K hS T gc hb Tw n 1 (ArtinGalois.PW.conjugateDualForm π)).1
    rw [(hb41 π).2.1] at ha2
    have hrR := th_le (2 * A + 1) _ hr
    intro s hs
    obtain ⟨hs0, hs1⟩ := hs
    rw [hy] at hs1
    have hne : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
    have hrk : (0 : ℝ) < 1 / (((ArtinGalois.PW.base T).rank π : ℝ) ^ 2 + 1) := by positivity
    have hthd : ArtinGalois.AsaiFamilyMasses.th (2 * A + 1) = 1 / (((2 * A + 1 : ℕ) : ℝ) ^ 2 + 1) := rfl
    refine AnalyticAt.div_const (AnalyticAt.mul (AnalyticAt.mul (AnalyticAt.mul ((heps i).1.analyticAt s)
      (hg s ?_)) (AnalyticAt.div ((ha2 (-s) ?_).comp analyticAt_id.neg) analyticAt_id.neg ?_))
      (AnalyticAt.div (ha1 s ?_) analyticAt_id ?_))
    · show s.re < ArtinGalois.AsaiFamilyMasses.th (2 * A + 1); linarith
    · show -1 / (((ArtinGalois.PW.base T).rank π : ℝ) ^ 2 + 1) < (-s).re
      rw [Complex.neg_re, neg_div]; rw [hthd] at hs1; linarith
    · simpa using hne
    · show -1 / (((ArtinGalois.PW.base T).rank π : ℝ) ^ 2 + 1) < s.re
      rw [neg_div]; linarith
    · exact hne
  · intro ε hε
    obtain ⟨κ, -, hwt⟩ := hA.wt k k' L K hS T gc hb (2 * A + 1)
    obtain ⟨K₁, hK₁⟩ := (hwt Tw n hN hRN).1
    have hC₁0 : 0 < C₁ := by linarith
    have he : 0 < ε / (4 * C₁) := by positivity
    obtain ⟨Ka, hKa⟩ := hCA Tw n (ε / (4 * C₁)) he
    obtain ⟨A₀, hA4⟩ := hA.a4 k k' L K hS T hb
    obtain ⟨C4, -, h4⟩ := hA4 A₀ le_rfl
    have hA4' := h4 1 Tw n gc (Dom T Tw n gc m)
    refine ⟨|K₁| * 9 * |Ka| ^ 2 * (27 : ℝ) ^ (2 * |CA| + 2 * (ε / (4 * C₁))) + 1, 1, by positivity,
      fun i hi π hr hc s h0 h1 him => ?_⟩
    have ht1 : 1 ≤ Tw.T i.1 := hi
    have ht0 : 0 < Tw.T i.1 := by linarith
    have hH1 : 1 ≤ Tw.T i.1 ^ C₁ := Real.one_le_rpow ht1 hC₁0.le
    have hcd1 : 1 ≤ (ArtinGalois.PW.base T).cond π := (hA4'.rank π).2
    rw [hy] at h1
    have hthd : ArtinGalois.AsaiFamilyMasses.th (2 * A + 1) = 1 / (((2 * A + 1 : ℕ) : ℝ) ^ 2 + 1) := rfl
    have hth1 : ArtinGalois.AsaiFamilyMasses.th (2 * A + 1) ≤ 1 := by rw [hthd]; exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hre1 : s.re ≤ 1 := by linarith
    have hrR := th_le (2 * A + 1) _ hr
    have hc' : (ArtinGalois.PW.base T).cond π ≤ 3 * Tw.T i.1 ^ C₁ := hc
    have him' : |s.im| ≤ 3 * Tw.T i.1 ^ C₁ := him
    obtain ⟨hB1, hBU⟩ := base_bd (Tw.T i.1 ^ C₁) _ s hH1 hcd1 hc' hre1 h0.le him'
    have hr0 : (0 : ℝ) ≤ 1 / (((2 * A + 1 : ℕ) : ℝ) ^ 2 + 1) := by positivity
    have h2re : ((2 : ℂ) * s).re = 2 * s.re := by simp
    have hvb : ‖ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) (-1) π s‖ ≤ |Ka| * (1 + 2 * ‖s‖) *
        ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (ε / (4 * C₁)) := by
      have h := hKa (-1) π hr ((2 : ℂ) * s) (by rw [h2re, neg_div]; linarith) (by rw [h2re]; linarith)
      have e2 : (2 : ℂ) * s / 2 = s := by ring
      have em : max (-((2 : ℂ) * s).re) 0 = 0 := max_eq_right (by simp; linarith)
      rw [e2, em, mul_zero, zero_add] at h
      have hz : ‖(2 : ℂ) * s + 1‖ ≤ 1 + 2 * ‖s‖ := by
        calc _ ≤ ‖(2 : ℂ) * s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul]; simp; ring
      have hQ : 0 ≤ ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (ε / (4 * C₁)) :=
        Real.rpow_nonneg (by linarith) _
      calc _ ≤ Ka * ‖(2 : ℂ) * s + 1‖ * ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (ε / (4 * C₁)) := h
        _ ≤ |Ka| * (1 + 2 * ‖s‖) * ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (ε / (4 * C₁)) :=
          mul_le_mul (mul_le_mul (le_abs_self Ka) hz (norm_nonneg _) (abs_nonneg _)) le_rfl hQ (by positivity)
    have hsr := hb41 π
    have hrs : (ArtinGalois.PW.base T).rank (ArtinGalois.PW.conjugateDualForm π) ≤ 2 * A + 1 := by rw [hsr.2.1]; exact hr
    have hvc : ‖ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) 1 (ArtinGalois.PW.conjugateDualForm π) (-s)‖ ≤ |Ka| * (1 + 2 * ‖s‖) *
        ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (CA * (2 * s.re) + ε / (4 * C₁)) := by
      have h := hKa 1 (ArtinGalois.PW.conjugateDualForm π) hrs (-((2 : ℂ) * s))
        (by rw [Complex.neg_re, h2re, neg_div]; rw [hthd] at h1; linarith) (by rw [Complex.neg_re, h2re]; linarith)
      have e2 : -((2 : ℂ) * s) / 2 = -s := by ring
      have em : max (-(-((2 : ℂ) * s)).re) 0 = 2 * s.re := by
        rw [Complex.neg_re, neg_neg, h2re]; exact max_eq_left (by linarith)
      have hn2 : ‖-((2 : ℂ) * s)‖ = ‖(2 : ℂ) * s‖ := norm_neg _
      rw [e2, em, hsr.2.2.1, hn2] at h
      have hz : ‖-((2 : ℂ) * s) + 1‖ ≤ 1 + 2 * ‖s‖ := by
        calc _ ≤ ‖-((2 : ℂ) * s)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = _ := by rw [norm_neg, norm_mul]; simp; ring
      have hQ : 0 ≤ ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (CA * (2 * s.re) + ε / (4 * C₁)) :=
        Real.rpow_nonneg (by linarith) _
      calc _ ≤ Ka * ‖-((2 : ℂ) * s) + 1‖ *
            ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (CA * (2 * s.re) + ε / (4 * C₁)) := h
        _ ≤ _ := mul_le_mul (mul_le_mul (le_abs_self Ka) hz (norm_nonneg _) (abs_nonneg _)) le_rfl hQ
          (by positivity)
    have hdb := div_bd _ s Ka _ (Real.rpow_nonneg (by linarith) _) h0 hre1 hvb
    have hdc0 := div_bd _ s Ka _ (Real.rpow_nonneg (by linarith) _) h0 hre1 hvc
    have hdc : ‖ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) 1 (ArtinGalois.PW.conjugateDualForm π) (-s) / (-s)‖ ≤
        |Ka| * (3 / s.re) * ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (CA * (2 * s.re) + ε / (4 * C₁)) := by
      rw [norm_div, norm_neg, ← norm_div]; exact hdc0
    have hea := hK₁ i π s hr h0.le h1
    have hXp := x_bd (Tw.T i.1) ht0 Tw.N ((ArtinGalois.PW.base T).rank π) s.re
      (((ArtinGalois.PW.base T).cond π * (1 + ‖s‖)) ^ κ) h0.le
    rw [hN] at hXp
    have hXp0 : 0 ≤ (Tw.T i.1 ^ (2 * n + 1)) ^ (-((ArtinGalois.PW.base T).rank π : ℝ) * s.re) := by positivity
    have hea' : ‖ArtinGalois.AsaiFamilyMasses.eps Tw i π s * ArtinGalois.AsaiFamilyMasses.gam Tw π s‖ ≤
        |K₁| * (Tw.T i.1 ^ (2 * n + 1)) ^ (-((ArtinGalois.PW.base T).rank π : ℝ) * s.re) := by
      rw [hN] at hea
      refine le_trans hea ?_
      have hM0 : 0 ≤ max (Tw.T i.1 ^ (ArtinGalois.PW.base T).rank π) (((ArtinGalois.PW.base T).cond π * (1 + ‖s‖)) ^ κ) ^
          (-(((2 * n + 1 : ℕ) : ℝ) * s.re)) := Real.rpow_nonneg (le_trans (by positivity) (le_max_left _ _)) _
      exact mul_le_mul (le_abs_self K₁) hXp hM0 (abs_nonneg _)
    have hca := abs_nonneg CA
    have hQb := q_bd _ _ _ _ hB1 hBU (le_refl (ε / (4 * C₁))) he.le
    have hQc := q_bd _ (CA * (2 * s.re) + ε / (4 * C₁)) (2 * |CA| * s.re + ε / (4 * C₁)) _ hB1 hBU
      (by nlinarith [le_abs_self CA]) (by positivity)
    have hu := u_bd (Tw.T i.1) C₁ C CA ε s.re ht1 hC₁0 (le_trans (le_max_right _ _) hC) h0.le hre1 hε
    have hRes : 0 ≤ (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).Res π := norm_nonneg _
    show ‖ArtinGalois.AsaiFamilyMasses.eps Tw i π s * ArtinGalois.AsaiFamilyMasses.gam Tw π s *
      (ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) 1 (ArtinGalois.PW.conjugateDualForm π) (-s) / (-s)) *
      (ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) (-1) π s / s) / ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).Res π : ℂ)‖ ≤
      (|K₁| * 9 * |Ka| ^ 2 * (27 : ℝ) ^ (2 * |CA| + 2 * (ε / (4 * C₁))) + 1) * Tw.T i.1 ^ ε *
        Tw.T i.1 ^ (C * s.re) * (Tw.T i.1 ^ (2 * n + 1)) ^ (-((ArtinGalois.PW.base T).rank π : ℝ) * s.re) /
        ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).Res π * s.re ^ 2)
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hRes,
      mul_comm ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).Res π), ← div_div]
    apply div_le_div_of_nonneg_right _ hRes
    have hQb0 : 0 ≤ ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (ε / (4 * C₁)) :=
      Real.rpow_nonneg (by linarith) _
    have hQc0 : 0 ≤ ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (CA * (2 * s.re) + ε / (4 * C₁)) :=
      Real.rpow_nonneg (by linarith) _
    have hQQ := mul_le_mul hQb hQc hQc0 (by positivity)
    have hre0 : 0 < s.re ^ 2 := by positivity
    have hta : 0 ≤ Tw.T i.1 ^ ε := by positivity
    have htb : 0 ≤ Tw.T i.1 ^ (C * s.re) := by positivity
    calc _ ≤ (|K₁| * (Tw.T i.1 ^ (2 * n + 1)) ^ (-((ArtinGalois.PW.base T).rank π : ℝ) * s.re)) *
          (|Ka| * (3 / s.re) * ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (CA * (2 * s.re) + ε / (4 * C₁))) *
          (|Ka| * (3 / s.re) * ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (ε / (4 * C₁))) :=
        mul_le_mul (mul_le_mul hea' hdc (norm_nonneg _) (by positivity)) hdb (norm_nonneg _) (by positivity)
      _ = (|K₁| * 9 * |Ka| ^ 2) * (((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (ε / (4 * C₁)) *
            ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * s‖)) ^ (CA * (2 * s.re) + ε / (4 * C₁))) *
            (Tw.T i.1 ^ (2 * n + 1)) ^ (-((ArtinGalois.PW.base T).rank π : ℝ) * s.re) / s.re ^ 2 := by
        field_simp; ring
      _ ≤ (|K₁| * 9 * |Ka| ^ 2) * ((27 : ℝ) ^ (2 * |CA| + 2 * (ε / (4 * C₁))) * Tw.T i.1 ^ (C * s.re) *
            Tw.T i.1 ^ ε) * (Tw.T i.1 ^ (2 * n + 1)) ^ (-((ArtinGalois.PW.base T).rank π : ℝ) * s.re) / s.re ^ 2 := by
        apply div_le_div_of_nonneg_right _ hre0.le
        apply mul_le_mul_of_nonneg_right _ hXp0
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans hQQ hu
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hre0.le
        have key : ∀ a b c d e : ℝ, 0 ≤ d * e * c → a * (b * e * d) * c ≤ (a * b + 1) * d * e * c := by
          intro a b c d e h; nlinarith [h]
        exact key _ _ _ _ _ (mul_nonneg (mul_nonneg hta htb) hXp0)
  · intro i π s hr h0 h1
    obtain ⟨κ, -, hwt⟩ := hA.wt k k' L K hS T gc hb (2 * A + 1)
    exact (hwt Tw n hN hRN).2 i π s hr h0 (by rw [← hy]; exact h1)
end ArtinGaloisProofs.a12_fin5z
