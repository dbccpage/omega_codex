import Gln.ArtinConjecture.GaloisFields.LFunctions.QuotientEstimates.SquareSumBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGaloisProofs.QuotientMeanBound

theorem ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean.qMean_holds : ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean.QMean := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean.QMean
  intro hH k k' L K _ _ _ _ hS T hk A hA
  have hAna : Ana := hH.1
  by_cases hne : Nonempty ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants
  swap
  · exact ⟨0, fun n _ Tw _ gc => absurd ⟨gc⟩ hne⟩
  obtain ⟨gc₀⟩ := hne
  obtain ⟨n₁, hL6⟩ := hAna.l6 k k' L K hS T gc₀ hk (2 * A + 1)
  obtain ⟨N₀, hA3⟩ := hAna.a3 k k' L K hS T ⟨A, 1, 1⟩
  obtain ⟨A₀, hA4⟩ := hAna.a4 k k' L K hS T hk
  obtain ⟨C4, -, hA4'⟩ := hA4 A₀ le_rfl
  have hpl : (places k).HasBoundedNormMultiplicity := hAna.pl k
  have hsum : Summable fun p : (places k).P => (nm p : ℝ) ^ (-(2 : ℝ)) :=
    ArtinGaloisProofs.A6Mono.summable_placeNorm_rpow_neg hpl 2 (by norm_num)
  have hnm : ∀ p : (places k).P, 1 ≤ nm p := fun p => by
    have := (ArtinGaloisProofs.A6Mono.bar_facts hpl p).2.2.2; omega
  have hθ : 0 < th (2 * A + 1) := by unfold th; positivity
  have hc : (⟨A, 1, 1⟩ : Consts).ϑ = th (2 * A + 1) := by simp only [Consts.ϑ, Consts.R, th]
  refine ⟨max n₁ N₀, fun n hn Tw hTw gc => ?_⟩
  have hn1 : n₁ ≤ n := le_of_max_le_left hn
  have hN0 : N₀ ≤ Tw.N := by have := le_of_max_le_right hn; omega
  obtain ⟨O, hO⟩ := hL6 n hn1
  obtain ⟨K6, hK6⟩ := hO Tw hTw 0
  obtain ⟨K41, hK41⟩ := (hAna.b41 k k' L K hS T gc hk).1 (2 * A + 1)
  have hstar := (hAna.b41 k k' L K hS T gc hk).2
  have hsr : ∀ π : (base T).Form, (base T).rank ((base T).star π) = (base T).rank π := fun π => (hstar π).2.1
  let D0 : WeightMassData T Tw := ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  have hrank : ∀ π, 1 ≤ (base T).rank π := fun π => ((hA4' 1 Tw n gc D0).rank π).1
  have hA3' := hA3 Tw n gc D0 hk hTw hN0
  have hKb : 0 ≤ max K41 0 := le_max_right _ _
  obtain ⟨K3, hK3⟩ := hA3'.2.2.2.2 (2 * ((2 * A + 1 : ℕ) : ℝ) * max K41 0)
  refine ⟨max K3 0 * Real.exp ((2 * ((2 * A + 1 : ℕ) : ℝ) * max K41 0) ^ 2 *
    (∑' p : (places k).P, (nm p : ℝ) ^ (-(2 : ℝ))) / 2), 1, ?_⟩
  intro i hT f hf m π hrk
  have hX : 1 ≤ Tw.X i.1 := by
    show 1 ≤ Tw.T i.1 ^ Tw.N
    exact one_le_pow₀ hT
  have hl : 1 ≤ Tw.X i.1 ^ A := one_le_pow₀ hX
  have hr1 : ∀ a, (base T).rank (π a) ≤ 2 * A + 1 := fun a =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hrk
  have hm : m ≤ 2 * A + 1 := by
    have h1 : ∑ _a : Fin m, 1 ≤ ∑ a, (base T).rank (π a) := Finset.sum_le_sum fun a _ => hrank (π a)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hd : ∀ a p, ‖(base T).dat (π a) p‖ ≤ max K41 0 * (nm p : ℝ) ^ (-th (2 * A + 1)) ∧
      ‖(base T).dat ((base T).star (π a)) p‖ ≤ max K41 0 * (nm p : ℝ) ^ (-th (2 * A + 1)) := by
    intro a p
    have hpos : 0 ≤ (nm p : ℝ) ^ (-th (2 * A + 1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    refine ⟨(hK41 (π a) p (hr1 a)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos), ?_⟩
    have hs : (base T).rank ((base T).star (π a)) ≤ 2 * A + 1 := by
      rw [hsr]; exact hr1 a
    exact (hK41 _ p hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
  have hreg : ∀ t : Fin m → ℝ, Reg (th (2 * A + 1)) 0
      (line (th (2 * A + 1) / 20) t, -line (th (2 * A + 1) / 20) t) := by
    intro t
    refine ⟨fun a => ?_, fun a => ?_⟩
    · simp only [line, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, sub_zero]
      rw [abs_of_pos (by positivity)]; linarith
    · simp only [Pi.neg_apply, neg_re, line, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      linarith
  refine ⟨?_, fun t => ?_⟩
  ·
    have hρ : ∑ a, (base T).rank ((base T).star (π a)) ≤ 2 * (2 * A + 1) := by
      have : ∑ a, (base T).rank ((base T).star (π a)) = ∑ a, (base T).rank (π a) :=
        Finset.sum_congr rfl fun a _ => hsr (π a)
      omega
    obtain ⟨g, hg, -⟩ := hK6 i (Tw.X i.1 ^ A) hl f hf m m π (fun a => (base T).star (π a)) hrk hρ
    have hφ : Continuous fun t : Fin m → ℝ =>
        (line (th (2 * A + 1) / 20) t, -line (th (2 * A + 1) / 20) t) := by
      have h1 : Continuous fun t : Fin m → ℝ => line (th (2 * A + 1) / 20) t :=
        continuous_pi fun a => by unfold line; fun_prop
      exact h1.prodMk h1.neg
    have hcont := hg.1.continuousOn.comp_continuous hφ (fun t => ⟨0, le_rfl, hreg t⟩)
    refine hcont.congr fun t => ?_
    show g _ = _
    rw [hg.2 _ (hreg t), J_ofFn _ π (line _ t)]
    rfl
  ·
    obtain ⟨-, hK3i⟩ := hK3 i
    obtain ⟨-, hbd⟩ := hK3i (Tw.X i.1 ^ A) hl f hf
    have hJ := J_ball (W0 T Tw n gc) π t (th (2 * A + 1)) (th (2 * A + 1) / 20) (max K41 0)
      (by positivity) (by linarith) hnm hd
    have hM0 : 0 ≤ 2 * ((2 * A + 1 : ℕ) : ℝ) * max K41 0 := by positivity
    have hball : ∀ p, ‖(W0 T Tw n gc).J (List.ofFn fun a => (π a, line (th (2 * A + 1) / 20) t a)) p‖ ≤
        (2 * ((2 * A + 1 : ℕ) : ℝ) * max K41 0) * (nm p : ℝ) ^ (-th (2 * A + 1) / 2) := by
      intro p
      refine (hJ p).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      refine mul_le_mul_of_nonneg_right ?_ hKb
      have : (m : ℝ) ≤ ((2 * A + 1 : ℕ) : ℝ) := by exact_mod_cast hm
      linarith
    have hns := summable_norm_sq_and_normSq_le _ _ (th (2 * A + 1)) hM0 hθ.le hsum hnm hball
    have hball' : ∀ p, ‖(W0 T Tw n gc).J (List.ofFn fun a => (π a, line (th (2 * A + 1) / 20) t a)) p‖ ≤
        (2 * ((2 * A + 1 : ℕ) : ℝ) * max K41 0) * (nm p : ℝ) ^ (-(⟨A, 1, 1⟩ : Consts).ϑ / 2) := by
      rw [hc]; exact hball
    have hb := hbd _ hball' 1 zero_le_one hns.1
    have hn2 : 0 ≤ (W0 T Tw n gc).integralLpNorm 2 f :=
      Real.rpow_nonneg (integral_nonneg fun g => by positivity) _
    have hXle : (Tw.X i.1 ^ A) ^ (1 : ℝ) ≤ Tw.X i.1 ^ (2 * A : ℝ) := by
      rw [Real.rpow_one, show (2 * A : ℝ) = ((2 * A : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact pow_le_pow_right₀ hX (by omega)
    have hexp : Real.exp (nsq (sh ((W0 T Tw n gc).J
        (List.ofFn fun a => (π a, line (th (2 * A + 1) / 20) t a))) ((1 : ℝ) : ℂ)) / 2) ≤
        Real.exp ((2 * ((2 * A + 1 : ℕ) : ℝ) * max K41 0) ^ 2 *
          (∑' p : (places k).P, (nm p : ℝ) ^ (-(2 : ℝ))) / 2) :=
      Real.exp_le_exp.mpr (by gcongr; exact hns.2)
    have e1 : K3 * (W0 T Tw n gc).integralLpNorm 2 f ≤ max K3 0 * (W0 T Tw n gc).integralLpNorm 2 f :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hn2
    have e2 := mul_le_mul e1 hXle (by positivity) (mul_nonneg (le_max_right _ _) hn2)
    have e3 := mul_le_mul e2 hexp (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (le_max_right _ _) hn2) (by positivity))
    refine hb.trans (e3.trans (le_of_eq ?_))
    ring
