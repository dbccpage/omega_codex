import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSum.BoundSum
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SliceSumConvergence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.Sv

theorem term_bound (Cd B Cθ Cs Lvr Xq Q M O₁ O₂ Oθ Of R : ℝ) (hB : 0 ≤ B) (hLv : 1 ≤ Lvr) (hX : 1 ≤ Xq)
    (hQ : 0 < Q) (hOθ : 0 ≤ Oθ) (hOf : Of ≤ Oθ) (hR1 : 1 ≤ R) (hR : R ≤ Cs * (Lvr * Xq) ^ O₁) :
    |Cd| * B * (Lvr * Xq) ^ |O₂| * Q ^ (-M) * (Cθ * R ^ Of) ≤
      (|Cd| * B * |Cθ| * |Cs| ^ Oθ * Lvr ^ (|O₂| + |O₁| * Oθ)) * Xq ^ (|O₂| + |O₁| * Oθ) * Q ^ (-M) := by
  have hX1 : 1 ≤ Lvr * Xq := one_le_mul_of_one_le_of_one_le hLv hX
  have hX0 : 0 ≤ Lvr * Xq := by linarith
  have hR2 : R ≤ |Cs| * (Lvr * Xq) ^ |O₁| := hR.trans (mul_le_mul (le_abs_self _)
    (Real.rpow_le_rpow_of_exponent_le hX1 (le_abs_self _)) (Real.rpow_nonneg hX0 _) (abs_nonneg _))
  have hR3 : R ^ Of ≤ |Cs| ^ Oθ * (Lvr * Xq) ^ (|O₁| * Oθ) := by
    calc R ^ Of ≤ R ^ Oθ := Real.rpow_le_rpow_of_exponent_le hR1 hOf
      _ ≤ (|Cs| * (Lvr * Xq) ^ |O₁|) ^ Oθ := Real.rpow_le_rpow (by linarith) hR2 hOθ
      _ = |Cs| ^ Oθ * (Lvr * Xq) ^ (|O₁| * Oθ) := by
          rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hX0 _), ← Real.rpow_mul hX0]
  have hC : Cθ * R ^ Of ≤ |Cθ| * (|Cs| ^ Oθ * (Lvr * Xq) ^ (|O₁| * Oθ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)).trans
      (mul_le_mul_of_nonneg_left hR3 (abs_nonneg _))
  have h0 : 0 ≤ |Cd| * B * (Lvr * Xq) ^ |O₂| * Q ^ (-M) :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hB) (Real.rpow_nonneg hX0 _)) (Real.rpow_nonneg hQ.le _)
  calc |Cd| * B * (Lvr * Xq) ^ |O₂| * Q ^ (-M) * (Cθ * R ^ Of)
      ≤ |Cd| * B * (Lvr * Xq) ^ |O₂| * Q ^ (-M) * (|Cθ| * (|Cs| ^ Oθ * (Lvr * Xq) ^ (|O₁| * Oθ))) :=
        mul_le_mul_of_nonneg_left hC h0
    _ = |Cd| * B * |Cθ| * |Cs| ^ Oθ * ((Lvr * Xq) ^ |O₂| * (Lvr * Xq) ^ (|O₁| * Oθ)) * Q ^ (-M) := by ring
    _ = _ := by
        rw [← Real.rpow_add (by linarith), Real.mul_rpow (by linarith) (by linarith)]
        ring

theorem Q_pos {k : Fld} [NumberField k] [IsCMField k] (t : ValuationSlice k) : 0 < t.Q := by
  unfold ValuationSlice.Q Finsupp.prod
  exact Finset.prod_pos fun v _ => zpow_pos (zero_lt_one.trans (q_gt v.1)) _
end ArtinGaloisProofs.SliceSumConvergence

open NumberField MeasureTheory ArtinGaloisProofs.SliceSumConvergence
open scoped Classical ENNReal NNReal
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.Sv in
theorem ArtinGalois.AutomorphicHeckeAnalysis.Sv.sliceSum_convergence_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceSumOfContinuity := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceSumOfContinuity ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceSumOfUniformMajorant ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceSumOfSupportDecay ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.XSlSum ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlSum
  intro hCont hThU hAR hSup hDec hCnt hMin hU hCS k _ _ g n j hB
  have hth : ∀ r : ℕ, ∃ K₀ O : ℝ, 1 ≤ r → ∀ K ≥ K₀, ∃ C : ℝ, ∀ R : ℕ, 0 < R →
      ∫⁻ u in (g.Z r).DU, SliceThetaMajorant (g.Z r) K R u.1 ∂(g.Z r).μU ≤ ENNReal.ofReal (C * (R : ℝ) ^ O) := by
    intro r
    by_cases hr : 1 ≤ r
    · obtain ⟨K₀, O, h⟩ := hThU hU k r (g.Z r) hr
      exact ⟨K₀, O, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hr⟩
  choose K₀f Of hthf using hth
  set Kc : ℝ := ∑ r ∈ Finset.range (n + 1), |K₀f r| with hKc
  set Oθ : ℝ := ∑ r ∈ Finset.range (n + 1), |Of r| with hOθ
  have hmem : ∀ r ∈ Finset.Icc 1 n, r ∈ Finset.range (n + 1) := fun r hr => by
    rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
  have hKr : ∀ r ∈ Finset.Icc 1 n, K₀f r ≤ Kc := fun r hr => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun r => |K₀f r|) (fun i _ => abs_nonneg _) (hmem r hr))
  have hOr : ∀ r ∈ Finset.Icc 1 n, Of r ≤ Oθ := fun r hr => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun r => |Of r|) (fun i _ => abs_nonneg _) (hmem r hr))
  have hOθ0 : 0 ≤ Oθ := Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨O₁, M₁s, hSup1⟩ := hSup k g n hB
  obtain ⟨O₂, M₁d, hDec1⟩ := hDec k g n hB Kc
  obtain ⟨O₃, M₁c, hCnt1⟩ := hCnt k g n j hB
  obtain ⟨Ot, M₁t, hCont1⟩ := hCont k g n hB
  set P : ℝ := |O₂| + |O₁| * Oθ with hP
  refine ⟨max (max M₁s M₁d) (max (max M₁c M₁t) (P + |O₃| + 1)), fun M₀ hM₀ => ?_⟩
  have hM₀s : M₀ ≥ M₁s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM₀
  have hM₀d : M₀ ≥ M₁d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM₀
  have hM₀c : M₀ ≥ M₁c := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hM₀
  have hM₀t : M₀ ≥ M₁t := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hM₀
  have hM₀P : M₀ ≥ P + |O₃| + 1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM₀
  obtain ⟨κs, hSup2⟩ := hSup1 M₀ hM₀s
  obtain ⟨κd, hDec2⟩ := hDec1 M₀ hM₀d
  obtain ⟨κc, hGroupFrobeniusPointCount⟩ := hCnt1 M₀ hM₀c
  obtain ⟨κt, hCont2⟩ := hCont1 M₀ hM₀t
  refine ⟨max (max κs κd) (max κc κt), fun κ hκ l Φa hΦa M hM1 hM2 Φf B Lv y hB1 hdep hS r hr => ?_⟩
  have hP0 : 0 ≤ P := add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hOθ0)
  have hM0 : (0 : ℝ) ≤ M := by linarith [abs_nonneg O₃]
  obtain ⟨Cs, hSup3⟩ := hSup2 κ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hκ) l Φa hΦa M hM1 hM2
  obtain ⟨Cd, hDec3⟩ := hDec2 κ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hκ) l Φa hΦa M hM1 hM2 0
    (by exact_mod_cast hM0)
  obtain ⟨Cc, hCnt3⟩ := hGroupFrobeniusPointCount κ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ) l Φa hΦa M hM1 hM2
  obtain ⟨Ct, hIsCompletedContinuation⟩ := hCont2 κ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ) l Φa hΦa M hM1 hM2
  have hsupR := hSup3 Φf B Lv y hB1 hdep hS r hr
  have hdecR := hDec3 Φf B Lv y hB1 hdep hS r hr
  have hcntR := hCnt3 Φf B Lv y hB1 hdep hS r hr
  have hcontR := hIsCompletedContinuation Φf B Lv y hB1 hdep hS r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
  obtain ⟨Cθ, hθ⟩ := hthf r hr1 Kc (hKr r hr)
  have hLv : (1 : ℝ) ≤ Lv := by exact_mod_cast hS.pos
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hR : ∀ t : ValuationSlice k, ∃ R : ℕ, 0 < R ∧ (slice g _ r (Φa * Φf) M t ≠ 0 →
      (R : ℝ) ≤ Cs * (Lv * max 1 t.Q) ^ O₁ ∧ ∀ a, slice g _ r (Φa * Φf) M t a ≠ 0 → a ∈ SliceBoundedDenominatorSet R) := fun t => by
    by_cases h : slice g _ r (Φa * Φf) M t ≠ 0
    · obtain ⟨R, h1, h2, h3⟩ := hsupR t h
      exact ⟨R, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose Rf hRpos hRf using hR
  set A : ValuationSlice k → ℝ := fun t => if slice g _ r (Φa * Φf) M t ≠ 0 then
    |Cd| * B * (Lv * max 1 t.Q) ^ |O₂| * t.Q ^ (-M) else 0 with hA
  have hpt : ∀ t x, slice g _ r (Φa * Φf) M t x ≠ 0 → x ∈ SliceBoundedDenominatorSet (Rf t) ∧
      ‖slice g _ r (Φa * Φf) M t x‖ ≤ A t * SliceArchWeight Kc x := by
    intro t x hx
    have hne : slice g _ r (Φa * Φf) M t ≠ 0 := fun h => hx (by rw [h]; rfl)
    refine ⟨(hRf t hne).2 x hx, ?_⟩
    have hb := hdecR t hne [] (by simp) x
    have hX1 : (1 : ℝ) ≤ Lv * max 1 t.Q := one_le_mul_of_one_le_of_one_le hLv (le_max_left _ _)
    have hW := W_nonneg Kc x
    have hQ0 := Q_pos t
    simp only [hA, if_pos hne]
    calc ‖slice g _ r (Φa * Φf) M t x‖ ≤ Cd * B * (Lv * max 1 t.Q) ^ O₂ * t.Q ^ (-M) * SliceArchWeight Kc x := hb
      _ = Cd * (B * (Lv * max 1 t.Q) ^ O₂ * t.Q ^ (-M) * SliceArchWeight Kc x) := by ring
      _ ≤ |Cd| * (B * (Lv * max 1 t.Q) ^ O₂ * t.Q ^ (-M) * SliceArchWeight Kc x) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (mul_nonneg (mul_nonneg hB0
            (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hQ0.le _)) hW)
      _ ≤ |Cd| * (B * (Lv * max 1 t.Q) ^ |O₂| * t.Q ^ (-M) * SliceArchWeight Kc x) := by
          gcongr
          all_goals first | exact le_abs_self _ | exact hX1 | exact hW | exact hB0
      _ = |Cd| * B * (Lv * max 1 t.Q) ^ |O₂| * t.Q ^ (-M) * SliceArchWeight Kc x := by ring
  have hsum : ∑' t, ENNReal.ofReal (A t) * ENNReal.ofReal (Cθ * (Rf t : ℝ) ^ Of r) ≠ ⊤ := by
    refine sum_slices {t | slice g _ r (Φa * Φf) M t ≠ 0} (fun t => t.Q) Q_pos _
      (|Cd| * B * |Cθ| * |Cs| ^ Oθ * (Lv : ℝ) ^ P) (|Cc| * (Lv : ℝ) ^ |O₃|) P |O₃| M
      (by positivity) (abs_nonneg _) (by linarith) ?_ ?_ ?_
    · intro t ht
      simp only [Set.mem_setOf_eq, not_not] at ht
      simp only [hA, ht, ne_eq, not_true_eq_false, if_false, ENNReal.ofReal_zero, zero_mul]
    · intro t ht
      have ht' : slice g _ r (Φa * Φf) M t ≠ 0 := ht
      have hQ0 := Q_pos t
      have hA0 : 0 ≤ A t := by
        simp only [hA, if_pos ht']
        exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hB0) (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg hQ0.le _)
      rw [← ENNReal.ofReal_mul hA0]
      apply ENNReal.ofReal_le_ofReal
      simp only [hA, if_pos ht']
      exact term_bound Cd B Cθ Cs Lv (max 1 t.Q) t.Q M O₁ O₂ Oθ (Of r) (Rf t) hB0 hLv (le_max_left _ _) hQ0
        hOθ0 (hOr r hr) (by exact_mod_cast hRpos t) ((hRf t ht').1)
    · intro x hx
      obtain ⟨h1, h2⟩ := hcntR x hx
      refine ⟨h1, h2.trans ?_⟩
      have hLx : (1 : ℝ) ≤ Lv * x := one_le_mul_of_one_le_of_one_le hLv hx
      calc Cc * (Lv * x) ^ O₃ ≤ |Cc| * (Lv * x) ^ |O₃| :=
            mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hLx (le_abs_self _))
              (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
        _ = |Cc| * (Lv : ℝ) ^ |O₃| * x ^ |O₃| := by
            rw [Real.mul_rpow (by linarith) (by linarith)]; ring
  have hfin := lintegral_enorm_slice_sum_ne_top g r (Φa * Φf) M Kc A Rf (fun t => ENNReal.ofReal (Cθ * (Rf t : ℝ) ^ Of r)) hpt
    (fun t => hθ (Rf t) (hRpos t)) hsum
  have hbor : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  exact assemble g r (Φa * Φf) M (fun t a => ((hcontR t).measurable.comp (meas_trans a)).aestronglyMeasurable)
    hfin prodF (fun x => cover hCS g x)
