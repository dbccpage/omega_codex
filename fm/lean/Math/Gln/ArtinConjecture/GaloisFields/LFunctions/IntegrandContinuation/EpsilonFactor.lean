import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandContinuation.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PsiContinuation
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

lemma rpow_le_exp_abs (y E : ℝ) (hy : 1 ≤ y) : y ^ E ≤ Real.exp (|E| * y) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.2
  have h1 := Real.log_le_sub_one_of_pos (show 0 < y by linarith)
  have h2 := Real.log_nonneg hy
  have h3 : Real.log y * E ≤ Real.log y * |E| := mul_le_mul_of_nonneg_left (le_abs_self E) h2
  nlinarith [abs_nonneg E]

theorem continuation_gauss : CPGauss := by
  intro α b c D E F hα hc
  set l : ℝ := α / (4 * (|D| + 1)) with hl
  have hl0 : 0 < l := by positivity
  set B1 : ℝ := |b| + |D| / (4 * l) + |E| + |F| with hB1
  set B0 : ℝ := |D| * (2 * l * c ^ 2 + c / (4 * l)) + |E| * (2 + c) + |F| with hB0
  refine ⟨Real.exp (B1 ^ 2 / (2 * α) + B0), fun S hS => ?_⟩
  have hy : 0 ≤ c + S := by linarith
  have h32 : (c + S) ^ (3 / 2 : ℝ) ≤ l * (c + S) ^ 2 + (c + S) / (4 * l) := by
    have e : (c + S) ^ (3 / 2 : ℝ) = (c + S) * Real.sqrt (c + S) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hy (by norm_num), Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [e]
    have hsq := Real.sq_sqrt hy
    have hs0 := Real.sqrt_nonneg (c + S)
    have key : Real.sqrt (c + S) ≤ l * (c + S) + 1 / (4 * l) := by
      have : 0 ≤ (2 * l * Real.sqrt (c + S) - 1) ^ 2 := sq_nonneg _
      rw [← sub_nonneg]
      have e2 : l * (c + S) + 1 / (4 * l) - Real.sqrt (c + S) = (2 * l * Real.sqrt (c + S) - 1) ^ 2 / (4 * l) := by
        field_simp <;> nlinarith [hsq]
      rw [e2]; positivity
    calc (c + S) * Real.sqrt (c + S) ≤ (c + S) * (l * (c + S) + 1 / (4 * l)) := mul_le_mul_of_nonneg_left key hy
      _ = _ := by field_simp <;> ring
  have hE' := rpow_le_exp_abs (2 + c + S) E (by linarith)
  have hF' := rpow_le_exp_abs (1 + S) F (by linarith)
  have hD' : D * (c + S) ^ (3 / 2 : ℝ) ≤ |D| * (l * (c + S) ^ 2 + (c + S) / (4 * l)) := by
    have h0 : 0 ≤ (c + S) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hy _
    calc D * (c + S) ^ (3 / 2 : ℝ) ≤ |D| * (c + S) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self D) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left h32 (abs_nonneg D)
  have hlD : |D| * (2 * l) ≤ α / 2 := by
    rw [hl]
    have h4 : 0 < 4 * (|D| + 1) := by positivity
    rw [show |D| * (2 * (α / (4 * (|D| + 1)))) = α / 2 * (|D| / (|D| + 1)) by field_simp <;> ring]
    have : |D| / (|D| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  calc Real.exp (-(α * S ^ 2) + b * S + D * (c + S) ^ (3 / 2 : ℝ)) * (2 + c + S) ^ E * (1 + S) ^ F
      ≤ Real.exp (-(α * S ^ 2) + b * S + D * (c + S) ^ (3 / 2 : ℝ)) * Real.exp (|E| * (2 + c + S)) *
          Real.exp (|F| * (1 + S)) := by
        gcongr
    _ = Real.exp (-(α * S ^ 2) + b * S + D * (c + S) ^ (3 / 2 : ℝ) + |E| * (2 + c + S) + |F| * (1 + S)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have hbS : b * S ≤ |b| * S := mul_le_mul_of_nonneg_right (le_abs_self b) hS
        have hsq2 : (c + S) ^ 2 ≤ 2 * c ^ 2 + 2 * S ^ 2 := by nlinarith [sq_nonneg (c - S)]
        have hA : |D| * (l * (c + S) ^ 2) ≤ |D| * (2 * l * c ^ 2) + |D| * (2 * l) * S ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq2 (mul_nonneg (abs_nonneg D) hl0.le)
          nlinarith
        have hA2 : |D| * (2 * l) * S ^ 2 ≤ α / 2 * S ^ 2 := mul_le_mul_of_nonneg_right hlD (sq_nonneg S)
        have hsqr : 0 ≤ α / 2 * (S - B1 / α) ^ 2 := by positivity
        have e3 : α / 2 * (S - B1 / α) ^ 2 = α / 2 * S ^ 2 - B1 * S + B1 ^ 2 / (2 * α) := by
          field_simp <;> ring
        have hdiv : |D| * ((c + S) / (4 * l)) = |D| / (4 * l) * S + |D| * (c / (4 * l)) := by ring
        rw [mul_add] at hD'
        nlinarith [abs_nonneg E, abs_nonneg F, abs_nonneg D]

lemma th_anti {r R : ℕ} (h : r ≤ R) : th R ≤ th r := by
  unfold th
  apply one_div_le_one_div_of_le (by positivity)
  have : (r : ℝ) ≤ R := by exact_mod_cast h
  nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

theorem continuation_base : CPBase := by
  intro A k _ _ k' L K _ _ hS T gc hk π
  obtain ⟨Tw, -, -, -⟩ := A.ne k hk 3 0 Nat.prime_three (by decide) 
  obtain ⟨A₀, hA₀⟩ := A.a4 k k' L K hS T hk
  obtain ⟨C, -, hC⟩ := hA₀ A₀ le_rfl
  have h4 := hC 0 Tw 0 gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  exact ⟨(h4.rank π).1, (h4.rank π).2, ((A.b41 k k' L K hS T gc hk).2 π).2.1⟩

theorem continuation_asai : AsaiContinuationBound := by
  intro A k _ _ k' L K _ _ hS T gc hk R Tw n π hπ
  obtain ⟨hex, C, hC⟩ := A.as k k' L K hS T gc hk Tw n 1 π
  have hAsC : AsC (W0 T Tw n gc) 1 π = hex.choose := by unfold AsC; rw [dif_pos hex]
  have hspec := hex.choose_spec
  rw [← hAsC] at hspec
  have hth : th R ≤ 1 / (((base T).rank π : ℝ) ^ 2 + 1) := th_anti hπ
  have hthp : 0 < th R := by unfold th; positivity
  refine ⟨max C 0, le_max_right _ _, ?_, hspec.2, ?_⟩
  · refine hspec.1.differentiableOn.mono fun z hz => ?_
    show -1 / (((base T).rank π : ℝ) ^ 2 + 1) < z.re
    have : -(th R / 2) < z.re := hz
    rw [neg_div]
    linarith
  · intro u hu
    refine (hC u ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have : th R ≤ th π.out.1.n := th_anti hπ
    have h2 : -th π.out.1.n / 2 = -(th π.out.1.n / 2) := by ring
    rw [h2]; linarith

theorem continuation_epsilon : EpsilonFactorInverseBound := by
  intro A k _ _ k' L K _ _ hS T gc hk R Tw n hN hRN π hπ x₀
  obtain ⟨K₁, hK₁, h⟩ := (A.functionalEquation₃ k k' L K hS T gc hk Tw n π hN (lt_of_le_of_lt hπ hRN)).2 x₀
  refine ⟨K₁, hK₁.le, fun i => ?_⟩
  have hX := X_pos T Tw n gc i
  have hXeq : Tw.X i.1 = (W0 T Tw n gc).X i := by
    show Tw.T i.1 ^ Tw.N = Tw.T i.1 ^ (2 * n + 1)
    rw [hN]
  obtain ⟨hd, hb⟩ := h i
  refine ⟨hX, hd, fun u hu => ?_⟩
  obtain ⟨h1, -⟩ := hb u hu
  rw [hXeq] at h1
  have hp : 0 < K₁⁻¹ * (W0 T Tw n gc).X i ^ (-((base T).rank π * u.re)) := by
    have := Real.rpow_pos_of_pos hX (-((base T).rank π * u.re)); positivity
  have hne : 0 < ‖eps Tw i π u‖ := lt_of_lt_of_le hp h1
  refine ⟨norm_pos_iff.1 hne, ?_⟩
  rw [norm_inv]
  calc ‖eps Tw i π u‖⁻¹ ≤ (K₁⁻¹ * (W0 T Tw n gc).X i ^ (-((base T).rank π * u.re)))⁻¹ := inv_anti₀ hp h1
    _ = _ := by rw [mul_inv, inv_inv, Real.rpow_neg hX.le, inv_inv]

end ArtinGaloisProofs.PsiContinuation
