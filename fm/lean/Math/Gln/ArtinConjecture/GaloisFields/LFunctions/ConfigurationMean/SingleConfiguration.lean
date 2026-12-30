import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.ConstantsBound
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift

set_option maxHeartbeats 800000 in
theorem cfg_of (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (hFR : ArtinGalois.CoefficientwiseIntegralClaims.FlatRep) (hD : TwoBlockContourShift) (hJ : Joint) : Cfg := by
  obtain ⟨hApi, -, hCut, -, -, -, -⟩ := hT
  obtain ⟨hMono, -, -, -, -, -, hPoint⟩ := hApi
  intro B c Y p hA hY hp
  obtain ⟨y₀, hy0, hy0y, fJ₂, hJ2⟩ := hJ B c Y p hA hY hp
  obtain ⟨fF₂, hF2⟩ := hFR B c Y p hA hY hp
  refine ⟨max (max fF₂ fJ₂) 0, fun e₂ he₂ => ?_⟩
  obtain ⟨fF₃, hF3⟩ := hF2 e₂ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) he₂))
  obtain ⟨fJ₃, hJ3⟩ := hJ2 e₂ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) he₂))
  refine ⟨max (max fF₃ fJ₃) 0, fun e₃ he₃ => ?_⟩
  obtain ⟨fF₄, hF4⟩ := hF3 e₃ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) he₃))
  obtain ⟨fJ₄, hJ4⟩ := hJ3 e₃ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) he₃))
  refine ⟨max (max fF₄ fJ₄) 0, fun e₄ he₄ => ?_⟩
  obtain ⟨rF, NF, hFW⟩ := hF4 e₄ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) he₄))
  obtain ⟨rJ, NJ, CJ, hCJ0, hCJr, hJW⟩ := hJ4 e₄ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) he₄))
  have he₃0 : 0 ≤ e₃ := le_trans (le_max_right _ _) he₃
  have he₄0 : 0 ≤ e₄ := le_trans (le_max_right _ _) he₄
  have hKDex := fun m : ℕ => bracketTerm_bound (h := hh B p.natDegree) (d := m * p.natDegree) hD hCJ0 hCJr
  choose KD hKD0 hKD using hKDex
  obtain ⟨K₀, hK₀, hOa⟩ := outer_integral_bound hCut CJ hCJ0
  refine ⟨max rF rJ, max (max NF NJ) (⌈δ₁ B / y₀⌉₊ + 1), y₀, CJ + 2 * (e₄ * (3 * y₀ + 1) + 1), hy0, hy0y,
    fun W hN hW => ?_⟩
  have hNF : NF ≤ W.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNJ : NJ ≤ W.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNσ : ⌈δ₁ B / y₀⌉₊ + 1 ≤ W.N := le_trans (le_max_right _ _) hN
  obtain ⟨KF, TF, hKF, hFi⟩ := hFW W hNF hW
  obtain ⟨KJ, TJ, hKJ, hJi⟩ := hJW W hNJ hW
  obtain ⟨Kb, hKb, hJok⟩ := configuration_data_bound_and_summable hW hMono
  have hKDs : 0 ≤ ∑ m ∈ Finset.range (c.R + 1), KD m := Finset.sum_nonneg fun m _ => hKD0 m
  set KDs := ∑ m ∈ Finset.range (c.R + 1), KD m with hKDsdef
  set A' : ℝ := (2 * (aa B : ℝ) + 5) * (W.N + 1) with hA'
  set Ee := Real.exp (8 * (aa B + 1) * W.N) with hEe
  set Ec := Real.exp (1 + W.N / 20) with hEc
  set Kc := KDs * KJ * Ee * (K₀ * A' * Ec / (3 * y₀)) ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨(2 * c.A + 1) ^ 2 * Kc + 1, max (max TF TJ) (Real.exp 3), by positivity, fun i hTi => ?_⟩
  intro vdm ψ η j hadm u u' g hu hu' hui hui' hg hgn cf hcf0 hlen hcf
  have hT3 : Real.exp 3 ≤ W.T i := le_trans (le_max_right _ _) hTi
  have hTF : TF ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTi
  have hTJ : TJ ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTi
  have hT0 : 0 < W.T i := lt_of_lt_of_le (Real.exp_pos 3) hT3
  have hL3 : 3 ≤ Real.log (W.T i) := by rw [Real.le_log_iff_exp_le hT0]; exact hT3
  have hι0 : 0 < W.ι i := by simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]; positivity
  have hι3 : W.ι i ≤ 1 / 3 := by
    simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hTe : Real.exp 1 ≤ W.T i := (Real.exp_le_exp.mpr (by norm_num)).trans hT3
  have hT1 : 1 < W.T i := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) hTe
  have hNpos : 0 < W.N := by simp only [TowerWithFamilies.N]; omega
  have hX1 : 1 < W.X i := by simp only [TowerWithFamilies.X]; exact one_lt_pow₀ hT1 (by omega)
  have hX0 : 0 < W.X i := by linarith
  have hϑ1 : c.ϑ ≤ 1 := by
    unfold Consts.ϑ; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (c.R : ℝ)]
  have hy20 : y₀ ≤ 1 / 20 := by
    have : c.y = c.ϑ / 20 := rfl
    linarith
  have hδ : 0 < δ₁ B := by unfold δ₁ A₁; positivity
  have hσ0 : 0 ≤ σ W := by unfold σ; positivity
  have hσy : σ W ≤ y₀ := by
    unfold σ
    rw [div_le_iff₀ (by exact_mod_cast hNpos)]
    have h1 : δ₁ B / y₀ ≤ W.N := by
      have := Nat.le_ceil (δ₁ B / y₀)
      have : ((⌈δ₁ B / y₀⌉₊ + 1 : ℕ) : ℝ) ≤ W.N := by exact_mod_cast hNσ
      push_cast at this; linarith
    rw [div_le_iff₀ hy0] at h1; linarith
  obtain ⟨o₀, hΓ, -⟩ := hPoint B c W hW i
  have hfun : (fun z : W.Pt i => g z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z * W.Γs i 0 cf z.1) =
      fun z => g z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z := by
    funext z; rw [hΓ, mul_one]
  obtain ⟨hJb, hJs⟩ := hJok i y₀ (y₀ + W.ι i / 2) cf hy0.le hy0y (by linarith)
    (fun ξ hξ => ⟨(hcf ξ hξ).1.1, (hcf ξ hξ).2.1⟩)
  have hl1 : (1 : ℝ) ≤ (W.T i ^ e₃) ^ 4 := one_le_pow₀ (Real.one_le_rpow hT1.le he₃0)
  obtain ⟨hint, heq⟩ := hFi i hTF vdm ψ η j (adm_mono hadm (le_max_left _ _)) u u' y₀ ((W.T i ^ e₃) ^ 4)
    (2 * Kb * cf.length) g (W.J cf) hu hu' hy0.le hy0y hl1 hg hJb hJs
  rw [hfun, heq]
  have hmR : cf.length ∈ Finset.range (c.R + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)
  have hj0 : 0 ≤ j := by
    have h1 := hadm.2.1
    have hlX : 0 < Real.log (W.X i) := Real.log_pos hX1
    have h2 : (0 : ℝ) < ((p.natDegree : ℝ) + 1) * j := lt_of_lt_of_le (by positivity) h1
    have hj' : (0 : ℝ) < j := pos_of_mul_pos_right h2 (by positivity)
    exact_mod_cast hj'.le
  have hyι : y₀ + W.ι i ≤ 1 := by linarith
  have hxa : 0 < 3 * y₀ + W.ι i := by positivity
  have hxa1 : 3 * y₀ + W.ι i ≤ 1 := by linarith
  have hb1 : 2 * y₀ + 2 * W.ι i ≤ 1 := by linarith
  have hTest : ∀ a, Test (hh B p.natDegree) rJ 1 (η a) := fun a =>
    test_mono (hadm.2.2.2 a).2.2 (le_max_right _ _)
  have hv : vdm = false → cf.length * p.natDegree = 0 := fun h => by rw [hadm.1 h, mul_zero]
  have hI : ∀ v : ℂ, v.re = σ W →
      Integrable (fun o : ℝ × ℝ => ‖OuterVariableFactor W i (hh B p.natDegree) y₀ e₄ v o‖ * (1 + |o.1|) ^ CJ) ∧
      ∫ o : ℝ × ℝ, ‖OuterVariableFactor W i (hh B p.natDegree) y₀ e₄ v o‖ * (1 + |o.1|) ^ CJ ≤
        K₀ * (W.T i ^ (e₄ * (3 * y₀ + 1)) * (A' * W.T i) * Ec * W.X i ^ (y₀ / 20) / (3 * y₀)) := by
    intro v hv
    have hxv : 0 ≤ y₀ + W.ι i - v.re := by rw [hv]; linarith
    obtain ⟨h1, h2⟩ := hOa W i (hh B p.natDegree) y₀ e₄ v hX1.le hT0 hxv hxa hxa1
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hK₀)⟩
    exact I_bound W i (hh B p.natDegree) y₀ e₄ (y₀ + W.ι i - v.re) hTe he₄0 hy0 hxv (by rw [hv]; linarith) hyι
  set Cx := CJ + 2 * (e₄ * (3 * y₀ + 1) + 1)
  set Xp := W.X i ^ (y₀ * ((cf.length : ℝ) / 5 + 1 / 10))
  have hTC : 0 ≤ W.T i ^ Cx := Real.rpow_nonneg hT0.le _
  have hXp : 0 ≤ Xp := Real.rpow_nonneg hX0.le _
  have hterm : ∀ k ∈ Finset.range (2 * c.A + 1), ∀ k' ∈ Finset.range (2 * c.A + 1),
      ‖(-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) *
        ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y₀ e₂ e₃ e₄ u u' g (W.J cf) k k' t‖ ≤ Kc * W.T i ^ Cx * Xp := by
    intro k hk k' hk'
    have hk2 : k ≤ 2 * c.A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk2' : k' ≤ 2 * c.A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
    have hcoef : ‖((-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have h1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h2 : (1 : ℝ) ≤ k'.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k')
      rw [div_le_one (by positivity)]; nlinarith
    have hMv := fun υ₁ α₁ υ₂ α₂ => hJi i hTJ vdm ψ η j (adm_mono hadm (le_max_right _ _)) u u' y₀ g cf k k'
      υ₁ α₁ υ₂ α₂ hu hu' hui hui' hy0.le le_rfl hg hgn hk2 hk2' hlen hcf
    have hb := hKD cf.length W c i vdm ψ η j y₀ e₂ e₃ e₄ u u' g (W.J cf) k k' (2 * W.ι i) (KJ * W.T i ^ CJ) hv
      (by positivity) (by linarith) hb1 hj0 (by positivity) hTest (hint k k') (hI u hu).1 (hI u' hu').1 hMv
    have hE := E_bound W i p.natDegree cf.length y₀ j hT1 hy0.le hadm.2.2.1 hj0
    have hfa := fin_arith (W.T i) (W.X i) y₀ e₄ CJ (KD cf.length) KJ K₀ Ee Ec A' _ _ _ (cf.length : ℝ) hT0 hX0 hy0
      (hKD0 _) hKJ.le hK₀ (Real.exp_nonneg _) (Real.exp_nonneg _) (by positivity) (Real.exp_nonneg _) hE
      (integral_nonneg fun o => by positivity) (integral_nonneg fun o => by positivity) (hI u hu).2 (hI u' hu').2
    have hKDm : KD cf.length ≤ KDs := Finset.single_le_sum (fun m _ => hKD0 m) hmR
    rw [norm_mul]
    calc _ ≤ 1 * ‖∫ t, ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y₀ e₂ e₃ e₄ u u' g (W.J cf) k k' t‖ :=
          mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ ≤ (KD cf.length * KJ * Ee * (K₀ * A' * Ec / (3 * y₀)) ^ 2) * W.T i ^ Cx * Xp := by
          rw [one_mul]; exact hb.trans hfa
      _ ≤ Kc * W.T i ^ Cx * Xp := by
          apply mul_le_mul_of_nonneg_right _ hXp
          apply mul_le_mul_of_nonneg_right _ hTC
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right hKDm hKJ.le
  calc _ ≤ ∑ k ∈ Finset.range (2 * c.A + 1), ∑ k' ∈ Finset.range (2 * c.A + 1), Kc * W.T i ^ Cx * Xp :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k' hk' => hterm k hk k' hk'))
    _ = ((2 * c.A + 1 : ℕ) : ℝ) ^ 2 * Kc * W.T i ^ Cx * Xp := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((2 * c.A + 1) ^ 2 * Kc + 1) * W.T i ^ Cx * Xp := by
        push_cast
        have : 0 ≤ W.T i ^ Cx * Xp := mul_nonneg hTC hXp
        nlinarith

end ArtinGaloisProofs.NonemptyConfigurationTerms
