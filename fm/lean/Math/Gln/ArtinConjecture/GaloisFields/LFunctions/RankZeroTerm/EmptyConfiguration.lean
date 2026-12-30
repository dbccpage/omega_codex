import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.TestPolynomial
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.MovingLines
import Gln.ArtinConjecture.GaloisFields.LFunctions.Moments.DirichletPolynomialTerms
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankZeroBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGaloisProofs.EmptyConfigurationTerm

lemma one_add_abs_rpow_neg_two_le_two_mul_weight (t : ℝ) : (1 + |t|) ^ (-2 : ℝ) ≤ 2 * w1 t := by
  have h0 : 0 < 1 + |t| := by positivity
  rw [Real.rpow_neg h0.le, Real.rpow_two]
  have h1 : 1 + t ^ 2 ≤ 2 * (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hp : 0 < 1 + t ^ 2 := by positivity
  unfold w1
  calc ((1 + |t|) ^ 2)⁻¹ ≤ ((1 + t ^ 2) / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = 2 * (1 + t ^ 2)⁻¹ := by field_simp

lemma prod_one_add_abs_rpow_neg_two_le_weight {ι : Type} [Fintype ι] (t : ι → ℝ) : ∏ a, (1 + |t a|) ^ (-2 : ℝ) ≤ 2 ^ Fintype.card ι * wP t := by
  calc ∏ a, (1 + |t a|) ^ (-2 : ℝ) ≤ ∏ a, (2 * w1 (t a)) :=
        Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => one_add_abs_rpow_neg_two_le_two_mul_weight (t a)
    _ = 2 ^ Fintype.card ι * wP t := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, wP]

lemma diff_update {ι : Type} (q : ι → ℂ) (k : ι) :
    DifferentiableAt ℂ (fun z : ℂ => Function.update q k z) (q k) := by
  refine differentiableAt_pi.2 fun a => ?_
  by_cases h : a = k
  · subst h; simp only [Function.update_self]; exact differentiableAt_id
  · simp only [Function.update_of_ne h]; exact differentiableAt_const _

lemma shift_gen {ι : Type} [Fintype ι] (Ψ : (ι → ℂ) → ℂ) (κ' κ A : ℝ) (hk : κ' ≤ κ)
    (hU : ∃ U : Set (ι → ℂ), IsOpen U ∧ {u | ∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ} ⊆ U ∧ DifferentiableOn ℂ Ψ U)
    (hb : ∀ u : ι → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) → ‖Ψ u‖ ≤ A * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)) :
    ∫ t : ι → ℝ, Ψ (fun a => (κ : ℂ) + t a * I) = ∫ t : ι → ℝ, Ψ (fun a => (κ' : ℂ) + t a * I) := by
  obtain ⟨U, hUo, hsub, hd⟩ := hU
  have hmem : ∀ σ : ι → ℝ, σ ∈ Icc (fun _ => κ') (fun _ => κ) → ∀ s, ln σ s ∈ U := fun σ hσ s =>
    hsub fun a => by simp only [ln, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]; exact ⟨hσ.1 a, hσ.2 a⟩
  have hbox : Box Ψ (fun _ => κ') (fun _ => κ) :=
    { meas := fun σ hσ _ => by
        have hc : Continuous fun s => Ψ (ln σ s) :=
          hd.continuousOn.comp_continuous (continuous_pi fun a => by unfold ln; fun_prop) (hmem σ hσ)
        exact hc.aestronglyMeasurable
      diff := fun q hq k _ => by
        have hqU : q ∈ U := hsub fun a => ⟨hq.1 a, hq.2 a⟩
        have h1 : DifferentiableAt ℂ Ψ (Function.update q k (q k)) := by
          rw [Function.update_eq_self]; exact hd.differentiableAt (hUo.mem_nhds hqU)
        exact h1.comp (q k) (diff_update q k)
      bd := ⟨|A| * 2 ^ Fintype.card ι, fun σ hσ s => by
        have hin : ∀ a, κ' ≤ (ln σ s a).re ∧ (ln σ s a).re ≤ κ := fun a => by
          simp only [ln, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]; exact ⟨hσ.1 a, hσ.2 a⟩
        have him : ∀ a, (ln σ s a).im = s a := fun a => by simp [ln]
        refine (hb _ hin).trans ?_
        simp only [him]
        have hP : 0 ≤ ∏ a, (1 + |s a|) ^ (-2 : ℝ) := Finset.prod_nonneg fun a _ => by positivity
        calc A * ∏ a, (1 + |s a|) ^ (-2 : ℝ) ≤ |A| * ∏ a, (1 + |s a|) ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self A) hP
          _ ≤ |A| * (2 ^ Fintype.card ι * wP s) := mul_le_mul_of_nonneg_left (prod_one_add_abs_rpow_neg_two_le_weight s) (abs_nonneg A)
          _ = _ := by ring⟩ }
  have h := Box.shift hbox (fun _ => hk)
  exact h.symm

lemma shift_strip {m : ℕ} (Ψ : (Fin m → ℂ) → ℂ) (κ' κ A : ℝ) (hk : κ' ≤ κ)
    (hU : ∃ U : Set (Fin m → ℂ), IsOpen U ∧ {u | ∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ} ⊆ U ∧ DifferentiableOn ℂ Ψ U)
    (hb : ∀ u : Fin m → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) → ‖Ψ u‖ ≤ A * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)) :
    ∫ t : Fin m → ℝ, Ψ (line κ t) = ∫ t : Fin m → ℝ, Ψ (line κ' t) :=
  shift_gen Ψ κ' κ A hk hU hb

lemma continuedMean_empty_eq_integral {B : Base} (W : TowerWithFamilies B) (ϑ : ℝ) (i : W.Fam) (f : W.K → ℂ) (π : Fin 0 → B.Form) (s : Fin 0 → ℂ) :
    ContinuedMean W ϑ i f π s = ∫ g, f g ∂W.μK := by
  have hex : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G :=
    ⟨fun _ => W.placewiseMean i f 0, differentiableOn_const _, fun z _ => by simp⟩
  unfold ContinuedMean
  rw [dif_pos hex, hex.choose_spec.2 (s, -s) ⟨fun a => a.elim0, fun a => a.elim0⟩]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  have h : (fun t => W.meanTr i f t 0) = fun _ => ∫ g, f g ∂W.μK := by
    funext t
    simp [TowerWithFamilies.meanTr, TowerWithFamilies.NormalizedExponentialFunction, part, pr]
  unfold TowerWithFamilies.placewiseMean
  rw [h]
  exact tendsto_const_nhds.limUnder_eq

section world
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

lemma T_ge (e : ℕ) : (2 : ℝ) ^ e ≤ Tw.T e := by
  unfold Tower.T
  obtain ⟨w0, hw0⟩ := Tw.ne
  have h1 : ∀ w ∈ Tw.Sd, (1 : ℝ) ≤ RamanujanSelberg.q w ^ e := fun w _ =>
    one_le_pow₀ (by linarith [ArtinGaloisProofs.e_moments.two_le_q w])
  rw [← Finset.mul_prod_erase _ _ hw0]
  have h2 : (1 : ℝ) ≤ ∏ w ∈ Tw.Sd.erase w0, RamanujanSelberg.q w ^ e :=
    calc (1 : ℝ) = ∏ _w ∈ Tw.Sd.erase w0, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w hw => h1 w (Finset.mem_of_mem_erase hw)
  have h3 : 0 ≤ RamanujanSelberg.q w0 ^ e := by linarith [h1 w0 hw0]
  calc (2 : ℝ) ^ e ≤ RamanujanSelberg.q w0 ^ e := pow_le_pow_left₀ (by norm_num) (ArtinGaloisProofs.e_moments.two_le_q w0) e
    _ = RamanujanSelberg.q w0 ^ e * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 h3

lemma T_one (i : Fam Tw) : 1 ≤ (W0 T Tw n gc).T i := by
  have := T_ge Tw i.1
  have h2 : (1 : ℝ) ≤ 2 ^ i.1 := one_le_pow₀ (by norm_num)
  exact h2.trans this

lemma X_eq (i : Fam Tw) : (W0 T Tw n gc).X i = (W0 T Tw n gc).T i ^ (2 * n + 1) := rfl

lemma X_one (i : Fam Tw) : 1 ≤ (W0 T Tw n gc).X i := by
  rw [X_eq]; exact one_le_pow₀ (T_one T Tw n gc i)

lemma X_tendsto : Tendsto (fun i : Fam Tw => (W0 T Tw n gc).X i) (GrowingLevelFilter Tw) atTop := by
  have h1 : Tendsto (fun i : Fam Tw => i.1) (GrowingLevelFilter Tw) atTop := tendsto_comap
  have h2 : Tendsto (fun e : ℕ => Tw.T e) atTop atTop :=
    tendsto_atTop_mono (T_ge Tw) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h3 : Tendsto (fun i : Fam Tw => (W0 T Tw n gc).T i) (GrowingLevelFilter Tw) atTop := h2.comp h1
  refine tendsto_atTop_mono (fun i => ?_) h3
  rw [X_eq]
  exact le_self_pow₀ (T_one T Tw n gc i) (by omega)
end world
end ArtinGaloisProofs.RankZeroBound
