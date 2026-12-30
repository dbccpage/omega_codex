import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.ArchCapelliSobolev
variable {X : Type} [MeasurableSpace X]

theorem prod_ge_one {α : Type} (f : α → ℝ) (hf : ∀ q, 1 ≤ f q) : ∀ l : List α, 1 ≤ (l.map f).prod
  | [] => by simp
  | q :: l => by
      rw [List.map_cons, List.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (hf q) (prod_ge_one f hf l)

theorem iterM {α : Type} (P : List α → Measure X → (X → ℂ) → Prop) (e : α → X → ℂ) (he : ∀ q, Measurable (e q))
    (Adm : List α → Prop) (hAdm : ∀ q l, Adm (q :: l) → Adm l)
    (hex : ∀ l, Adm l → ∃ ν d, P l ν d)
    (h0 : ∀ ν d ν' d', P [] ν d → P [] ν' d' → ∀ F : X → ℂ, Measurable F → (∃ K, ∀ x, ‖F x‖ ≤ K) →
      ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν')
    (hstep : ∀ q l ν d ν' d', Adm (q :: l) → P l ν d → P (q :: l) ν' d' → ∀ F : X → ℂ, Measurable F → (∃ K, ∀ x, ‖F x‖ ≤ K) →
      (∃ K, ∀ x, ‖F x * e q x‖ ≤ K) → ∫ x, F x * d' x ∂ν' = ∫ x, F x * e q x * d x ∂ν) :
    ∀ (l : List α), Adm l → ∀ ν d ν' d', P [] ν d → P l ν' d' → ∀ F : X → ℂ, Measurable F → (∃ K, ∀ x, ‖F x‖ ≤ K) →
      (∃ K, ∀ x, ‖F x‖ * (l.map fun q => 1 + ‖e q x‖).prod ≤ K) →
      ∫ x, F x * d' x ∂ν' = ∫ x, F x * (l.map fun q => e q x).prod * d x ∂ν := by
  intro l
  induction l with
  | nil =>
    intro _ ν d ν' d' hP hP' F hF hFb _
    rw [h0 ν' d' ν d hP' hP F hF hFb]
    simp
  | cons q l ih =>
    intro hA ν d ν' d' hP hP' F hF hFb hFG
    obtain ⟨ν1, d1, hP1⟩ := hex l (hAdm q l hA)
    obtain ⟨K, hK⟩ := hFG
    have hge : ∀ x, 1 ≤ (l.map fun q => 1 + ‖e q x‖).prod :=
      fun x => prod_ge_one (fun q => 1 + ‖e q x‖) (fun q => by linarith [norm_nonneg (e q x)]) l
    have hb : ∀ x, ‖F x * e q x‖ * (l.map fun q => 1 + ‖e q x‖).prod ≤ K := by
      intro x
      have h := hK x
      rw [List.map_cons, List.prod_cons] at h
      rw [norm_mul]
      have := hge x
      have h1 := norm_nonneg (F x)
      have h2 := norm_nonneg (e q x)
      nlinarith
    have hb' : ∀ x, ‖F x * e q x‖ ≤ K := by
      intro x
      have := hb x
      have := hge x
      have := norm_nonneg (F x * e q x)
      nlinarith
    rw [hstep q l ν1 d1 ν' d' hA hP1 hP' F hF hFb ⟨K, hb'⟩,
      ih (hAdm q l hA) ν d ν1 d1 hP hP1 (fun x => F x * e q x) (hF.mul (he q)) ⟨K, hb'⟩ ⟨K, hb⟩]
    congr 1
    funext x
    simp only [List.map_cons, List.prod_cons]
    ring

theorem dual (ν ν' : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (d d' E : X → ℂ) (G : X → ℝ)
    (hd : Measurable d) (hd1 : ∀ x, ‖d x‖ ≤ 1) (hd1' : ∀ x, ‖d' x‖ ≤ 1)
    (hE : Measurable E) (hG : Measurable G) (hEG : ∀ x, ‖E x‖ ≤ G x)
    (H : ∀ F : X → ℂ, Measurable F → (∃ K, ∀ x, ‖F x‖ ≤ K) → (∃ K, ∀ x, ‖F x‖ * G x ≤ K) →
      ∫ x, F x * d' x ∂ν' = ∫ x, F x * E x * d x ∂ν) :
    ∫⁻ x, ENNReal.ofReal ‖E x‖ * ‖d x‖₊ ∂ν ≤ ν' Set.univ := by
  set g : X → ℝ := fun x => ‖E x * d x‖ with hg_def
  have hgm : Measurable g := (hE.mul hd).norm
  have key : ∀ M : ℕ, ∫⁻ x, Set.indicator {x | G x ≤ M} (fun x => ENNReal.ofReal (g x)) x ∂ν ≤ ν' Set.univ := by
    intro M
    set A := {x | G x ≤ (M : ℝ)} with hA_def
    have hA : MeasurableSet A := measurableSet_le hG measurable_const
    set F : X → ℂ := fun x => if G x ≤ M then star (E x * d x) / (g x : ℂ) else 0 with hF_def
    have hFm : Measurable F :=
      Measurable.ite hA ((continuous_star.measurable.comp (hE.mul hd)).div (Complex.measurable_ofReal.comp hgm)) measurable_const
    have hF1 : ∀ x, ‖F x‖ ≤ 1 := by
      intro x
      simp only [F]
      split_ifs
      · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact div_self_le_one _
      · simp
    have hFG : ∀ x, ‖F x‖ * G x ≤ M := by
      intro x
      by_cases h : G x ≤ M
      · have h1 := hF1 x
        have hG0 : 0 ≤ G x := (norm_nonneg _).trans (hEG x)
        have := norm_nonneg (F x)
        nlinarith
      · simp only [F, h, if_false, norm_zero, zero_mul]
        positivity
    have hFE : ∀ x, F x * E x * d x = ((A.indicator g x : ℝ) : ℂ) := by
      intro x
      simp only [F, Set.indicator, A, Set.mem_ofPred_eq]
      split_ifs with h
      · rw [mul_assoc, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
        rcases eq_or_ne (g x) 0 with h0 | h0
        · simp [h0]
        · have : (g x : ℂ) ≠ 0 := by exact_mod_cast h0
          field_simp
          simp [g]
      · simp
    have hEq := H F hFm ⟨1, hF1⟩ ⟨M, hFG⟩
    have hb : ‖∫ x, F x * d' x ∂ν'‖ ≤ 1 * ν'.real Set.univ := by
      refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      have := hF1 x; have := hd1' x; have := norm_nonneg (F x); have := norm_nonneg (d' x)
      nlinarith
    rw [hEq] at hb
    simp_rw [hFE] at hb
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, one_mul] at hb
    have hint : Integrable (A.indicator g) ν := by
      refine Integrable.of_bound (hgm.indicator hA).aestronglyMeasurable M (Filter.Eventually.of_forall fun x => ?_)
      by_cases h : x ∈ A
      · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have h1 : g x ≤ ‖E x‖ := by
          simp only [g, norm_mul]
          have := hd1 x; have := norm_nonneg (E x); nlinarith
        have h2 : G x ≤ M := h
        linarith [hEG x]
      · rw [Set.indicator_of_notMem h, norm_zero]; positivity
    have hnn : 0 ≤ᵐ[ν] A.indicator g :=
      Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => norm_nonneg _) x
    calc ∫⁻ x, A.indicator (fun x => ENNReal.ofReal (g x)) x ∂ν = ∫⁻ x, ENNReal.ofReal (A.indicator g x) ∂ν := by
          congr 1; funext x; by_cases h : x ∈ A <;> simp [Set.indicator, h]
      _ = ENNReal.ofReal (∫ x, A.indicator g x ∂ν) := (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
      _ ≤ ENNReal.ofReal (ν'.real Set.univ) := ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hb)
      _ = ν' Set.univ := by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hpt : ∀ x, ENNReal.ofReal ‖E x‖ * ‖d x‖₊ =
      ⨆ M : ℕ, Set.indicator {x | G x ≤ M} (fun x => ENNReal.ofReal (g x)) x := by
    intro x
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge (G x)
    have e1 : ENNReal.ofReal ‖E x‖ * ‖d x‖₊ = ENNReal.ofReal (g x) := by
      simp only [g, norm_mul]
      rw [ENNReal.ofReal_mul (norm_nonneg _)]
      simp only [ofReal_norm, enorm_eq_nnnorm]
    rw [e1]
    refine le_antisymm (le_iSup_of_le M₀ (by simp [Set.indicator, hM₀])) (iSup_le fun M => ?_)
    by_cases h : G x ≤ M <;> simp [Set.indicator, h]
  simp_rw [hpt]
  rw [lintegral_iSup (fun M => (hgm.ennreal_ofReal).indicator (measurableSet_le hG measurable_const)) ?_]
  · exact iSup_le key
  · intro M N hMN x
    refine Set.indicator_le_indicator_of_subset (fun y hy => ?_) (fun _ => bot_le) x
    simp only [Set.mem_ofPred_eq] at hy ⊢
    exact hy.trans (by exact_mod_cast hMN)

theorem meas_prod {α : Type} (e : α → X → ℂ) (he : ∀ q, Measurable (e q)) :
    ∀ l : List α, Measurable (fun x => (l.map fun q => e q x).prod)
  | [] => by simp only [List.map_nil, List.prod_nil]; exact measurable_const
  | q :: l => by simp only [List.map_cons, List.prod_cons]; exact (he q).mul (meas_prod e he l)

theorem measurable_list_prod_add_norm {α : Type} (e : α → X → ℂ) (he : ∀ q, Measurable (e q)) :
    ∀ l : List α, Measurable (fun x => (l.map fun q => 1 + ‖e q x‖).prod)
  | [] => by simp only [List.map_nil, List.prod_nil]; exact measurable_const
  | q :: l => by
      simp only [List.map_cons, List.prod_cons]
      exact (measurable_const.add (he q).norm).mul (measurable_list_prod_add_norm e he l)

theorem norm_prod_le {α : Type} (e : α → X → ℂ) (x : X) :
    ∀ l : List α, ‖(l.map fun q => e q x).prod‖ ≤ (l.map fun q => 1 + ‖e q x‖).prod
  | [] => by simp
  | q :: l => by
      simp only [List.map_cons, List.prod_cons]
      rw [norm_mul]
      have h := norm_prod_le e x l
      have h1 := norm_nonneg (e q x)
      have h2 := norm_nonneg (l.map fun q => e q x).prod
      nlinarith

end ArtinGaloisProofs.ArchCapelliSobolev
