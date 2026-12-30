import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.GaussianMajorants
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.PairFactorComparison
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B)

theorem lengthFiltration_le_of_le (i : W.Fam) {l l' : ℝ} (h : l ≤ l') : W.LenK i l ≤ W.LenK i l' := by
  unfold TowerWithFamilies.LenK
  refine Submodule.span_mono fun f hf => ?_
  obtain ⟨μ, h1, h2, h3⟩ := hf
  exact ⟨μ, h1, le_trans h2 h, h3⟩

theorem J_ofFn {m : ℕ} (π : Fin m → B.Form) (s : Fin m → ℂ) :
    W.J (List.ofFn fun a => (π a, s a)) = ∑ a, sh (W.dat (B.star (π a))) (-s a) - ∑ a, sh (W.dat (π a)) (s a) := by
  unfold TowerWithFamilies.J
  rw [List.map_ofFn, List.sum_ofFn, ← Finset.sum_sub_distrib]
  rfl

def ContinuationRegion (ϑ : ℝ) (m m' : ℕ) : Set ((Fin m → ℂ) × (Fin m' → ℂ)) := {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z}

theorem isOpen_continuationRegion (ϑ : ℝ) (m m' : ℕ) : IsOpen (ContinuationRegion ϑ m m') := by
  have : ContinuationRegion ϑ m m' = ⋃ σ ∈ Set.Ici (0 : ℝ), {z : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ σ z} := by
    ext z; simp [ContinuationRegion]
  rw [this]
  refine isOpen_biUnion fun σ _ => ?_
  unfold Reg
  refine IsOpen.inter ?_ ?_
  · have e : (fun z : (Fin m → ℂ) × (Fin m' → ℂ) => ∀ i, |(z.1 i).re - σ| < ϑ / 8) =
        ⋂ i, {z : (Fin m → ℂ) × (Fin m' → ℂ) | |(z.1 i).re - σ| < ϑ / 8} :=
      Set.ext fun z => by rw [Set.mem_iInter]; exact Iff.rfl
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_abs.comp ((Complex.continuous_re.comp
      ((continuous_apply i).comp continuous_fst)).sub continuous_const)) continuous_const
  · have e : (fun z : (Fin m → ℂ) × (Fin m' → ℂ) => ∀ j, -σ - ϑ / 8 < (z.2 j).re) =
        ⋂ j, {z : (Fin m → ℂ) × (Fin m' → ℂ) | -σ - ϑ / 8 < (z.2 j).re} :=
      Set.ext fun z => by rw [Set.mem_iInter]; exact Iff.rfl
    rw [e]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply j).comp continuous_snd))

def dg {m : ℕ} (w : ℂ) (t : Fin m → ℝ) : Fin m → ℂ := fun a => w + t a * I

theorem diagonalPoint_mem_continuationRegion (ϑ : ℝ) (hϑ : 0 < ϑ) {m : ℕ} (t : Fin m → ℝ) {w : ℂ} (hw : -ϑ / 8 < w.re) :
    (dg w t, -dg w t) ∈ ContinuationRegion ϑ m m := by
  refine ⟨max w.re 0, le_max_right _ _, fun a => ?_, fun a => ?_⟩
  · simp only [dg, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rcases le_total 0 w.re with h | h
    · rw [max_eq_left h, sub_self, abs_zero]; positivity
    · rw [max_eq_right h, sub_zero, abs_of_nonpos h]; linarith
  · simp only [dg, Pi.neg_apply, Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rcases le_total 0 w.re with h | h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]; linarith

theorem reg_zero_dg_neg_dg (ϑ : ℝ) {m : ℕ} (t : Fin m → ℝ) {w : ℂ} (hw : |w.re| < ϑ / 8) : Reg ϑ 0 (dg w t, -dg w t) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · simp [dg]; exact hw
  · simp [dg]; have := neg_abs_le w.re; have := le_abs_self w.re; linarith

theorem differentiable_dg_neg_dg {m : ℕ} (t : Fin m → ℝ) : Differentiable ℂ fun w : ℂ => (dg w t, -dg w t) := by
  have h : Differentiable ℂ fun w : ℂ => dg w t := by
    unfold dg; exact differentiable_pi.2 fun a => differentiable_id.add_const _
  exact h.prodMk h.neg

theorem mean_unique (ϑ : ℝ) (hϑ : 0 < ϑ) (i : W.Fam) (f : W.K → ℂ) {m : ℕ} (π : Fin m → B.Form)
    {G₁ G₂ : (Fin m → ℂ) × (Fin m → ℂ) → ℂ} (h₁ : IsMean W ϑ i f π (fun a => B.star (π a)) G₁)
    (h₂ : IsMean W ϑ i f π (fun a => B.star (π a)) G₂) (t : Fin m → ℝ) {w : ℂ} (hw : -ϑ / 8 < w.re) :
    G₁ (dg w t, -dg w t) = G₂ (dg w t, -dg w t) := by
  set U : Set ℂ := {w | -ϑ / 8 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (-ϑ / 8)).isPreconnected
  have hd : ∀ (G : (Fin m → ℂ) × (Fin m → ℂ) → ℂ), IsMean W ϑ i f π (fun a => B.star (π a)) G →
      AnalyticOnNhd ℂ (fun w => G (dg w t, -dg w t)) U := by
    intro G hG
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU
    have hmem := diagonalPoint_mem_continuationRegion ϑ hϑ t hw
    exact ((hG.1.differentiableAt ((isOpen_continuationRegion ϑ m m).mem_nhds hmem)).comp w (differentiable_dg_neg_dg t w)).differentiableWithinAt
  have h0 : (0 : ℂ) ∈ U := by simp [U]; linarith
  have hev : (fun w => G₁ (dg w t, -dg w t)) =ᶠ[𝓝 (0 : ℂ)] fun w => G₂ (dg w t, -dg w t) := by
    have ho : IsOpen {w : ℂ | |w.re| < ϑ / 8} := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
    refine Filter.eventuallyEq_of_mem (ho.mem_nhds (by simp; linarith)) fun w hw => ?_
    rw [h₁.2 _ (reg_zero_dg_neg_dg ϑ t hw), h₂.2 _ (reg_zero_dg_neg_dg ϑ t hw)]
  exact (hd G₁ h₁).eqOn_of_preconnected_of_eventuallyEq (hd G₂ h₂) hUc h0 hev hw

theorem continuedMean_diagonalPoint_eq (ϑ : ℝ) (hϑ : 0 < ϑ) (i : W.Fam) (f : W.K → ℂ) {m : ℕ} (π : Fin m → B.Form)
    {G : (Fin m → ℂ) × (Fin m → ℂ) → ℂ} (hG : IsMean W ϑ i f π (fun a => B.star (π a)) G) (t : Fin m → ℝ) {w : ℂ}
    (hw : -ϑ / 8 < w.re) : ContinuedMean W ϑ i f π (dg w t) = G (dg w t, -dg w t) := by
  have hex : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G := ⟨G, hG⟩
  unfold ContinuedMean; rw [dif_pos hex]
  exact mean_unique W ϑ hϑ i f π hex.choose_spec hG t hw

theorem differentiableAt_continuedMean_diagonalPoint (ϑ : ℝ) (hϑ : 0 < ϑ) (i : W.Fam) (f : W.K → ℂ) {m : ℕ} (π : Fin m → B.Form)
    (hex : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G) (t : Fin m → ℝ) {w : ℂ} (hw : -ϑ / 8 < w.re) :
    DifferentiableAt ℂ (fun w => ContinuedMean W ϑ i f π (dg w t)) w := by
  simp only [ContinuedMean, dif_pos hex]
  exact (hex.choose_spec.1.differentiableAt ((isOpen_continuationRegion ϑ m m).mem_nhds (diagonalPoint_mem_continuationRegion ϑ hϑ t hw))).comp w (differentiable_dg_neg_dg t w)

theorem continuous_continuedMean_diagonalPoint (ϑ : ℝ) (hϑ : 0 < ϑ) (i : W.Fam) (f : W.K → ℂ) {m : ℕ} (π : Fin m → B.Form)
    (hex : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G) (x : ℝ) (hx : -ϑ / 8 < x) :
    Continuous fun t : Fin m → ℝ => ContinuedMean W ϑ i f π (dg x t) := by
  simp only [ContinuedMean, dif_pos hex]
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hmem := diagonalPoint_mem_continuationRegion ϑ hϑ t (w := x) (by simpa using hx)
  have h1 := (hex.choose_spec.1.differentiableAt ((isOpen_continuationRegion ϑ m m).mem_nhds hmem)).continuousAt
  have h2 : Continuous fun t : Fin m → ℝ => ((dg (x : ℂ) t, -dg (x : ℂ) t) : (Fin m → ℂ) × (Fin m → ℂ)) := by
    have : Continuous fun t : Fin m → ℝ => dg (x : ℂ) t := by unfold dg; fun_prop
    exact this.prodMk this.neg
  exact ContinuousAt.comp (f := fun t : Fin m → ℝ => ((dg (x : ℂ) t, -dg (x : ℂ) t) : (Fin m → ℂ) × (Fin m → ℂ)))
    h1 h2.continuousAt

theorem continuedMean_eq_compactMean_of_region (ϑ : ℝ) (i : W.Fam) (f : W.K → ℂ) {m : ℕ} (π : Fin m → B.Form)
    (hex : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G) (s : Fin m → ℂ) (hs : Reg ϑ 0 (s, -s)) :
    ContinuedMean W ϑ i f π s = W.placewiseMean i f (W.J (List.ofFn fun a => (π a, s a))) := by
  unfold ContinuedMean; rw [dif_pos hex, hex.choose_spec.2 _ hs, J_ofFn]
  rfl

end ArtinGaloisProofs.a12_s4
