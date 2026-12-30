import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.FactorisedContinuation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_norm7

theorem hp_open (a : ℝ) : IsOpen {u : ℂ | -a < u.re} := isOpen_lt continuous_const Complex.continuous_re
theorem hp_conn (a : ℝ) : IsPreconnected {u : ℂ | -a < u.re} :=
  (convex_halfSpace_re_gt (-a)).isPreconnected

theorem hp_unique {a : ℝ} (ha : 0 < a) {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F {u : ℂ | -a < u.re})
    (hG : DifferentiableOn ℂ G {u : ℂ | -a < u.re}) (hFG : ∀ u : ℂ, |u.re| < a → F u = G u) :
    ∀ u : ℂ, -a < u.re → F u = G u := by
  have hd : DifferentiableOn ℂ (fun u => F u - G u) {u : ℂ | -a < u.re} := hF.sub hG
  have han := hd.analyticOnNhd (hp_open a)
  have h0 : (0 : ℂ) ∈ {u : ℂ | -a < u.re} := by simp; linarith
  have hev : (fun u => F u - G u) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have ho : IsOpen {u : ℂ | |u.re| < a} := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
    filter_upwards [ho.mem_nhds (by simpa using ha)] with u hu
    simp [hFG u hu]
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hp_conn a) h0 hev
  intro u hu
  exact sub_eq_zero.mp (this hu)

theorem choose_cont {a : ℝ} (ha : 0 < a) (P : ℂ → ℂ) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F {u : ℂ | -a < u.re})
    (hFP : ∀ u : ℂ, |u.re| < a → F u = P u) (M : ℝ) (hM : -a < M) :
    (if h : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {u : ℂ | -a < u.re} ∧ ∀ u : ℂ, |u.re| < a → G u = P u
      then h.choose M else 0) = F M := by
  have hex : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {u : ℂ | -a < u.re} ∧ ∀ u : ℂ, |u.re| < a → G u = P u := ⟨F, hF, hFP⟩
  rw [dif_pos hex]
  have hs := hex.choose_spec
  exact hp_unique ha hs.1 hF (fun u hu => (hs.2 u hu).trans (hFP u hu).symm) M (by simpa using hM)

end ArtinGaloisProofs.a12_l7n_norm7

namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places

def shiftedAntidiagonalLine {m : ℕ} (t : Fin m → ℝ) (u : ℂ) : (Fin m → ℂ) × (Fin m → ℂ) :=
  ((fun a => u + t a * I), (fun a => -(u + t a * I)))

theorem differentiable_shiftedAntidiagonalLine {m : ℕ} (t : Fin m → ℝ) : Differentiable ℂ (shiftedAntidiagonalLine t) := by
  intro u
  refine DifferentiableAt.prodMk ?_ ?_
  · exact differentiableAt_pi.mpr fun a => (differentiableAt_id.add_const _)
  · exact differentiableAt_pi.mpr fun a => (differentiableAt_id.add_const _).neg

theorem exists_reg_shiftedAntidiagonalLine {ϑ : ℝ} (hϑ : 0 < ϑ) {m : ℕ} (t : Fin m → ℝ) (u : ℂ) (hu : -(ϑ / 8) < u.re) :
    ∃ σ ≥ (0 : ℝ), Reg ϑ σ (shiftedAntidiagonalLine t u) := by
  refine ⟨max u.re 0, le_max_right _ _, fun a => ?_, fun j => ?_⟩
  · simp only [shiftedAntidiagonalLine, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    rcases le_total u.re 0 with h | h
    · rw [max_eq_right h, sub_zero, abs_lt]; constructor <;> linarith
    · rw [max_eq_left h, sub_self, abs_zero]; linarith
  · simp only [shiftedAntidiagonalLine, neg_re, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    rcases le_total u.re 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

theorem reg_zero_shiftedAntidiagonalLine {ϑ : ℝ} {m : ℕ} (t : Fin m → ℝ) (u : ℂ) (hu : |u.re| < ϑ / 8) : Reg ϑ 0 (shiftedAntidiagonalLine t u) := by
  rw [abs_lt] at hu
  refine ⟨fun a => ?_, fun j => ?_⟩
  · simp only [shiftedAntidiagonalLine, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, sub_zero]
    rw [abs_lt]; constructor <;> linarith
  · simp only [shiftedAntidiagonalLine, neg_re, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    linarith

theorem mean_line_eq_continuation {B : Base} (W : TowerWithFamilies B) {ϑ : ℝ} (hϑ : 0 < ϑ) (i : W.Fam) (f : W.K → ℂ) {m : ℕ}
    (π : Fin m → B.Form) (hex : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G) (t : Fin m → ℝ)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F {u : ℂ | -(ϑ / 8) < u.re})
    (hFm : ∀ u : ℂ, |u.re| < ϑ / 8 → F u = W.placewiseMean i f ((∑ j, sh (W.dat (B.star (π j))) ((shiftedAntidiagonalLine t u).2 j)) -
      ∑ a, sh (W.dat (π a)) ((shiftedAntidiagonalLine t u).1 a)))
    (M : ℝ) (hM : 0 ≤ M) : ContinuedMean W ϑ i f π (line M t) = F M := by
  unfold ContinuedMean
  rw [dif_pos hex]
  obtain ⟨hd, heq⟩ := hex.choose_spec
  set G := hex.choose
  have hL : (line M t, -line M t) = shiftedAntidiagonalLine t (M : ℂ) := by
    ext a <;> simp [line, shiftedAntidiagonalLine]
  rw [hL]
  have hGl : DifferentiableOn ℂ (fun u => G (shiftedAntidiagonalLine t u)) {u : ℂ | -(ϑ / 8) < u.re} :=
    hd.comp (differentiable_shiftedAntidiagonalLine t).differentiableOn fun u hu => exists_reg_shiftedAntidiagonalLine hϑ t u hu
  have := hp_unique (a := ϑ / 8) (by positivity) hGl hF (fun u hu => by
    rw [heq _ (reg_zero_shiftedAntidiagonalLine t u hu), hFm u hu]) (M : ℂ) (by simp; linarith)
  exact this
end ArtinGaloisProofs.a12_l7n_norm7
