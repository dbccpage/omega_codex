import Gln.ArtinConjecture.GaloisFields.Analysis.ResidueExpansion.Defs
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MultivariateResidueExpansion

theorem continuous_insertNth_complex {n : ℕ} (j : Fin (n + 1)) (r : Fin n → ℂ) :
    Continuous fun z : ℂ => (Fin.insertNth j z r : Fin (n + 1) → ℂ) := by
  refine continuous_pi fun a => ?_
  rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
  · simp only [Fin.insertNth_apply_same]; exact continuous_id
  · simp only [Fin.insertNth_apply_succAbove]; exact continuous_const

theorem differentiable_insertNth_complex {n : ℕ} (j : Fin (n + 1)) (r : Fin n → ℂ) :
    Differentiable ℂ fun z : ℂ => (Fin.insertNth j z r : Fin (n + 1) → ℂ) := by
  rw [differentiable_pi]
  intro a
  rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
  · simp only [Fin.insertNth_apply_same]; exact differentiable_id
  · simp only [Fin.insertNth_apply_succAbove]; exact differentiable_const _

namespace Dat
variable {n k₀ : ℕ} (d : Dat (n + 1) k₀)

def rest (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (y : Fin n → ℝ) : Fin n → ℂ :=
  fun i => d.pt (σ (j.succAbove i)) (y i)

def RemainingDenominatorProduct (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (y : Fin n → ℝ) : ℂ :=
  ∏ i, d.den (j.succAbove i) (σ (j.succAbove i)) (d.rest σ j y i)

def PartialIntegrand (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (y : Fin n → ℝ) (z : ℂ) : ℂ :=
  d.Ψ (Fin.insertNth j z (d.rest σ j y)) / d.RemainingDenominatorProduct σ j y

theorem fn_update_insertNth (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (s : ContourState k₀) (x : ℝ) (y : Fin n → ℝ) :
    d.fn (Function.update σ j s) (Fin.insertNth j x y) = d.PartialIntegrand σ j y (d.pt s x) / d.den j s (d.pt s x) := by
  have hupd : ∀ i, Function.update σ j s (j.succAbove i) = σ (j.succAbove i) :=
    fun i => Function.update_of_ne (Fin.succAbove_ne j i) _ _
  have hp : d.pts (Function.update σ j s) (Fin.insertNth j x y) = Fin.insertNth j (d.pt s x) (d.rest σ j y) := by
    funext a
    rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
    · simp [pts]
    · simp [pts, rest, hupd]
  rw [fn, hp, Fin.prod_univ_succAbove _ j]
  simp only [Function.update_self, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hupd]
  rw [PartialIntegrand, RemainingDenominatorProduct, div_div]
  ring

theorem re_insertNth_mem_box (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (y : Fin n → ℝ) (z : ℂ) (h1 : d.κ' ≤ z.re)
    (h2 : z.re ≤ d.κ) : ∀ a, d.κ' ≤ ((Fin.insertNth j z (d.rest σ j y) : Fin (n + 1) → ℂ) a).re ∧
      ((Fin.insertNth j z (d.rest σ j y) : Fin (n + 1) → ℂ) a).re ≤ d.κ := by
  intro a
  rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
  · simp [h1, h2]
  · simp only [Fin.insertNth_apply_succAbove]
    exact d.pt_re _ _

theorem analyticOnNhd_Gy (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (y : Fin n → ℝ) :
    AnalyticOnNhd ℂ (d.PartialIntegrand σ j y) {z | d.κ' ≤ z.re ∧ z.re ≤ d.κ} := by
  have hV : IsOpen {z : ℂ | Fin.insertNth j z (d.rest σ j y) ∈ d.U} := d.hU.preimage (continuous_insertNth_complex j _)
  have hd : DifferentiableOn ℂ (d.PartialIntegrand σ j y) {z : ℂ | Fin.insertNth j z (d.rest σ j y) ∈ d.U} :=
    (d.hd.comp (differentiable_insertNth_complex j _).differentiableOn (fun z hz => hz)).div_const _
  intro z hz
  exact hd.analyticAt (hV.mem_nhds (d.hsub (d.re_insertNth_mem_box σ j y z hz.1 hz.2)))

theorem exists_norm_Gy_le_on_strip (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (y : Fin n → ℝ) :
    ∃ B : ℝ, ∀ z : ℂ, d.κ' ≤ z.re → z.re ≤ d.κ → ‖d.PartialIntegrand σ j y z‖ ≤ B * (1 + |z.im|) ^ (-2 : ℝ) := by
  refine ⟨d.A * (∏ i, (1 + |(d.rest σ j y i).im|) ^ (-2 : ℝ)) * ‖(d.RemainingDenominatorProduct σ j y)⁻¹‖, fun z h1 h2 => ?_⟩
  have hb := d.hb _ (d.re_insertNth_mem_box σ j y z h1 h2)
  rw [Fin.prod_univ_succAbove _ j] at hb
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hb
  rw [PartialIntegrand, div_eq_mul_inv, norm_mul]
  calc ‖d.Ψ (Fin.insertNth j z (d.rest σ j y))‖ * ‖(d.RemainingDenominatorProduct σ j y)⁻¹‖
      ≤ (d.A * ((1 + |z.im|) ^ (-2 : ℝ) * ∏ i, (1 + |(d.rest σ j y i).im|) ^ (-2 : ℝ))) * ‖(d.RemainingDenominatorProduct σ j y)⁻¹‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = _ := by ring

def inner (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (s : ContourState k₀) (y : Fin n → ℝ) : ℂ :=
  ∫ x, d.PartialIntegrand σ j y (d.pt s x) / d.den j s (d.pt s x) ∂nu s

theorem fubini_integral_pi_update_eq_integral_inner (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (s : ContourState k₀) :
    Integrable (d.inner σ j s) (Measure.pi fun i => nu (σ (j.succAbove i))) ∧
    ∫ t, d.fn (Function.update σ j s) t ∂Measure.pi (fun a => nu (Function.update σ j s a)) =
      ∫ y, d.inner σ j s y ∂Measure.pi (fun i => nu (σ (j.succAbove i))) := by
  have hupd : ∀ i, Function.update σ j s (j.succAbove i) = σ (j.succAbove i) :=
    fun i => Function.update_of_ne (Fin.succAbove_ne j i) _ _
  have mp := measurePreserving_piFinSuccAbove (fun a => nu (Function.update σ j s a)) j
  have hm : (nu (Function.update σ j s j)).prod (Measure.pi fun i => nu (Function.update σ j s (j.succAbove i))) =
      (nu s).prod (Measure.pi fun i => nu (σ (j.succAbove i))) := by
    simp only [Function.update_self, hupd]
  rw [hm] at mp
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  have hsymm : ∀ x y, e.symm (x, y) = Fin.insertNth j x y := fun x y => rfl
  have hint : Integrable (d.fn (Function.update σ j s) ∘ e.symm) ((nu s).prod (Measure.pi fun i => nu (σ (j.succAbove i)))) :=
    ((mp.symm _).integrable_comp_emb e.symm.measurableEmbedding).2 (d.fn_int _)
  have hfun : ∀ x y, (d.fn (Function.update σ j s) ∘ e.symm) (x, y) = d.PartialIntegrand σ j y (d.pt s x) / d.den j s (d.pt s x) :=
    fun x y => by rw [Function.comp_apply, hsymm, d.fn_update_insertNth]
  refine ⟨?_, ?_⟩
  · have := hint.integral_prod_right
    simp only [hfun] at this
    exact this
  · rw [← (mp.symm _).integral_comp' (d.fn (Function.update σ j s))]
    calc ∫ x, d.fn (Function.update σ j s) (e.symm x) ∂(nu s).prod (Measure.pi fun i => nu (σ (j.succAbove i)))
        = ∫ y, ∫ x, (d.fn (Function.update σ j s) ∘ e.symm) (x, y) ∂nu s ∂(Measure.pi fun i => nu (σ (j.succAbove i))) :=
          integral_prod_symm _ hint
      _ = _ := by simp only [hfun]; rfl

end Dat
end ArtinGaloisProofs.MultivariateResidueExpansion
