import Gln.ArtinConjecture.GaloisFields.Analysis.RelativeWhitneyForms.HomologousCaps
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeWhitneyForms
open ArtinGalois.Z

theorem params {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {N : ℕ} (hN : 0 < N) : ∃ ε t : ℝ, 0 < ε ∧ ε ≤ 1 / 3 ∧ 0 ≤ t ∧
    (1 + ε) * (1 + t * (((N : ℝ) - 1) / N)) ≤ (1 - ε) * (1 + t) ∧ (1 + t) * (1 + ε) / (1 - ε) * θ ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set t : ℝ := (1 - θ) / 4 with ht
  set ε : ℝ := t / (4 * N) with hε
  have t0 : 0 < t := by linarith
  have t1 : t ≤ 1 / 4 := by linarith
  have e0 : 0 < ε := div_pos t0 (by linarith)
  have e1 : ε ≤ t / 4 := div_le_div_of_nonneg_left t0.le (by norm_num) (by linarith)
  refine ⟨ε, t, e0, by linarith, t0.le, ?_, ?_⟩
  · have h : t * (((N : ℝ) - 1) / N) = t - 4 * ε := by
      rw [hε]; field_simp
    rw [h]
    nlinarith
  · rw [div_mul_eq_mul_div, div_le_one (by linarith)]
    have h : θ = 1 - 4 * t := by linarith
    have h2 : (1 + t) * (1 + ε) ≤ 1 + 2 * t := by nlinarith
    calc (1 + t) * (1 + ε) * θ ≤ (1 + 2 * t) * θ := mul_le_mul_of_nonneg_right h2 h0
      _ ≤ 1 - ε := by rw [h]; nlinarith

end ArtinGaloisProofs.RelativeWhitneyForms

open ArtinGaloisProofs.RelativeWhitneyForms in
theorem ArtinGalois.Z4CPO.whitneyFormRelativeCocycle_holds : ArtinGalois.Z4CPO.WhitneyFormRelativeCocycle := by
  unfold ArtinGalois.Z4CPO.WhitneyFormRelativeCocycle
  intro K _ _ N X hm' hS
  refine ⟨1 / 2, by norm_num, fun o c ch F hc hc2 hch hF => ?_⟩
  have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := by omega
  obtain ⟨θ, h0, h1, hgood⟩ := exists_uniform_boundaryCondition_mul_lt_one hc (ch.support ×ˢ (Finset.univ : Finset (Fin (Fintype.card X.ι - 1 + 1))))
    (fun x => Finset.univ.image fun a => x.1 (e ▸ x.2.succAbove a)) fun x hx z hz => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
      exact (hch.1 x.1 (Finset.mem_product.1 hx).1).1 _
  obtain ⟨ε, t, hε, hε3, ht, hcN, hθ⟩ := params h0 h1 X.pos
  have hε1 : ε < 1 := by linarith
  obtain ⟨D⟩ := dat_ex X hS hε hε3 ht
  refine ⟨D.eta F, D.eta_is hS hε hε1 ht hcN hc hc2 hF, fun x hx a h => D.eta_short hS hε hε1 ht hcN hc2 hF hx a h,
    D.homEq hS hε hε1 ht hm' hc hθ hch (fun σ hσ k e' h => hgood (σ, k) ?_ h) hF⟩
  exact Finset.mem_product.2 ⟨hσ, Finset.mem_univ _⟩
