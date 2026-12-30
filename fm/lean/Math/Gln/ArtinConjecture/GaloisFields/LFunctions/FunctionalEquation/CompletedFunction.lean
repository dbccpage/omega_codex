import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.FactorNonvanishing
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.feC

def CompletedFunction (μ : Multiset ℂ) {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (G : ℂ → ℂ) (u : ℂ) : ℂ :=
  ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u * (∏ i, (1 - α i * (qq i : ℂ) ^ (-u))⁻¹) * G u

theorem completedFunction_functional_equation {Q : ℝ} (hQ : 1 ≤ Q) (μ : Multiset ℂ) (hμ : ∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) {J : ℕ}
    (α : Fin J → ℂ) (qq : Fin J → ℕ) (hq : ∀ i, 2 ≤ qq i) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (W : ℂ) (Λ Lf G : ℂ → ℂ) (x₀ : ℝ) (hLf : ∀ u, Lf u ≠ 0)
    (hΛm : MeromorphicOn Λ Set.univ)
    (hΛ : ∀ u : ℂ, x₀ < u.re → Λ u = ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u * (∏ i, (1 - α i * (qq i : ℂ) ^ (-u))⁻¹) * Lf u)
    (hfe : ∀ᶠ u in codiscrete ℂ, Λ u = W * (Q : ℂ) ^ (-(2 * u)) * (starRingEnd ℂ) (Λ (-(starRingEnd ℂ) u)))
    (hG : Differentiable ℂ G) (hGL : ∀ u : ℂ, 1 < u.re → G u = Lf u) :
    ‖W‖ = 1 ∧ ∀ᶠ u in codiscrete ℂ,
      ArtinGalois.InducedOftenGood.Lam Q μ α qq G u = W * (starRingEnd ℂ) (ArtinGalois.InducedOftenGood.Lam Q μ α qq G (-(starRingEnd ℂ) u)) := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : ∀ i, qq i ≠ 0 := fun i => by have := hq i; omega
  have hV : IsOpen {u : ℂ | max x₀ 1 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hVne : ({u : ℂ | max x₀ 1 < u.re}).Nonempty := ⟨((max x₀ 1 + 1 : ℝ) : ℂ), by
    show max x₀ 1 < ((max x₀ 1 + 1 : ℝ) : ℂ).re
    rw [ofReal_re]; linarith⟩
  have hHm : MeromorphicOn (CompletedFunction μ α qq G) Set.univ := fun x _ =>
    ((meromorphicAt_gammaProduct μ x).mul (mero_E α qq hq0 x)).mul ((hG.analyticAt x).meromorphicAt)
  have hEq : ∀ᶠ u in codiscrete ℂ, Λ u - CompletedFunction μ α qq G u = 0 := by
    apply meromorphic_eventually_zero_codiscrete (D := fun u => Λ u - CompletedFunction μ α qq G u) (fun x hx => (hΛm x hx).sub (hHm x hx)) hV hVne
    intro u hu
    have hu' : max x₀ 1 < u.re := hu
    have h1 : x₀ < u.re := lt_of_le_of_lt (le_max_left _ _) hu'
    have h2 : 1 < u.re := lt_of_le_of_lt (le_max_right _ _) hu'
    simp only [CompletedFunction]; rw [hΛ u h1, hGL u h2]; ring
  have hfeH : ∀ᶠ u in codiscrete ℂ, CompletedFunction μ α qq G u =
      W * exp (-(2 * u) * (Real.log Q : ℂ)) * (starRingEnd ℂ) (CompletedFunction μ α qq G (-(starRingEnd ℂ) u)) := by
    filter_upwards [hEq, codiscrete_preimage_neg_conj hEq, hfe] with u h1 h2 h3
    have h2' : Λ (-(starRingEnd ℂ) u) - CompletedFunction μ α qq G (-(starRingEnd ℂ) u) = 0 := h2
    rw [← ofReal_cpow_eq_exp_mul_log₂ hQ0]
    have e1 : CompletedFunction μ α qq G u = Λ u := by linear_combination -h1
    have e2 : CompletedFunction μ α qq G (-(starRingEnd ℂ) u) = Λ (-(starRingEnd ℂ) u) := by linear_combination -h2'
    rw [e1, e2]; exact h3
  have hHne : ∀ u ∈ {u : ℂ | max x₀ 1 < u.re}, CompletedFunction μ α qq G u ≠ 0 := by
    intro u hu
    have hu' : max x₀ 1 < u.re := hu
    have h2 : 1 < u.re := lt_of_le_of_lt (le_max_right _ _) hu'
    have h0 : 0 < u.re := by linarith
    simp only [CompletedFunction]
    rw [hGL u h2]
    exact mul_ne_zero (mul_ne_zero (gammaProduct_ne_zero_of_re_pos μ hμ h0) (E_ne_zero α qq hq hϑ hα h0)) (hLf u)
  obtain ⟨hW, hc⟩ := core (Real.log Q) (CompletedFunction μ α qq G) W hfeH hV hVne hHne
  refine ⟨hW, ?_⟩
  have e : ∀ z, ArtinGalois.InducedOftenGood.Lam Q μ α qq G z = exp (z * (Real.log Q : ℂ)) * CompletedFunction μ α qq G z := by
    intro z; simp only [ArtinGalois.InducedOftenGood.Lam, CompletedFunction]; rw [ofReal_cpow_eq_exp_mul_log₂ hQ0]; ring
  filter_upwards [hc] with u hu
  rw [e, e]; exact hu

end ArtinGaloisProofs.feC
