import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.Differentiability
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.feJ
open ArtinGalois.InducedOftenGood

lemma exists_delta (ϑ : ℝ) (hϑ : 0 < ϑ) (μ : Multiset ℂ) (hμ : ∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ϑ ∧ ∀ m ∈ μ, δ ≤ 1 / 2 + m.re := by
  induction μ using Multiset.induction_on with
  | empty => exact ⟨ϑ, hϑ, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨δ, h0, h1, h2⟩ := ih (fun m hm => hμ m (Multiset.mem_cons_of_mem hm))
    have ha := hμ a (Multiset.mem_cons_self a s)
    refine ⟨min δ (1 / 2 + a.re), lt_min h0 (by linarith), (min_le_left _ _).trans h1, ?_⟩
    intro m hm
    rcases Multiset.mem_cons.1 hm with rfl | hm
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 m hm)

def Rhs (Q : ℝ) (μ : Multiset ℂ) {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (G : ℂ → ℂ) (ω : ℂ) (u : ℂ) : ℂ :=
  ω * (starRingEnd ℂ) (Lam Q μ α qq G (-(starRingEnd ℂ) u)) *
    (∏ i, (1 - α i * (qq i : ℂ) ^ (-u))) * (Q : ℂ) ^ (-u) * (ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u)⁻¹

lemma differentiableAt_rhs (Q : ℝ) (hQ : 0 < Q) (μ : Multiset ℂ) {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ)
    (hq : ∀ i, 2 ≤ qq i) (ϑ : ℝ) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (ω : ℂ) (δ : ℝ) (hδϑ : δ ≤ ϑ) (hδμ : ∀ m ∈ μ, δ ≤ 1 / 2 + m.re) (u : ℂ) (hu : u.re < δ) :
    DifferentiableAt ℂ (Rhs Q μ α qq G ω) u := by
  have hL : DifferentiableAt ℂ (Lam Q μ α qq G) (-(starRingEnd ℂ) u) := by
    refine lam_diffAt Q hQ μ α qq hq ϑ hα G hG _ ?_ ?_
    · simp; linarith
    · intro m hm; have := hδμ m hm; simp; linarith
  have hf : DifferentiableAt ℂ (fun v => Lam Q μ α qq G (-v)) ((starRingEnd ℂ) u) :=
    hL.comp _ (by fun_prop)
  have hc := hf.conj_conj
  rw [Complex.conj_conj] at hc
  have hfun : Rhs Q μ α qq G ω = fun u => ω * ((starRingEnd ℂ) ∘ (fun v => Lam Q μ α qq G (-v)) ∘ (starRingEnd ℂ)) u *
      (∏ i, (1 - α i * (qq i : ℂ) ^ (-u))) * (Q : ℂ) ^ (-u) * (ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u)⁻¹ := by
    funext u; rfl
  rw [hfun]
  refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.mul (hc.const_mul ω) ?_)
    (Q_diff Q hQ _ u (by fun_prop))) (differentiable_inv_gammaProduct μ u)
  exact DifferentiableAt.fun_finsetProd (fun i _ => fac_diff (α i) (qq i) (hq i) u)

lemma eq_rhs_of_functional_equation (Q : ℝ) (hQ : 0 < Q) (μ : Multiset ℂ) (hμ : ∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) {J : ℕ}
    (α : Fin J → ℂ) (qq : Fin J → ℕ) (hq : ∀ i, 2 ≤ qq i) (ϑ : ℝ) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ))
    (hϑ : 0 < ϑ) (G : ℂ → ℂ) (ω : ℂ) (u : ℂ) (hu : 0 < u.re)
    (h : Lam Q μ α qq G u = ω * (starRingEnd ℂ) (Lam Q μ α qq G (-(starRingEnd ℂ) u))) :
    G u = Rhs Q μ α qq G ω u := by
  have hΓ : ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u ≠ 0 := gammaProduct_ne_zero μ u (fun m hm => by have := hμ m hm; simp; linarith)
  have hE : (∏ i, (1 - α i * (qq i : ℂ) ^ (-u))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => fac_ne (hq i) (hα i) u (by linarith))
  have hQu : (Q : ℂ) ^ u ≠ 0 := cpow_ne _ (Complex.ofReal_ne_zero.2 hQ.ne') _
  unfold Rhs; rw [← h]
  unfold Lam
  rw [Complex.cpow_neg, Finset.prod_inv_distrib]
  field_simp

end ArtinGaloisProofs.feJ

namespace ArtinGaloisProofs.feJ
open ArtinGalois.InducedOftenGood

theorem functional_equation_of_codiscrete (Q : ℝ) (hQ : 0 < Q) (μ : Multiset ℂ) (hμ : ∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) {J : ℕ}
    (α : Fin J → ℂ) (qq : Fin J → ℕ) (hq : ∀ i, 2 ≤ qq i) (ϑ : ℝ) (hϑ : 0 < ϑ)
    (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (G : ℂ → ℂ) (hG : Differentiable ℂ G) (ω : ℂ)
    (h : ∀ᶠ u in codiscrete ℂ, Lam Q μ α qq G u = ω * (starRingEnd ℂ) (Lam Q μ α qq G (-(starRingEnd ℂ) u))) :
    FEs Q μ α qq G ω := by
  obtain ⟨δ, hδ0, hδϑ, hδμ⟩ := exists_delta ϑ hϑ μ hμ
  set Ω : Set ℂ := {u : ℂ | u.re < δ} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt Complex.continuous_re continuous_const
  have hGa : AnalyticOnNhd ℂ G Ω := (hG.differentiableOn).analyticOnNhd hΩo
  have hRd : DifferentiableOn ℂ (Rhs Q μ α qq G ω) Ω :=
    fun u hu => (differentiableAt_rhs Q hQ μ α qq hq ϑ hα G hG ω δ hδϑ hδμ u hu).differentiableWithinAt
  have hRa : AnalyticOnNhd ℂ (Rhs Q μ α qq G ω) Ω := hRd.analyticOnNhd hΩo
  have hpc : IsPreconnected Ω := (convex_halfSpace_re_lt (r := δ)).isPreconnected
  set z₀ : ℂ := ((δ / 2 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ Ω := by simp [hΩ, z₀]; linarith
  have hfr : ∃ᶠ u in 𝓝[≠] z₀, G u = Rhs Q μ α qq G ω u := by
    have h1 : {u | Lam Q μ α qq G u = ω * (starRingEnd ℂ) (Lam Q μ α qq G (-(starRingEnd ℂ) u))} ∈ 𝓝[≠] z₀ := by
      have := (mem_codiscrete.1 h) z₀
      rw [Filter.disjoint_principal_right, compl_compl] at this
      exact this
    have h2 : {u : ℂ | 0 < u.re} ∈ 𝓝[≠] z₀ := by
      apply nhdsWithin_le_nhds
      apply (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      simp [z₀]; linarith
    refine Filter.Eventually.frequently ?_
    filter_upwards [h1, h2] with u hu1 hu2
    exact eq_rhs_of_functional_equation Q hQ μ hμ α qq hq ϑ hα hϑ G ω u hu2 hu1
  have heq := hGa.eqOn_of_preconnected_of_frequently_eq hRa hpc hz₀ hfr
  intro u hu
  exact heq (show u.re < δ by linarith)

end ArtinGaloisProofs.feJ
