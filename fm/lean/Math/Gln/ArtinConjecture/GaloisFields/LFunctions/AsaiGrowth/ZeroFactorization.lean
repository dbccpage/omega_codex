import Mathlib
set_option autoImplicit false
open Complex Metric Filter Topology Set
noncomputable section
namespace ArtinGaloisProofs.a12_as

theorem eqOn_of_codiscrete {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (h : f =ᶠ[codiscreteWithin U] g) {x : ℂ} (hx : x ∈ U) :
    EqOn f g U := by
  have hev : ∀ᶠ z in 𝓝[≠] x, f z = g z := by
    have h' := h
    rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscreteWithin] at h'
    have hd := h' x hx
    rw [Filter.disjoint_principal_right] at hd
    have hU' : U ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)
    filter_upwards [hd, hU'] with z hz hzU
    by_contra hne
    exact hz ⟨hzU, hne⟩
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hc hx hev.frequently

theorem factor_ball (M : ℂ → ℂ) (hM : Differentiable ℂ M) (s₁ : ℂ) (h1 : M s₁ ≠ 0) (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (S : Finset ℂ) (d : ℂ → ℕ) (g : ℂ → ℂ), (∀ a ∈ S, a ∈ ball c ρ) ∧ AnalyticOnNhd ℂ g (ball c ρ) ∧
      (∀ z ∈ ball c ρ, g z ≠ 0) ∧ (∀ z ∈ ball c ρ, M z = (∏ a ∈ S, (z - a) ^ d a) * g z) ∧
      (∀ a ∈ S, ((d a : ℕ) : ℤ) = MeromorphicOn.divisor M (ball c ρ) a) ∧ ∀ a ∈ S, 1 ≤ d a := by
  have hA : AnalyticOnNhd ℂ M univ := fun z _ => hM.analyticAt z
  set U := ball c ρ with hUd
  have hmer : MeromorphicOn M U := (hA.mono (subset_univ _)).meromorphicOn
  have hord : ∀ u : U, meromorphicOrderAt M u ≠ ⊤ := by
    intro u
    rw [(hA u (mem_univ _)).meromorphicOrderAt_eq]
    have h0 : analyticOrderAt M s₁ ≠ ⊤ := by
      rw [(analyticOrderAt_eq_zero).2 (Or.inr h1)]; simp
    have := hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ s₁) (mem_univ u.1) h0
    intro h
    apply this
    cases hh : analyticOrderAt M u with
    | top => rfl
    | coe k => rw [hh] at h; simp at h
  have hfin : (MeromorphicOn.divisor M U).support.Finite :=
    MeromorphicOn.divisor_ball_support_finite ((hA.mono (subset_univ _)).meromorphicOn)
  obtain ⟨g, hg, hg0, heq⟩ := hmer.extract_zeros_poles hord hfin
  set S := hfin.toFinset with hSd
  have hsupp : ∀ a ∈ S, a ∈ U := by
    intro a ha
    have : MeromorphicOn.divisor M U a ≠ 0 := (hfin.mem_toFinset).1 ha
    by_contra hn
    exact this (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
  have hnn : ∀ a, 0 ≤ MeromorphicOn.divisor M U a := by
    intro a
    by_cases ha : a ∈ U
    · rw [MeromorphicOn.divisor_apply hmer ha, (hA a (mem_univ _)).meromorphicOrderAt_eq]
      cases analyticOrderAt M a <;> simp
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ ha]
  set d : ℂ → ℕ := fun a => (MeromorphicOn.divisor M U a).toNat with hdd
  have hprod : (∏ᶠ u : ℂ, (fun x : ℂ => x - u) ^ (MeromorphicOn.divisor M U u)) =
      fun z => ∏ a ∈ S, (z - a) ^ d a := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · funext z
      rw [Finset.prod_apply]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [Pi.pow_apply, hdd]
      rw [← zpow_natCast, Int.toNat_of_nonneg (hnn a)]
    · intro u hu
      rw [Function.mem_mulSupport] at hu
      rw [hSd, Set.Finite.coe_toFinset, Function.mem_support]
      intro h0
      apply hu
      rw [h0, zpow_zero]
  rw [hprod] at heq
  have hPa : AnalyticOnNhd ℂ (fun z => (∏ a ∈ S, (z - a) ^ d a) * g z) U := by
    refine AnalyticOnNhd.mul ?_ hg
    have hdP : Differentiable ℂ (fun z : ℂ => ∏ a ∈ S, (z - a) ^ d a) := by fun_prop
    exact fun z _ => hdP.analyticAt z
  have heqOn := eqOn_of_codiscrete isOpen_ball (convex_ball c ρ).isPreconnected (hA.mono (subset_univ _)) hPa
    (heq : M =ᶠ[codiscreteWithin U] fun z => (∏ a ∈ S, (z - a) ^ d a) * g z) (mem_ball_self hρ)
  refine ⟨S, d, g, hsupp, hg, fun z hz => hg0 ⟨z, hz⟩, fun z hz => heqOn hz, fun a _ => ?_, fun a ha => ?_⟩
  · simp only [hdd]
    exact Int.toNat_of_nonneg (hnn a)
  · have h0 : MeromorphicOn.divisor M U a ≠ 0 := (hfin.mem_toFinset).1 ha
    have h1' := hnn a
    simp only [hdd]
    omega

end ArtinGaloisProofs.a12_as
