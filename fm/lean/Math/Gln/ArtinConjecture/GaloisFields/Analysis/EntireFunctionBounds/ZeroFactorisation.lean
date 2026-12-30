import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Complex.CauchyIntegral
set_option autoImplicit false
open MeasureTheory Metric Filter Topology

namespace ArtinGaloisProofs.e_approx

lemma order_ne_top {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h2 : f 2 ≠ 0) (u : ℂ) :
    meromorphicOrderAt f u ≠ ⊤ := by
  rw [AnalyticAt.meromorphicOrderAt_eq (hf.analyticAt u)]
  have h0 : analyticOrderAt f 2 ≠ ⊤ := by
    rw [(hf.analyticAt 2).analyticOrderAt_eq_zero.mpr h2]; simp
  have hne : analyticOrderAt f u ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := Set.univ) (fun z _ => hf.analyticAt z)
      isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ u) h0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn]
  simp

theorem factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h2 : f 2 ≠ 0) :
    ∃ (s : Finset ℂ) (g : ℂ → ℂ) (E : Set ℂ), E.Finite ∧
      (∀ u, u ∉ s → MeromorphicOn.divisor f (closedBall (2 : ℂ) (11 / 4)) u = 0) ∧
      (∀ u ∈ s, u ∈ closedBall (2 : ℂ) (11 / 4)) ∧
      AnalyticOnNhd ℂ g (closedBall (2 : ℂ) (11 / 4)) ∧
      (∀ z ∈ closedBall (2 : ℂ) (11 / 4), g z ≠ 0) ∧
      (∀ z ∈ closedBall (2 : ℂ) (11 / 4), z ∉ E →
        f z = (∏ u ∈ s, (z - u) ^ (MeromorphicOn.divisor f (closedBall (2 : ℂ) (11 / 4)) u)) * g z) := by
  set U : Set ℂ := closedBall (2 : ℂ) (11 / 4) with hU
  have hA : AnalyticOnNhd ℂ f U := fun z _ => hf.analyticAt z
  have hfin : (MeromorphicOn.divisor f U).support.Finite :=
    (MeromorphicOn.divisor f U).finiteSupport (isCompact_closedBall _ _)
  obtain ⟨g, hg, hg0, heq⟩ := MeromorphicOn.extract_zeros_poles hA.meromorphicOn
    (fun u => order_ne_top hf h2 u) hfin
  set s := hfin.toFinset with hs
  have hsupp : ∀ u, u ∉ s → MeromorphicOn.divisor f U u = 0 := by
    intro u hu
    rw [hs, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
    exact hu
  have hprod : (∏ᶠ u, (fun x => x - u) ^ (MeromorphicOn.divisor f U u)) =
      ∏ u ∈ s, (fun x => x - u) ^ (MeromorphicOn.divisor f U u) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro u hu
    by_contra hus
    apply hu
    simp [hsupp u hus]
  have hfinE := IsCompact.finite_sdiff_of_mem_codiscreteWithin (isCompact_closedBall (2 : ℂ) (11 / 4)) heq
  refine ⟨s, g, U \ {x | f x = ((∏ᶠ u, (fun x => x - u) ^ (MeromorphicOn.divisor f U u)) • g) x}, hfinE, hsupp, ?_, hg, fun z hz => hg0 ⟨z, hz⟩, ?_⟩
  · intro u hu
    rw [hs, Set.Finite.mem_toFinset] at hu
    exact (MeromorphicOn.divisor f U).supportWithinDomain hu
  · intro z hz hzE
    have : f z = ((∏ᶠ u, (fun x => x - u) ^ (MeromorphicOn.divisor f U u)) • g) z := by
      by_contra hc
      exact hzE ⟨hz, hc⟩
    rw [this, hprod, Pi.smul_apply', Finset.prod_apply, smul_eq_mul]
    rfl

end ArtinGaloisProofs.e_approx
