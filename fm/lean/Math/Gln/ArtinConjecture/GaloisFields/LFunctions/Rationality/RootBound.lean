import Gln.ArtinConjecture.GaloisFields.LFunctions.Rationality.PowerSeriesIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.Rationality.ExponentialSurjective
set_option autoImplicit false
noncomputable section
open Polynomial Filter Topology
namespace ArtinGaloisProofs.a5_x3

variable {q : ℕ}

theorem poly_ev_ne (g : ℂ[X]) (hg : g ≠ 0) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g.eval z ≠ 0 := by
  have han : AnalyticAt ℂ (fun z => g.eval z) 0 := (Polynomial.differentiable g).analyticAt 0
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    apply hg
    have hA : AnalyticOnNhd ℂ (fun z => g.eval z) Set.univ := fun z _ => (Polynomial.differentiable g).analyticAt z
    have hz : Set.EqOn (fun z => g.eval z) 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hA isPreconnected_univ (Set.mem_univ 0) h
    exact Polynomial.funext fun z => by simpa using hz (Set.mem_univ z)
  · exact h

theorem root_le (g : ℂ[X]) (hg : g ≠ 0) (z : ℂ) (hz : g.eval z = 0) :
    ‖z‖ ≤ (g.roots.map fun w => ‖w‖).sum := by
  have hm : z ∈ g.roots := (mem_roots hg).2 hz
  exact Multiset.single_le_sum (fun _ h => by obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 h; exact norm_nonneg _)
    _ (Multiset.mem_map_of_mem _ hm)

end ArtinGaloisProofs.a5_x3
