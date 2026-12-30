import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.TrivialKernel

namespace PadicSections
namespace G
namespace Hzk
namespace PadicCompactSubsequence

open PadicDivisibilityBasic PadicDivisibilityCompleteness

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]
  [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

open Filter Topology

theorem padicInt_eventually_pow_dvd_sub (a : ℤ_[p]) (N : ℕ) : ∀ᶠ x in 𝓝 a, (p : ℤ_[p]) ^ N ∣ x - a := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(N : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  filter_upwards [Metric.closedBall_mem_nhds a hpos] with x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ N).1 hx)

theorem subseq [TopologicalSpace AA] [IsModuleTopology ℤ_[p] AA] (Ga : Subgroup AAˣ)
    (hc : IsCompact ((fun g : AAˣ => (g : AA)) '' (Ga : Set AAˣ))) (s : ℕ → AAˣ) (hs : ∀ n, s n ∈ Ga) :
    ∃ γ ∈ Ga, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ N, ∀ᶠ n in atTop, IsDivisibleByPrimePow p N ((s (φ n) : AA) - γ) := by
  set b := Module.Free.chooseBasis ℤ_[p] AA
  have hcont : Continuous (b.equivFun.toLinearMap) := IsModuleTopology.continuous_of_linearMap _
  have hK := hc.image hcont
  obtain ⟨a, ha, φ, hφ, ht⟩ := hK.tendsto_subseq (x := fun n => b.equivFun.toLinearMap (s n))
    (fun n => ⟨(s n : AA), ⟨s n, hs n, rfl⟩, rfl⟩)
  obtain ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩ := ha
  refine ⟨γ, hγ, φ, hφ, fun N => ?_⟩
  have hall : ∀ i, ∀ᶠ n in atTop, (p : ℤ_[p]) ^ N ∣ b.equivFun (s (φ n)) i - b.equivFun γ i := by
    intro i
    exact ((continuous_apply i).tendsto _ |>.comp ht).eventually (padicInt_eventually_pow_dvd_sub _ N)
  filter_upwards [eventually_all.2 hall] with n hn
  exact iff_coord.2 (fun i => by rw [map_sub, Pi.sub_apply]; exact hn i)

end PadicCompactSubsequence
end Hzk
end G
end PadicSections
