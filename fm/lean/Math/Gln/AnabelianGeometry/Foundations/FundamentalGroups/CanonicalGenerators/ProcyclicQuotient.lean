import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

namespace PadicSections
namespace G
namespace FrattiniPowerClosed

open FrattiniFrame

theorem pow_pow_mem_frattini (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ∀ (J : ℕ) (x : G), x ^ (l ^ J) ∈ frattiniSeries₂ G l J
  | 0, x => by rw [frattiniSeries₂]; exact Subgroup.mem_top _
  | J + 1, x => by
    rw [frattiniSeries₂]
    apply Subgroup.le_topologicalClosure
    apply Subgroup.subset_normalClosure
    left
    exact ⟨x ^ (l ^ J), pow_pow_mem_frattini G l J x, by rw [pow_succ, pow_mul]⟩

theorem isClosed_frattini_term (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ∀ J : ℕ, IsClosed (frattiniSeries₂ G l J : Set G)
  | 0 => by rw [frattiniSeries₂]; exact isClosed_univ
  | J + 1 => by rw [frattiniSeries₂]; exact Subgroup.isClosed_topologicalClosure _

theorem mk_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hN : IsClosed (N : Set G)) {c si : G} {r : ℕ} (hr : 0 < r) (hc : c ^ r ∈ N)
    (hs : si ∈ (Subgroup.zpowers c).topologicalClosure) :
    ∃ n : ℕ, QuotientGroup.mk' N si = QuotientGroup.mk' N c ^ n := by
  have : IsClosed (N : Set G) := hN
  set x := QuotientGroup.mk' N c
  have hx : x ^ r = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hc
  let F : Set (G ⧸ N) := Set.range fun n : Fin r => x ^ (n : ℕ)
  have hF : F.Finite := Set.finite_range _
  have hz : ∀ z : ℤ, x ^ z ∈ F := by
    intro z
    refine ⟨⟨(z % r).toNat, ?_⟩, ?_⟩
    · have h1 : z % r < r := Int.emod_lt_of_pos _ (by exact_mod_cast hr)
      have h2 : 0 ≤ z % r := Int.emod_nonneg _ (by exact_mod_cast hr.ne')
      omega
    · have h2 : 0 ≤ z % (r : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hr.ne')
      show x ^ (z % (r : ℤ)).toNat = x ^ z
      rw [← zpow_natCast, Int.toNat_of_nonneg h2]
      conv_rhs => rw [← Int.emod_add_mul_ediv z r]
      rw [zpow_add, zpow_mul, zpow_natCast, hx, one_zpow, mul_one]
  have hC : IsClosed (QuotientGroup.mk' N ⁻¹' F) :=
    hF.isClosed.preimage QuotientGroup.continuous_mk
  have hsub : ((Subgroup.zpowers c).topologicalClosure : Set G) ⊆ QuotientGroup.mk' N ⁻¹' F := by
    apply closure_minimal _ hC
    rintro _ ⟨z, rfl⟩
    show QuotientGroup.mk' N (c ^ z) ∈ F
    rw [map_zpow]; exact hz z
  obtain ⟨n, hn⟩ := hsub hs
  exact ⟨n, hn.symm⟩

end FrattiniPowerClosed
end G
end PadicSections
