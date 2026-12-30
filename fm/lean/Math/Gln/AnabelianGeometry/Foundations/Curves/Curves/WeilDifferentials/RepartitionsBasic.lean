import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements

universe u

namespace PadicSections
namespace K

open B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem repartitions_mono {D D' : HDiv k F} (h : D ≤ D') : RrA D ≤ RrA D' := by
  intro a ha V t ht
  refine (ha V t ht).trans ?_
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  exact zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (neg_le_neg (h V))

private theorem smul_mem_repartitions_sub {D E : HDiv k F} {f : F} (hE : IsDivOf k F f E)
    {a : HPlace k F → F} (ha : a ∈ RrA D) : f • a ∈ RrA (D - E) := by
  intro V t ht
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, hE V t ht]
  have h := ha V t ht
  have e : V.1.valuation t ^ (-((D - E) V)) = V.1.valuation t ^ (E V) * V.1.valuation t ^ (-(D V)) := by
    rw [← zpow_add₀ (Voc_unif_ne_zero V ht)]
    congr 1
    simp only [Finsupp.sub_apply]
    ring
  rw [e]
  gcongr

end

theorem repartition_mem_some_bound : RepartitionMemSomeBound.{u} := by
  intro k F _ _ _ hB a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD⟩ := Set.mem_iUnion.1 hx
    exact ⟨D, hD⟩
  | zero => exact ⟨0, (RrA 0).zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨D, hD⟩ := hx
    obtain ⟨D', hD'⟩ := hy
    exact ⟨D ⊔ D', (RrA (D ⊔ D')).add_mem (repartitions_mono le_sup_left hD)
      (repartitions_mono le_sup_right hD')⟩
  | smul f x _ hx =>
    obtain ⟨D, hD⟩ := hx
    by_cases hf : f = 0
    · subst hf
      exact ⟨0, by rw [zero_smul]; exact (RrA 0).zero_mem⟩
    · obtain ⟨E, hE⟩ := hB.2.1 f hf
      exact ⟨D - E, smul_mem_repartitions_sub hE hD⟩

end K
end PadicSections
