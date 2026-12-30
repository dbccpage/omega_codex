import Mathlib

namespace PadicSections
namespace G
namespace Hzk

open Module

theorem exists_linearMap_into_submodule_eq_smul {R M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] (N : Submodule R M) :
    ∃ (D : R) (p : M →ₗ[R] M), D ≠ 0 ∧ (∀ v, p v ∈ N) ∧ ∀ v ∈ N, p v = D • v := by
  classical
  obtain ⟨k, snf⟩ := N.smithNormalForm (Module.Free.chooseBasis R M)
  let D : R := ∏ j, snf.a j
  let g : Module.Free.ChooseBasisIndex R M → M := fun i =>
    ∑ j, if snf.f j = i then (∏ l ∈ Finset.univ.erase j, snf.a l) • (snf.bN j : M) else 0
  let p : M →ₗ[R] M := snf.bM.constr R g
  have ha : ∀ j, snf.a j ≠ 0 := by
    intro j h
    have h1 := snf.snf j
    rw [h, zero_smul] at h1
    exact snf.bN.ne_zero j (Subtype.ext h1)
  have hg : ∀ i, g i ∈ N := by
    intro i
    refine Submodule.sum_mem _ (fun j _ => ?_)
    split_ifs
    · exact N.smul_mem _ (snf.bN j).2
    · exact N.zero_mem
  have hgf : ∀ j, g (snf.f j) = (∏ l ∈ Finset.univ.erase j, snf.a l) • (snf.bN j : M) := by
    intro j
    simp only [g]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      rw [if_neg]
      exact fun h => hl (snf.f.injective h)
    · simp
  refine ⟨D, p, Finset.prod_ne_zero_iff.mpr (fun j _ => ha j), ?_, ?_⟩
  · intro v
    have : LinearMap.range p ≤ N := by
      rw [Basis.constr_range]
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hg i)
    exact this ⟨v, rfl⟩
  · have key : p ∘ₗ N.subtype = D • N.subtype := by
      refine snf.bN.ext (fun j => ?_)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply]
      conv_lhs => rw [snf.snf j]
      rw [map_smul, Basis.constr_basis, hgf, smul_smul, Finset.mul_prod_erase _ _
        (Finset.mem_univ j)]
    intro v hv
    have := LinearMap.congr_fun key ⟨v, hv⟩
    simpa using this

end Hzk
end G
end PadicSections
