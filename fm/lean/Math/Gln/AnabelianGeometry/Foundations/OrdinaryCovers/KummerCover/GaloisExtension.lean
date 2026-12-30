import Mathlib

noncomputable section

namespace PadicSections
namespace Z

open Polynomial

theorem finiteDimensional_isGalois_of_kummer {E F F' : Type} [Field E] [Field F] [Field F'] [Algebra E F] [Algebra F F']
    (hE : IsAlgClosed E) (hE0 : CharZero E) (N : ℕ) (hN : 0 < N) (y : F') (f : F) (hf : f ≠ 0)
    (hy : y ^ N = algebraMap F F' f) (hgen : Algebra.adjoin F {y} = ⊤)
    (hdeg : Module.finrank F F' = N) :
    ∃ _ : FiniteDimensional F F', IsGalois F F' := by
  have hFD : FiniteDimensional F F' := Module.finite_of_finrank_pos (hdeg ▸ hN)
  refine ⟨hFD, ?_⟩
  have : NeZero (N : E) := ⟨by exact_mod_cast hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E N
  have hζF : IsPrimitiveRoot (algebraMap E F ζ) N := hζ.map_of_injective (algebraMap E F).injective
  have hK : (primitiveRoots (Module.finrank F F') F).Nonempty :=
    ⟨_, (mem_primitiveRoots (hdeg ▸ hN)).2 (hdeg ▸ hζF)⟩
  have hα : IntermediateField.adjoin F {y} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin F ({y} : Set F') := hgen ▸ Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin F ({y} : Set F') hx
  have hy' : y ^ Module.finrank F F' = algebraMap F F' f := by rw [hdeg]; exact hy
  have := isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top hK hy' hα
  have hNF : ((Module.finrank F F' : ℕ) : F) ≠ 0 := by
    rw [hdeg]
    have : ((N : ℕ) : F) = algebraMap E F (N : E) := by simp
    rw [this]
    exact (map_ne_zero (algebraMap E F)).2 (NeZero.ne (N : E))
  exact IsGalois.of_separable_splitting_field (separable_X_pow_sub_C f hNF hf)

theorem exists_const_one_le_valuation_add {L k ι : Type} [Field L] [Field k] [Algebra k L] [Infinite k] [Fintype ι]
    (W : ValuationSubring L) (hW : ∀ c : k, algebraMap k L c ∈ W) (r : ι → L) :
    ∃ c : k, ∀ i, 1 ≤ W.valuation (r i + algebraMap k L c) := by
  classical
  have hsub : ∀ i, ({c : k | W.valuation (r i + algebraMap k L c) < 1} : Set k).Subsingleton := by
    intro i c1 h1 c2 h2
    by_contra hne
    have hd : c1 - c2 ≠ 0 := sub_ne_zero.2 hne
    have hu : IsUnit (⟨algebraMap k L (c1 - c2), hW _⟩ : W) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap k L (c1 - c2)⁻¹, hW _⟩, Subtype.ext ?_⟩
      change algebraMap k L (c1 - c2) * algebraMap k L (c1 - c2)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hd, map_one]
    have h1v : W.valuation (algebraMap k L (c1 - c2)) = 1 := (W.valuation_eq_one_iff _).1 hu
    have heq : algebraMap k L (c1 - c2) =
        (r i + algebraMap k L c1) - (r i + algebraMap k L c2) := by
      rw [map_sub]; ring
    have hlt : W.valuation (algebraMap k L (c1 - c2)) < 1 := by
      rw [heq]
      exact lt_of_le_of_lt (W.valuation.map_sub _ _) (max_lt h1 h2)
    rw [h1v] at hlt
    exact lt_irrefl _ hlt
  have hfin : (⋃ i, ({c : k | W.valuation (r i + algebraMap k L c) < 1} : Set k)).Finite :=
    Set.finite_iUnion fun i => (hsub i).finite
  obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := k)).exists_notMem_finset hfin.toFinset
  refine ⟨c, fun i => ?_⟩
  by_contra h
  apply hc
  rw [Set.Finite.mem_toFinset, Set.mem_iUnion]
  exact ⟨i, not_le.1 h⟩

theorem prod_not_mem_of_one_le_valuation {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (W : ValuationSubring L)
    (x : ι → L) (h1 : ∀ i, 1 ≤ W.valuation (x i)) (i0 : ι) (h0 : x i0 ∉ W) :
    (∏ i, x i) ∉ W := by
  rw [← W.valuation_le_one_iff, not_le] at *
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  exact lt_of_lt_of_le h0 (le_mul_of_one_le_right' (Finset.one_le_prod' fun i _ => h1 i))

end Z
end PadicSections
