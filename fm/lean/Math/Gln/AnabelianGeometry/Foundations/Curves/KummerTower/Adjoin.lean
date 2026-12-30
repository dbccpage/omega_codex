import Mathlib

namespace PadicSections
namespace G

theorem adjoin_root_eq_top_of_tower {F E₁ E : Type*} [Field F] [Field E₁] [Field E] [Algebra F E₁]
    [Algebra E₁ E] [Algebra F E] [IsScalarTower F E₁ E] (y : E) (g : E₁) (l : ℕ)
    (hy : y ^ l = algebraMap E₁ E g) (h1 : Algebra.adjoin F {g} = ⊤)
    (h2 : Algebra.adjoin E₁ {y} = ⊤) : Algebra.adjoin F {y} = ⊤ := by
  have hS : ∀ h : E₁, algebraMap E₁ E h ∈ Algebra.adjoin F {y} := by
    intro h
    have hT : Algebra.adjoin F {g} ≤
        (Algebra.adjoin F {y}).comap (IsScalarTower.toAlgHom F E₁ E) := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, Subalgebra.mem_comap,
        IsScalarTower.coe_toAlgHom', ← hy]
      have hy1 : y ∈ Algebra.adjoin F {y} := Algebra.subset_adjoin (Set.mem_singleton y)
      exact Subalgebra.pow_mem _ hy1 l
    have hh : h ∈ Algebra.adjoin F {g} := by rw [h1]; exact Algebra.mem_top
    have := hT hh
    rw [Subalgebra.mem_comap, IsScalarTower.coe_toAlgHom'] at this
    exact this
  rw [eq_top_iff]
  intro w hw'
  clear hw'
  have hw : w ∈ Algebra.adjoin E₁ {y} := by rw [h2]; exact Algebra.mem_top
  induction hw using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact hS r
  | add x z _ _ hx hz => exact add_mem hx hz
  | mul x z _ _ hx hz => exact mul_mem hx hz

theorem adjoin_eq_top_and_natDegree_minpoly_eq_finrank {K L : Type*} [Field K] [Field L] [Algebra K L] (x : L)
    (hg : Algebra.adjoin K {x} = ⊤) (hfin : FiniteDimensional K L) :
    IntermediateField.adjoin K {x} = ⊤ ∧
      (minpoly K x).natDegree = Module.finrank K L := by
  have hint : IsIntegral K x := IsIntegral.of_finite K x
  have hle : Algebra.adjoin K {x} ≤ (IntermediateField.adjoin K {x}).toSubalgebra :=
    IntermediateField.algebra_adjoin_le_adjoin K {x}
  have htop : IntermediateField.adjoin K {x} = ⊤ := by
    rw [eq_top_iff]; intro z _
    have : z ∈ Algebra.adjoin K {x} := by rw [hg]; exact Algebra.mem_top
    exact hle this
  refine ⟨htop, ?_⟩
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint]

end G
end PadicSections
