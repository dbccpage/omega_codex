import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.SubfieldModelStatements

namespace PadicSections
namespace K

open Polynomial

section
variable (k F : Type) [Field k] [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]

private theorem algebraMap_ratFunc_mem_adjoin_X₄ (r : RatFunc k) :
    algebraMap (RatFunc k) F r ∈
      IntermediateField.adjoin k {algebraMap (RatFunc k) F RatFunc.X} := by
  let φ : RatFunc k →ₐ[k] F := IsScalarTower.toAlgHom k (RatFunc k) F
  have hR : φ.fieldRange = IntermediateField.adjoin k {algebraMap (RatFunc k) F RatFunc.X} := by
    rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map,
      Set.image_singleton]
    rfl
  rw [← hR]
  exact ⟨r, rfl⟩

end

theorem isFunField_of_finite_ratFunc : IsFunFieldOfFiniteOverRatFunc := by
  intro k F _ _ _ _ _ _ _
  set x : F := algebraMap (RatFunc k) F RatFunc.X with hx
  set E := IntermediateField.adjoin k ({x} : Set F) with hE
  have hmem : ∀ r : RatFunc k, algebraMap (RatFunc k) F r ∈ E := fun r => algebraMap_ratFunc_mem_adjoin_X₄ k F r
  refine ⟨?_, ⟨x, ?_, ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule (RatFunc k) F).FG)
    classical
    refine ⟨insert x s, ?_⟩
    set L := IntermediateField.adjoin k ((insert x s : Finset F) : Set F) with hL
    have hEL : E ≤ L := by
      rw [hE, hL]
      apply IntermediateField.adjoin.mono
      simp
    let Mo : Submodule (RatFunc k) F :=
      { carrier := L
        add_mem' := fun ha hb => L.add_mem ha hb
        zero_mem' := L.zero_mem
        smul_mem' := fun c y hy => by
          rw [Algebra.smul_def]
          exact L.mul_mem (hEL (hmem c)) hy }
    have hle : Submodule.span (RatFunc k) (s : Set F) ≤ Mo := by
      rw [Submodule.span_le]
      intro w hw
      exact IntermediateField.subset_adjoin k _ (by simp [hw])
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Submodule.span (RatFunc k) (s : Set F) := by rw [hs]; trivial
    exact hle hz
  · rw [hx, transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective]
    exact RatFunc.transcendental_X
  · let f : RatFunc k →+* E := (algebraMap (RatFunc k) F).codRestrict E.toSubfield hmem
    let _ : Algebra (RatFunc k) E := f.toAlgebra
    have : IsScalarTower (RatFunc k) E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Algebra.IsAlgebraic.tower_top (K := RatFunc k) E
  · intro a ha
    have hdeg := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral)
    obtain ⟨c, hc⟩ := RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one k a hdeg)
    exact ⟨c, hc⟩

end K
end PadicSections
