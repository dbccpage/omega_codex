import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerIsomorphism.Reduction

noncomputable section

namespace PadicSections
namespace G

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

private theorem isIntegral_maximalProLExtension (hA : Algebra.IsAlgebraic L A) (x : maximalProLExtension k L A l) :
    IsIntegral L x :=
  (IntermediateField.coe_isIntegral_iff).1 (hA.isAlgebraic (x : A)).isIntegral

def minpolyRootsInTower (x : maximalProLExtension k L A l) : Set (maximalProLExtension k L A l) :=
  ((minpoly L x).rootSet (maximalProLExtension k L A l) : Set (maximalProLExtension k L A l))

private theorem mem_minpolyRootsInTower_iff (hA : Algebra.IsAlgebraic L A) {x y : maximalProLExtension k L A l} :
    y ∈ minpolyRootsInTower x ↔ Polynomial.aeval y (minpoly L x) = 0 :=
  Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (isIntegral_maximalProLExtension hA x))

def minpolyRootFixer (x : maximalProLExtension k L A l) : Subgroup (fullTowerGaloisGroup k L A l) where
  carrier := {g | ∀ y ∈ minpolyRootsInTower x, g y = y}
  mul_mem' := by
    intro g h hg hh y hy
    show g (h y) = y
    rw [hh y hy, hg y hy]
  one_mem' := by
    intro y _
    rfl
  inv_mem' := by
    intro g hg y hy
    show g.symm y = y
    rw [AlgEquiv.symm_apply_eq]
    exact (hg y hy).symm

private theorem minpolyRootFixer_normal (hA : Algebra.IsAlgebraic L A) (x : maximalProLExtension k L A l) :
    (minpolyRootFixer x).Normal := by
  constructor
  intro h hh g y hy
  have hy' : g.symm y ∈ minpolyRootsInTower x := by
    rw [mem_minpolyRootsInTower_iff hA] at hy ⊢
    have e : Polynomial.aeval (g.symm y) (minpoly L x) =
        g.symm (Polynomial.aeval y (minpoly L x)) :=
      Polynomial.aeval_algHom_apply (g.symm : fullTowerGaloisGroup k L A l).toAlgHom y (minpoly L x)
    rw [e, hy, map_zero]
  show g (h (g.symm y)) = y
  rw [hh (g.symm y) hy']
  exact g.apply_symm_apply y

private theorem isOpen_minpolyRootFixer (hA : Algebra.IsAlgebraic L A) (x : maximalProLExtension k L A l) :
    IsOpen ((minpolyRootFixer x : Subgroup (fullTowerGaloisGroup k L A l)) : Set (fullTowerGaloisGroup k L A l)) := by
  have hfin : (minpolyRootsInTower x).Finite := (minpoly L x).rootSet_finite (maximalProLExtension k L A l)
  have : Finite (minpolyRootsInTower x) := hfin.to_subtype
  have : FiniteDimensional L (IntermediateField.adjoin L (minpolyRootsInTower x)) :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => isIntegral_maximalProLExtension hA y)
  refine Subgroup.isOpen_mono ?_
    (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin L (minpolyRootsInTower x)))
  intro g hg y hy
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg
  exact hg y (IntermediateField.subset_adjoin L _ hy)

end

theorem towerCoveredByLayers_holds : TowerCoveredByLayers := by
  intro k L A _ _ _ _ _ l hA x
  refine ⟨minpolyRootFixer x, isOpen_minpolyRootFixer hA x, minpolyRootFixer_normal hA x, ?_⟩
  rintro ⟨g, hg⟩
  exact hg x ((mem_minpolyRootsInTower_iff hA).2 (minpoly.aeval L x))

end G
end PadicSections

end
