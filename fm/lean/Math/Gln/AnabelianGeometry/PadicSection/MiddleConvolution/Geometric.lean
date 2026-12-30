import Gln.AnabelianGeometry.PadicSection.Basic.Order
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.ClassicalTheorems
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Unramified

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

open scoped Cardinal

variable {p : ℕ} [Fact p.Prime] (X : Curve p)

theorem card_constants_le : #X.constants ≤ 𝔠 := (Cardinal.mk_subtype_le _).trans (card_le_continuum X)

scoped instance isAlgClosed_constants : IsAlgClosed X.constants := IsAlgClosure.isAlgClosed X.k

variable {X} in
abbrev constantsAlgebra {W : X.Cover} (h : X.geometric ≤ W) : Algebra X.constants W :=
  ((algebraMap X.constants X.Ω).codRestrict W fun a =>
    h (mem_geometric_of_isAlgebraic (mem_algebraicClosure_iff.1 a.2))).toAlgebra

scoped instance algebraGeometric : Algebra X.constants X.geometric := constantsAlgebra le_rfl

scoped instance towerGeometric : IsScalarTower X.constants X.geometric X.Ω := .of_algebraMap_eq' rfl

theorem isConstExt_geometric :
    IsConstExt X.k X.F X.constants X.geometric (algebraMap X.F X.geometric) where
  comm a := Subtype.ext (IsScalarTower.algebraMap_apply X.k X.F X.Ω a).symm
  free := by
    obtain ⟨t, ht, -⟩ := X.isCurve.finite
    refine ⟨t, fun h => ht ((isAlgebraic_algebraMap_iff (algebraMap X.F X.Ω).injective).1 ?_)⟩
    exact (h.algebraMap (A := X.Ω)).restrictScalars X.k
  top := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      exact IntermediateField.algebraMap_mem _ (⟨x, mem_algebraicClosure_iff.2 hx⟩ : X.constants)
    | algebraMap x => exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
    | add _ _ _ _ h h' => exact add_mem h h'
    | inv _ _ h => exact inv_mem h
    | mul _ _ _ _ h h' => exact mul_mem h h'

theorem isCurve_geometric : IsCurve X.constants X.geometric :=
  (constExt.curve _ _ _ _ _ X.isCurve (isConstExt_geometric X)).1

theorem two_le_genus_geometric : 2 ≤ genus X.constants X.geometric :=
  X.two_le_genus.trans (constExt.curve _ _ _ _ _ X.isCurve (isConstExt_geometric X)).2.1

variable {X}

theorem isPlace_comap_constants (W : X.Cover) [Algebra X.constants W] [IsScalarTower X.constants W X.Ω]
    {w : ValuationSubring X.Ω} : IsPlace X.constants (w.comap (algebraMap W X.Ω)) ↔ IsPlace X.k w := by
  rw [isPlace_comap_iff]
  exact ⟨fun h => ⟨h.ne, fun a => h.mem (algebraMap X.k _ a)⟩,
    fun h => ⟨h.ne, fun a => h.mem_of_isAlgebraic (mem_algebraicClosure_iff.1 a.2)⟩⟩

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
