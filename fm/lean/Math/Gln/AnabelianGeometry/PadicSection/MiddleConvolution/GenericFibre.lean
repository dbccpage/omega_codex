import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.SelfProduct
import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.ExtensionOfPlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} (S : Square X)

def genericFibre : IntermediateField S.F S.Ω := .adjoin S.F (Set.range S.left)

@[reducible] def leftAlgebra : Algebra X.Ω S.Ω := S.left.toAlgebra

theorem left_mem_genericFibre (a : X.Ω) : S.left a ∈ S.genericFibre :=
  IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩

theorem right_mem_genericFibre {a : X.Ω} (ha : a ∈ (⊥ : X.Cover)) : S.right a ∈ S.genericFibre := by
  obtain ⟨b, hb⟩ := S.range.ge (Subfield.subset_closure (.inr ⟨a, ha, rfl⟩))
  exact hb ▸ S.genericFibre.algebraMap_mem b

instance algebraGenericFibre : Algebra X.Ω S.genericFibre :=
  (S.left.codRestrict S.genericFibre S.left_mem_genericFibre).toAlgebra

def toGenericFibre : X.F →+* S.genericFibre :=
  (S.right.comp (algebraMap X.F X.Ω)).codRestrict S.genericFibre fun a =>
    S.right_mem_genericFibre (IntermediateField.algebraMap_mem _ a)

theorem isConstExt_genericFibre : IsConstExt X.k X.F X.Ω S.genericFibre S.toGenericFibre where
  comm a := Subtype.ext <| by
    change S.right (algebraMap X.F X.Ω _) = S.left _
    rw [← IsScalarTower.algebraMap_apply, S.agree _ (isAlgebraic_algebraMap a)]
  free := by
    obtain ⟨t, ht, -⟩ := X.isCurve.finite
    refine ⟨t, fun h => ht ?_⟩
    obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one X.Ω _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    exact (isAlgebraic_algebraMap_iff (algebraMap X.F X.Ω).injective).1
      (S.swap.independent _ a (congrArg Subtype.val ha).symm)
  top := by
    set E := IntermediateField.adjoin X.Ω (Set.range S.toGenericFibre)
    let E' := E.toSubfield.map (algebraMap S.genericFibre S.Ω)
    have hl (a : X.Ω) : S.left a ∈ E' := ⟨_, E.algebraMap_mem a, rfl⟩
    have hF : (algebraMap S.F S.Ω).fieldRange ≤ E' := by
      rw [S.range, Subfield.closure_le]
      rintro _ (⟨a, -, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
      · exact hl a
      · exact ⟨_, IntermediateField.subset_adjoin X.Ω _ ⟨a, rfl⟩, rfl⟩
    refine top_unique fun x _ => ?_
    obtain ⟨y, hy, e⟩ := IntermediateField.adjoin_le_subfield S.F (Set.range S.left) (K := E') hF
      (Set.range_subset_iff.2 hl) x.2
    exact (Subtype.ext e : y = x) ▸ hy

theorem isCurve_genericFibre : IsCurve X.Ω S.genericFibre :=
  (constExt.curve _ _ _ _ _ X.isCurve S.isConstExt_genericFibre).1

variable {S} in
theorem mem_fixingSubgroup_genericFibre {g : S.Galois} :
    g ∈ S.genericFibre.fixingSubgroup ↔ S.fst g = 1 := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => AlgEquiv.ext fun a => S.left.injective ?_, fun h => ?_⟩
  · exact (S.left_fst g a).trans (h _ (S.left_mem_genericFibre a))
  · refine (IntermediateField.forall_mem_adjoin_smul_eq_self_iff S.F g).2 ?_
    rintro _ ⟨a, rfl⟩
    rw [AlgEquiv.smul_def, ← S.left_fst, h, AlgEquiv.one_apply]

end MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
