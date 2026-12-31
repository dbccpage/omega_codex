import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.Defs

noncomputable section

namespace PadicSections
namespace G

theorem isClosed_fixingSubgroup_of_isIntegral {k L : Type*} [Field k] [Field L] [Algebra k L]
    [Algebra.IsIntegral k L] (E : IntermediateField k L) :
    IsClosed (E.fixingSubgroup : Set (L ≃ₐ[k] L)) := by
  have hEq : (E.fixingSubgroup : Set (L ≃ₐ[k] L)) =
      ⋂ x ∈ E, ((IntermediateField.adjoin k {x}).fixingSubgroup : Set (L ≃ₐ[k] L)) := by
    ext σ
    simp only [SetLike.mem_coe, Set.mem_iInter, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx y hy
      exact h y (IntermediateField.adjoin_simple_le_iff.mpr hx hy)
    · intro h x hx
      exact h x hx x (IntermediateField.mem_adjoin_simple_self k x)
  rw [hEq]
  refine isClosed_biInter fun x _ => ?_
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := k) x)
  exact IntermediateField.fixingSubgroup_isClosed _

theorem rc2Sub_holds : PadicSections.G.Rc2Sub := by
  intro p l _ K _ D e1 t m' b q hq
  have hq0 := Set.mem_iInter₂.mp hq ∅ Set.finite_empty
  have hsub : closure {q : HE.GK K × HE.RatFuncZModGaloisGroup p | q.1 ∈ HE.GLa l D m' b ∧
      q.2 ∈ HE.ConstantsFixingSubgroup₂ p D e1 (HE.LevelConstants p l D m' b) ∧ ∃ u ∈ D.PL, HE.below u ∉ (∅ : Set _) ∧
      ∃ n, HE.CPartner p D e1 t (HE.LevelConstants p l D m' b) q.1 u n q.2} ⊆
      (HE.GLa l D m' b : Set (HE.GK K)) ×ˢ (HE.ConstantsFixingSubgroup₂ p D e1 (HE.LevelConstants p l D m' b) : Set (HE.RatFuncZModGaloisGroup p)) :=
    closure_minimal (fun q hq => ⟨hq.1, hq.2.1⟩)
      ((isClosed_fixingSubgroup_of_isIntegral _).prod (isClosed_fixingSubgroup_of_isIntegral _))
  exact hsub hq0

end G
end PadicSections

end
