import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.SubgroupCorrespondence.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois

namespace PadicSections
namespace G

section P2
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem isClosed_geometricSubgroup₃ :
    IsClosed ((Delta ka K l : Subgroup (Gal ka K l)) : Set (Gal ka K l)) := by
  haveI : IsGalois K (M ka K l) := ksGalois l ka K
  haveI : Algebra.IsIntegral K (M ka K l) := inferInstance
  have e : ((Delta ka K l : Subgroup (Gal ka K l)) : Set (Gal ka K l)) =
      ⋂ x ∈ {x : M ka K l | (x : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K)},
        (MulAction.stabilizer (Gal ka K l) x : Set (Gal ka K l)) := by
    ext g
    simp only [Set.mem_iInter, SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_setOf_eq,
      AlgEquiv.smul_def]
    exact Iff.rfl
  rw [e]
  exact isClosed_biInter fun x _ =>
    Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral x)

theorem isClosed_of_isOpenSub_or_isOpenInfGeometric (S : Subgroup (Gal ka K l)) (hS : IsOpenSub S ∨ IsOpenInfGeometric S) :
    IsClosed (S : Set (Gal ka K l)) := by
  rcases hS with h | ⟨H, hH, rfl⟩
  · exact Subgroup.isClosed_of_isOpen S h
  · rw [Subgroup.coe_inf]
    exact (Subgroup.isClosed_of_isOpen H hH).inter isClosed_geometricSubgroup₃

theorem fixingSubgroup_fixedField_of_isClosed (S : Subgroup (Gal ka K l)) (hS : IsClosed (S : Set (Gal ka K l))) :
    (Fix S).fixingSubgroup = S := by
  haveI : IsGalois K (M ka K l) := ksGalois l ka K
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨S, hS⟩

end P2

theorem kcFix : LevelFixedFieldGaloisCorrespondence := by
  intro l ka K _ _ _ _ S hS
  have hSc := isClosed_of_isOpenSub_or_isOpenInfGeometric S hS
  refine ⟨fixingSubgroup_fixedField_of_isClosed S hSc, fun T hT => ?_⟩
  constructor
  · intro h
    have := IntermediateField.fixingSubgroup_antitone h
    rwa [fixingSubgroup_fixedField_of_isClosed S hSc, fixingSubgroup_fixedField_of_isClosed T (isClosed_of_isOpenSub_or_isOpenInfGeometric T hT)] at this
  · intro h
    exact IntermediateField.fixedField_antitone h

theorem kcDeg : OpenSubgroupFixedFieldDegree := by
  intro l ka K _ _ _ _ H hH
  haveI : IsGalois K (M ka K l) := ksGalois l ka K
  have hf := fixingSubgroup_fixedField_of_isClosed H (Subgroup.isClosed_of_isOpen H hH)
  have hO : IsOpen (Fix H).fixingSubgroup.carrier := by
    rw [hf]
    exact hH
  haveI : FiniteDimensional K (Fix H) := (InfiniteGalois.isOpen_iff_finite _).1 hO
  refine ⟨inferInstance, ?_⟩
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, hf]

end G
end PadicSections
