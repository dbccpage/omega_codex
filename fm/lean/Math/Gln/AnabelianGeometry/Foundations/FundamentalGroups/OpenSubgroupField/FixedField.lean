import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.NonNormalStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisTheory.OpenSubgroupFixedFields
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FixedFieldFixing
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.SeparableFixedField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.FunctionField
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.PicardTransport

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupFixedField₄

open IntermediateField

theorem finiteDimensional_fixedField_of_isOpen₃ {K : Type} [Field K] (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K))) :
    FiniteDimensional K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) := by
  obtain ⟨E0, hE0f, hE0⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) _).1 (hO.mem_nhds H.one_mem)
  have hle : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H ≤ E0 := separableFixedField_le (U := H) E0 hE0
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

theorem isSeparable_fixedField_subgroup {K : Type} [Field K] (H : Subgroup (HE.GK K)) :
    Algebra.IsSeparable K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) :=
  (le_separableClosure_iff K (HE.Cl K) (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)).1 inf_le_right

theorem fixingSubgroup_fixedField_of_isOpen₂ {K : Type} [Field K] (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K))) :
    (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H).fixingSubgroup = H := by
  apply le_antisymm
  · intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    exact mem_of_fixes_separableFixedField H hO σ (fun x hx => hσ x hx)
  · intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (mem_fixedField_iff H x).1 (hx.1) σ hσ

theorem exists_finite_isFunField_of_isOpen (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] (hK : B.IsFunField ka K) (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K))) :
    ∃ ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H), Finite ka' ∧ B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) := by
  have : Fact p.Prime := ⟨hp⟩
  have := finiteDimensional_fixedField_of_isOpen₃ H hO
  obtain ⟨F, _, _, _, _, hF⟩ := finiteExtensionIsFunctionField_holds p ka K hK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) inferInstance
  let f : F →+* OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H := algebraMap F (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)
  let ψ : F ≃+* f.fieldRange := RingEquiv.ofBijective f.rangeRestrictField
    ⟨fun a b h => f.injective (congrArg Subtype.val h), by
      rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hy
      exact ⟨a, rfl⟩⟩
  refine ⟨f.fieldRange, Finite.of_equiv F ψ.toEquiv, ?_⟩
  exact ConstantFieldTransport.isFunField ψ (fun a => rfl) hF

theorem fixedField_open_subgroup_isFunctionField : OpenSubgroupUniqueness.OpenSubgroupFieldIsFunctionField := by
  intro p ka K _ _ _ _ _ hK H hO
  have hp : p.Prime := CharP.char_is_prime ka p
  exact ⟨finiteDimensional_fixedField_of_isOpen₃ H hO, isSeparable_fixedField_subgroup H, fixingSubgroup_fixedField_of_isOpen₂ H hO, exists_finite_isFunField_of_isOpen p hp ka K hK H hO⟩

theorem fixedField_open_normal_isFunctionField : OpenSubgroupUniqueness.HyperbolicSectionFirstStatement := by
  intro p ka K _ _ _ _ _ hK H hO hN
  obtain ⟨h1, h2, h3, h4⟩ := fixedField_open_subgroup_isFunctionField p ka K hK H hO
  exact ⟨h1, (OpenNormalFixedField.fixSep H hO hN).2.1, h3, h4⟩

end OpenSubgroupFixedField₄
end G
end PadicSections
