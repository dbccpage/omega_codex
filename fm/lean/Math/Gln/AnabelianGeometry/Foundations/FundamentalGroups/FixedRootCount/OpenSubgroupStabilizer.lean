import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.GaloisCorrespondence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupFiniteIndex

open IntermediateField

namespace PadicSections
namespace G

variable {F A : Type} [Field F] [Field A] [Algebra F A]

theorem exists_separable_stabilizer_eq [IsAlgClosed A] [Algebra.IsAlgebraic F A]
    (C : Subgroup (A ≃ₐ[F] A)) (hC : IsOpen (C : Set (A ≃ₐ[F] A))) :
    ∃ β : A, IsSeparable F β ∧ ∀ σ : A ≃ₐ[F] A, σ β = β ↔ σ ∈ C := by
  obtain ⟨E, hEf, hEn, hEC⟩ := exists_normal_fixingSubgroup_le C hC
  set S := separableFixedField C with hS
  have hfd : FiniteDimensional F S := separableFixedField_fd E hEC
  have hsep : Algebra.IsSeparable F S := by
    constructor
    intro x
    apply CompatibilityTheory.IsSeparable.of_algHom S.val
    exact ((mem_sepFix).1 x.2).2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F S
  refine ⟨(α : A), ((mem_sepFix).1 α.2).2, fun σ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · apply fixing_le E hEC
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h1 : F⟮(α : A)⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
      rw [IntermediateField.adjoin_simple_le_iff]
      rintro ⟨τ, k, rfl⟩
      show (σ ^ k) (α : A) = α
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [zpow_add_one, AlgEquiv.mul_apply, h, ih]
      | pred n ih =>
        rw [zpow_sub_one, AlgEquiv.mul_apply]
        have : σ⁻¹ (α : A) = α := by
          conv_lhs => rw [← h]
          simp
        rw [this, ih]
    have h2 : x ∈ F⟮(α : A)⟯ := by
      have hx' : (⟨x, hx⟩ : S) ∈ F⟮α⟯ := by rw [hα]; trivial
      have : x ∈ (F⟮α⟯).map S.val := (IntermediateField.mem_map _).2 ⟨_, hx', rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at this
      exact this
    exact (IntermediateField.mem_fixedField_iff _ _).1 (h1 h2) σ (Subgroup.mem_zpowers σ)
  · exact ((mem_sepFix).1 α.2).1 σ h

end G
end PadicSections
