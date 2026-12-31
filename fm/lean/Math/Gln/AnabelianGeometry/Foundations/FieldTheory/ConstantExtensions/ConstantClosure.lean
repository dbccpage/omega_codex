import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.ConstantsAsFixedPoints
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PicardTorsionBound.InjectivityReduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem constClosureIso_holds : ConstClosureIso := by
  intro p hp ka K _ _ _ _ _ hK f K1 hCE hfd hKN ka1 _ _ _ _ hK1
  letI := constantExtensionAlgebra ka1 K1
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  haveI : Algebra.IsAlgebraic K1 (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) K1
  haveI : IsAlgClosure K1 (HE.Cl K) := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosure K1 ≃ₐ[K1] HE.Cl K := IsAlgClosure.equiv K1 (AlgebraicClosure K1) (HE.Cl K)
  have hC : φ '' constSet ka1 (AlgebraicClosure K1) = HE.kSet (K := K) p := by
    rw [← constSet_eq_kSet p ka1 K]
    ext y
    simp only [Set.mem_image, constSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨n, hn, hx⟩, rfl⟩
      exact ⟨n, hn, by rw [← map_pow, hx]⟩
    · rintro ⟨n, hn, hy⟩
      refine ⟨φ.symm y, ⟨n, hn, ?_⟩, φ.apply_symm_apply y⟩
      rw [← map_pow, hy]
  have hKs : ∀ z : HE.Cl K, z ∈ ClosureConstantField (K := K) p ↔ φ.symm z ∈ closureConstantSubfield ka1 K1 := by
    intro z
    have h1 : (closureConstantSubfield ka1 K1).map (φ.toRingEquiv.toRingHom) = ClosureConstantField (K := K) p := by
      rw [closureConstantSubfield, RingHom.map_field_closure]
      exact congrArg Subfield.closure hC
    rw [← h1, Subfield.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨_, h, by simp⟩
  have hF : ∀ z : HE.Cl K, z ∈ constantExtensionSubfield p K ↔ φ.symm z ∈ ConstantFieldCompositum₃ ka1 K1 := by
    intro z
    have h1 : (ConstantFieldCompositum₃ ka1 K1).map φ.toAlgHom = IntermediateField.adjoin K1 (HE.kSet (K := K) p) := by
      rw [ConstantFieldCompositum₃, IntermediateField.adjoin_map]
      exact congrArg _ hC
    have h2 : (IntermediateField.adjoin K1 (HE.kSet (K := K) p)).toSubfield = constantExtensionSubfield p K := by
      rw [IntermediateField.adjoin_toSubfield]
      apply le_antisymm
      · rw [Subfield.closure_le]
        rintro x (⟨a, rfl⟩ | hx)
        · exact hKN _ a.2
        · exact constantExtensionSubfield_k p K (Subfield.subset_closure hx)
      · rw [constantExtensionSubfield, Subfield.closure_le]
        rintro x (⟨a, rfl⟩ | hx)
        · exact Subfield.subset_closure (Or.inl ⟨⟨_, K1.algebraMap_mem a⟩, rfl⟩)
        · have : ClosureConstantField (K := K) p ≤
              Subfield.closure (Set.range (algebraMap K1 (HE.Cl K)) ∪ HE.kSet (K := K) p) :=
            Subfield.closure_mono Set.subset_union_right
          exact this hx
    have h3 : z ∈ constantExtensionSubfield p K ↔ z ∈ (ConstantFieldCompositum₃ ka1 K1).map φ.toAlgHom := by
      rw [h1, ← h2]; rfl
    rw [h3, IntermediateField.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨_, h, by simp⟩
  let eK : closureConstantSubfield ka1 K1 ≃+* ClosureConstantField (K := K) p :=
    { toFun := fun x => ⟨φ x.1, (hKs _).2 (by simpa using x.2)⟩
      invFun := fun y => ⟨φ.symm y.1, (hKs _).1 y.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  let eF : ConstantFieldCompositum₃ ka1 K1 ≃+* constantExtensionSubfield p K :=
    { toFun := fun x => ⟨φ x.1, (hF _).2 (by simpa using x.2)⟩
      invFun := fun y => ⟨φ.symm y.1, (hF _).1 y.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  exact ⟨eK, eF, fun c => Subtype.ext rfl⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
