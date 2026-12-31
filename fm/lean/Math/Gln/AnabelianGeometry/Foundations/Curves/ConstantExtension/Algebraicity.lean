import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Tower

noncomputable section

namespace PadicSections
namespace G

open B

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem constExtFunField_up (a : ConstantFieldCompositum₃ ka K) :
    letI := constantExtensionAlgebra ka K
    IsAlgebraic (closureConstantSubfield ka K) a → IsAlgebraic (closureConstantSubfield ka K) (a : AlgebraicClosure K) := by
  letI := constantExtensionAlgebra ka K
  intro h
  exact h.ringHom_of_comp_eq (S := closureConstantSubfield ka K) (B := AlgebraicClosure K) (RingHom.id _)
    (algebraMap (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K)) (fun _ _ h => h) (by ext c; rfl)

theorem constExtFunField_closed (a : ConstantFieldCompositum₃ ka K) :
    letI := constantExtensionAlgebra ka K
    IsAlgebraic (closureConstantSubfield ka K) a → a ∈ Set.range (algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) := by
  letI := constantExtensionAlgebra ka K
  intro h
  have h1 := isAlgebraic_base_of_isAlgebraic_constants ka K (constExtFunField_up ka K a h)
  have h2 : (a : AlgebraicClosure K) ∈ (algebraicClosure ka (AlgebraicClosure K) : Set _) :=
    mem_algebraicClosure_iff.2 h1
  rw [← coe_closureConstantSubfield_eq_algebraicClosure] at h2
  exact ⟨⟨_, h2⟩, rfl⟩

theorem constantExtension_transcendental (x : K) (hx : Transcendental ka x) :
    letI := constantExtensionAlgebra ka K
    Transcendental (closureConstantSubfield ka K) (algebraMap K (ConstantFieldCompositum₃ ka K) x) := by
  letI := constantExtensionAlgebra ka K
  intro h
  have h1 := isAlgebraic_base_of_isAlgebraic_constants ka K (constExtFunField_up ka K _ h)
  apply hx
  have h3 : IsAlgebraic ka (algebraMap K (AlgebraicClosure K) x) := h1
  exact (isAlgebraic_algebraMap_iff (algebraMap K (AlgebraicClosure K)).injective).1 h3

end

end G
end PadicSections

end

namespace PadicSections
namespace G

open B

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem algebraMap_algebraMap_mem_constants (c : ka) :
    algebraMap K (AlgebraicClosure K) (algebraMap ka K c) ∈ closureConstantSubfield ka K := by
  haveI := Fintype.ofFinite ka
  refine Subfield.subset_closure ⟨1, le_rfl, ?_⟩
  rw [pow_one, ← map_pow, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem isAlgebraic_algebraMap_of_constants_le (x : K) (hK : Algebra.IsAlgebraic (IntermediateField.adjoin ka {x}) K)
    (F' : Subfield (AlgebraicClosure K)) (hc : closureConstantSubfield ka K ≤ F')
    (hx : algebraMap K (AlgebraicClosure K) x ∈ F') (k : K) :
    IsAlgebraic F' (algebraMap K (AlgebraicClosure K) k) := by
  let C : IntermediateField ka K :=
    (F'.comap (algebraMap K (AlgebraicClosure K))).toIntermediateField
      (fun c => hc (algebraMap_algebraMap_mem_constants ka K c))
  have hle : IntermediateField.adjoin ka {x} ≤ C :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hx)
  let f : IntermediateField.adjoin ka {x} →+* F' :=
    ((algebraMap K (AlgebraicClosure K)).comp (IntermediateField.adjoin ka {x}).val.toRingHom).codRestrict
      F' (fun z => hle z.2)
  exact (hK.1 k).ringHom_of_comp_eq f (algebraMap K (AlgebraicClosure K)) f.injective (by ext z; rfl)

end

end G
end PadicSections
