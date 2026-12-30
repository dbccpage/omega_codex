import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.Defs

noncomputable section

namespace PadicSections
namespace G

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
  (S : Finset (B.HPlace ka K))

theorem hcProL_le_proL : hcProL ka K l S ≤ proL ka K l :=
  iSup_le fun E => le_iSup (fun E : {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
      FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
        ∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a} => E.1) ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1⟩

theorem normal_hcProL : Normal (ConstantFieldCompositum₃ ka K) (hcProL ka K l S) := by
  have : ∀ E : {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
      FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
        (∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a) ∧ hcUnramOff ka K S E},
      Normal (ConstantFieldCompositum₃ ka K) E.1 := fun E => E.2.2.1.to_normal
  unfold hcProL
  infer_instance

theorem normal_proL : Normal (ConstantFieldCompositum₃ ka K) (proL ka K l) := by
  have : ∀ E : {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
      FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
        ∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a},
      Normal (ConstantFieldCompositum₃ ka K) E.1 := fun E => E.2.2.1.to_normal
  unfold proL
  infer_instance

theorem isSeparable_proL : Algebra.IsSeparable (ConstantFieldCompositum₃ ka K) (proL ka K l) := by
  rw [← le_separableClosure_iff]
  exact iSup_le fun E => by
    have : Algebra.IsSeparable (ConstantFieldCompositum₃ ka K) E.1 := E.2.2.1.to_isSeparable
    exact le_separableClosure _ _ _

theorem isGalois_proL : IsGalois (ConstantFieldCompositum₃ ka K) (proL ka K l) := by
  have := normal_proL ka K l
  have := isSeparable_proL ka K l
  exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩

end

end G
end PadicSections

end
