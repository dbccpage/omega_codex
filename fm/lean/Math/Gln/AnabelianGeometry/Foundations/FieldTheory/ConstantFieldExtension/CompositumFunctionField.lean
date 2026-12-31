import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.CompositumGenerators

noncomputable section

namespace PadicSections
namespace G

open HE

section
variable {K : Type} [Field K]

theorem closureConstantField_compositum_first (p : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] :
    ClosureConstantField (K := K) p = closureConstantSubfield ka K := by
  unfold ClosureConstantField closureConstantSubfield
  rw [kSet_eq_coe_constants p ka]

theorem closureConstantField_compositum_second (p : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] :
    ClosureConstantField (K := K) p ≤ (ConstantFieldCompositum₃ ka K).toSubfield := by
  rw [closureConstantField_compositum_first p ka]; exact glCst_le ka K

theorem functionFieldOverConstants_kkL (p : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p]
    (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L) (hKL : ∀ a : K, algebraMap K (Cl K) a ∈ L) :
    (ConstantFieldCompositum₃ ka K).toSubfield ≤ L := by
  rw [ConstantFieldCompositum₃, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
  rintro y (⟨c, rfl⟩ | hy)
  · exact hKL c
  · apply hL; rw [closureConstantField_compositum_first p ka]; exact Subfield.subset_closure hy

theorem isFunField_congr_subfield {X : Type} [Field X] {F : Type} [Field F] {s t : Subfield X}
    (h : s = t) (i : s →+* F) (j : t →+* F) (hij : ∀ c : s, i c = j ⟨c, h ▸ c.2⟩)
    (H : @B.IsFunField s F _ _ i.toAlgebra) : @B.IsFunField t F _ _ j.toAlgebra := by
  subst h
  have e : i = j := RingHom.ext fun c => hij c
  subst e
  exact H

theorem isFunField_closureConstantField_compositum (p : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (hK : B.IsFunField ka K) :
    @B.IsFunField (ClosureConstantField (K := K) p) (ConstantFieldCompositum₃ ka K) _ _
      (Subfield.inclusion (closureConstantField_compositum_second (K := K) p ka)).toAlgebra :=
  isFunField_congr_subfield (closureConstantField_compositum_first p ka).symm (Subfield.inclusion (glCst_le ka K))
    (Subfield.inclusion (closureConstantField_compositum_second (K := K) p ka)) (fun _ => Subtype.ext rfl)
    (constantExtension_isFunField ka K hK)

end

end G
end PadicSections

end
