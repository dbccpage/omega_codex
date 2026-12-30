import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.FixedConstants

noncomputable section

namespace PadicSections
namespace G

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}
  {S : Finset (B.HPlace ka K)}

def GeometricElementAlgEquiv (g : hcGal ka K l S) (hg : hcActsAs ka K l S g 0) :
    hcProL ka K l S ≃ₐ[ConstantFieldCompositum₃ ka K] hcProL ka K l S :=
  { g.toRingEquiv with
    commutes' := fun c => Subtype.ext (aut_fixes_constantFieldCompositum g hg (c : AlgebraicClosure K) c.2
      (mem_hcM_of_mem_Kk _ c.2)) }

theorem exists_extension_to_proL (g : hcGal ka K l S) (hg : hcActsAs ka K l S g 0) :
    ∃ g' : proLGeometricGroup ka K l, ∀ (y : AlgebraicClosure K) (h' : y ∈ proL ka K l)
      (h : y ∈ hcM ka K l S), ((g' ⟨y, h'⟩ : proL ka K l) : AlgebraicClosure K) = g ⟨y, h⟩ := by
  have hle := hcProL_le_proL ka K l S
  have := normal_proL ka K l
  let R := IntermediateField.restrictAlgEquiv hle
  let χ : IntermediateField.restrict hle ≃ₐ[ConstantFieldCompositum₃ ka K] IntermediateField.restrict hle :=
    R.symm.trans ((GeometricElementAlgEquiv g hg).trans R)
  refine ⟨χ.liftNormal (proL ka K l), fun y h' h => ?_⟩
  have e := AlgEquiv.liftNormal_commutes χ (proL ka K l)
    ⟨⟨y, h'⟩, (IntermediateField.mem_restrict hle _).2 h⟩
  have e2 : (⟨y, h'⟩ : proL ka K l) = algebraMap (IntermediateField.restrict hle) (proL ka K l)
      ⟨⟨y, h'⟩, (IntermediateField.mem_restrict hle _).2 h⟩ := rfl
  have e3 : (⟨⟨y, h'⟩, (IntermediateField.mem_restrict hle _).2 h⟩ :
      IntermediateField.restrict hle) = R ⟨y, h⟩ := rfl
  rw [e2, e, e3]
  simp only [χ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rfl

end

end G
end PadicSections

end
