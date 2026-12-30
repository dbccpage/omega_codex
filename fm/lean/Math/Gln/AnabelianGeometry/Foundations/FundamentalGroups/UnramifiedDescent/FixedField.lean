import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedDescent.MaximalProLGalois

noncomputable section

namespace PadicSections
namespace G

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
  (S : Finset (B.HPlace ka K))

theorem mem_hcProL_iff_fixed (x : proL ka K l) :
    (x : AlgebraicClosure K) ∈ hcProL ka K l S ↔
      ∀ g : proLGeometricGroup ka K l, (∀ (y : AlgebraicClosure K) (h' : y ∈ proL ka K l),
        y ∈ hcProL ka K l S → ((g ⟨y, h'⟩ : proL ka K l) : AlgebraicClosure K) = y) →
        g x = x := by
  have := isGalois_proL ka K l
  have hle := hcProL_le_proL ka K l S
  have key := InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.restrict hle)
  constructor
  · intro hx g hg
    exact Subtype.ext (hg x x.2 hx)
  · intro h
    have hx : x ∈ IntermediateField.fixedField (IntermediateField.restrict hle).fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hgm
      apply h g
      intro y h' hy
      have e := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgm ⟨y, h'⟩
        ((IntermediateField.mem_restrict hle _).2 hy)
      rw [e]
    rw [key] at hx
    exact (IntermediateField.mem_restrict hle _).1 hx

theorem apply_mem_hcProL (g : proLGeometricGroup ka K l) (y : AlgebraicClosure K) (h' : y ∈ proL ka K l)
    (h : y ∈ hcProL ka K l S) :
    ((g ⟨y, h'⟩ : proL ka K l) : AlgebraicClosure K) ∈ hcProL ka K l S := by
  have hle := hcProL_le_proL ka K l S
  have := normal_hcProL ka K l S
  have : Normal (ConstantFieldCompositum₃ ka K) (IntermediateField.restrict hle) :=
    Normal.of_algEquiv (IntermediateField.restrictAlgEquiv hle)
  have e := AlgEquiv.restrictNormal_commutes g (IntermediateField.restrict hle)
    ⟨⟨y, h'⟩, (IntermediateField.mem_restrict hle _).2 h⟩
  have e2 : (g ⟨y, h'⟩ : proL ka K l) = algebraMap (IntermediateField.restrict hle) (proL ka K l)
      (g.restrictNormal (IntermediateField.restrict hle)
        ⟨⟨y, h'⟩, (IntermediateField.mem_restrict hle _).2 h⟩) := by
    rw [e]; rfl
  have hm : (g ⟨y, h'⟩ : proL ka K l) ∈ IntermediateField.restrict hle := by
    rw [e2, IntermediateField.algebraMap_apply]
    exact SetLike.coe_mem _
  exact (IntermediateField.mem_restrict hle _).1 hm

end

end G
end PadicSections

end
