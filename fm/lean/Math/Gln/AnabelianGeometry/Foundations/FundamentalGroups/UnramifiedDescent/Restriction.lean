import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedDescent.FixedField

noncomputable section

namespace PadicSections
namespace G

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}
  {S : Finset (B.HPlace ka K)}

theorem mem_proL_of_mem_hcM {y : AlgebraicClosure K} (h : y ∈ hcM ka K l S) : y ∈ proL ka K l :=
  hcProL_le_proL ka K l S h

def RestrictUnramifiedOffS (g : proLGeometricGroup ka K l) : hcGal ka K l S where
  toFun y := ⟨g ⟨y, mem_proL_of_mem_hcM y.2⟩, apply_mem_hcProL ka K l S g y _ y.2⟩
  invFun y := ⟨g.symm ⟨y, mem_proL_of_mem_hcM y.2⟩, apply_mem_hcProL ka K l S g.symm y _ y.2⟩
  left_inv y := by
    apply Subtype.ext
    have h := congrArg Subtype.val (g.symm_apply_apply ⟨y, mem_proL_of_mem_hcM y.2⟩)
    exact h
  right_inv y := by
    apply Subtype.ext
    have h := congrArg Subtype.val (g.apply_symm_apply ⟨y, mem_proL_of_mem_hcM y.2⟩)
    exact h
  map_mul' x y := by
    have e : (⟨(x : AlgebraicClosure K) * y, mem_proL_of_mem_hcM (x * y).2⟩ : proL ka K l) =
        ⟨x, mem_proL_of_mem_hcM x.2⟩ * ⟨y, mem_proL_of_mem_hcM y.2⟩ := rfl
    apply Subtype.ext
    have h := congrArg Subtype.val ((congrArg g e).trans (map_mul g _ _))
    exact h
  map_add' x y := by
    have e : (⟨(x : AlgebraicClosure K) + y, mem_proL_of_mem_hcM (x + y).2⟩ : proL ka K l) =
        ⟨x, mem_proL_of_mem_hcM x.2⟩ + ⟨y, mem_proL_of_mem_hcM y.2⟩ := rfl
    apply Subtype.ext
    have h := congrArg Subtype.val ((congrArg g e).trans (map_add g _ _))
    exact h
  commutes' r := by
    have hk : algebraMap K (AlgebraicClosure K) r ∈ ConstantFieldCompositum₃ ka K := (ConstantFieldCompositum₃ ka K).algebraMap_mem r
    have hp : algebraMap K (AlgebraicClosure K) r ∈ proL ka K l :=
      (proL ka K l).algebraMap_mem ⟨_, hk⟩
    have e : (⟨algebraMap K (AlgebraicClosure K) r, hp⟩ : proL ka K l) =
        algebraMap (ConstantFieldCompositum₃ ka K) (proL ka K l) ⟨_, hk⟩ := rfl
    apply Subtype.ext
    have h := congrArg Subtype.val ((congrArg g e).trans (g.commutes _))
    exact h
theorem restrictUnramifiedOffS_apply (g : proLGeometricGroup ka K l) (y : AlgebraicClosure K)
    (h' : y ∈ proL ka K l) (h : y ∈ hcM ka K l S) :
    ((RestrictUnramifiedOffS (S := S) g ⟨y, h⟩ : hcM ka K l S) : AlgebraicClosure K) =
      ((g ⟨y, h'⟩ : proL ka K l) : AlgebraicClosure K) := by
  have e1 : RestrictUnramifiedOffS (S := S) g ⟨y, h⟩ =
      ⟨((g ⟨y, mem_proL_of_mem_hcM h⟩ : proL ka K l) : AlgebraicClosure K),
        apply_mem_hcProL ka K l S g y (mem_proL_of_mem_hcM h) h⟩ := rfl
  have e2 : (g ⟨y, mem_proL_of_mem_hcM h⟩ : proL ka K l) = g ⟨y, h'⟩ := rfl
  exact ((congrArg Subtype.val e1).trans (Subtype.coe_mk _ _)).trans (congrArg Subtype.val e2)

end

end G
end PadicSections

end
