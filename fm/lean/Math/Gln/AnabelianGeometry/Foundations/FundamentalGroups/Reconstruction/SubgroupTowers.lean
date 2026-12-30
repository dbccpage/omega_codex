import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

noncomputable section

namespace PadicSections
namespace G

variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

def Delta (ka K : Type) [Finite ka] [Field K] (l : ℕ) : Subgroup (Gal ka K l) where
  carrier := {g | ∀ x : M ka K l, (x : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K) → g x = x}
  mul_mem' := by
    intro g h hg hh x hx
    show g (h x) = x
    rw [hh x hx, hg x hx]
  one_mem' := by
    intro x _
    rfl
  inv_mem' := by
    intro g hg x hx
    show g.symm x = x
    rw [AlgEquiv.symm_apply_eq]
    exact (hg x hx).symm

noncomputable abbrev Fix (H : Subgroup (Gal ka K l)) : IntermediateField K (M ka K l) :=
  IntermediateField.fixedField H

noncomputable abbrev FixedFieldInfDelta (H : Subgroup (Gal ka K l)) : IntermediateField K (M ka K l) :=
  Fix (H ⊓ Delta ka K l)

def IsOpenSub (H : Subgroup (Gal ka K l)) : Prop := IsOpen (H : Set (Gal ka K l))

section Partner
variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂]

def partner (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (H : Subgroup (Gal ka₂ K₂ l)) :
    Subgroup (Gal ka₁ K₁ l) :=
  H.map al.toMulEquiv.toMonoidHom

end Partner

def conjSub (g : Gal ka K l) (H : Subgroup (Gal ka K l)) : Subgroup (Gal ka K l) :=
  H.map (MulAut.conj g).toMonoidHom

def stabIn (H : Subgroup (Gal ka K l)) (r : M ka K l) : Subgroup (Gal ka K l) :=
  H ⊓ MulAction.stabilizer (Gal ka K l) r

end G
end PadicSections

end
