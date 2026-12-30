import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.RestrictScalarsContinuous

noncomputable section

namespace PadicSections
namespace G

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)

def absThreeEqv : proLGeometricGroup ka K l ≃ geometricSubgroup ka K l where
  toFun g := ⟨absThreeBack ka K l g, absThreeBack_mem ka K l g⟩
  invFun := absThreeFwdFun ka K l
  left_inv := absThreeFwd_back ka K l
  right_inv g := Subtype.ext (absThreeBack_fwd ka K l g)

def absThreeHomeo : proLGeometricGroup ka K l ≃ₜ geometricSubgroup ka K l :=
  haveI := isGalois_proL ka K l
  Continuous.homeoOfEquivCompactToT2 (f := absThreeEqv ka K l)
    ((absThreeBack_cont ka K l).subtype_mk _)

def absThreeRes : geometricSubgroup ka K l ≃ₜ* proLGeometricGroup ka K l where
  toFun := absThreeFwdFun ka K l
  invFun g := ⟨absThreeBack ka K l g, absThreeBack_mem ka K l g⟩
  left_inv g := Subtype.ext (absThreeBack_fwd ka K l g)
  right_inv := absThreeFwd_back ka K l
  map_mul' _ _ := by ext; rfl
  continuous_toFun := (absThreeHomeo ka K l).symm.continuous
  continuous_invFun := (absThreeHomeo ka K l).continuous

theorem absThreeRes_apply (g : geometricSubgroup ka K l) (x : proL ka K l) :
    absThreeRes ka K l g x = (g : Gal ka K l) x := rfl

theorem absThreeRes_symm_apply (g : proLGeometricGroup ka K l) (x : M ka K l) :
    ((absThreeRes ka K l).symm g : Gal ka K l) x = g x := rfl

end

end G
end PadicSections

end
