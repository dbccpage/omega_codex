import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.Main

noncomputable section

namespace PadicSections
namespace G

section
variable (ka K : Type) [Finite ka] [Field K] (l : ℕ)

def absThreeBackFun (g : proLGeometricGroup ka K l) : Gal ka K l where
  toRingEquiv := g.toRingEquiv
  commutes' := fun c =>
    g.commutes ⟨algebraMap K (AlgebraicClosure K) c, (ConstantFieldCompositum₃ ka K).algebraMap_mem c⟩

def absThreeBack : proLGeometricGroup ka K l →* Gal ka K l where
  toFun := absThreeBackFun ka K l
  map_one' := rfl
  map_mul' _ _ := rfl

theorem absThreeBack_apply (g : proLGeometricGroup ka K l) (x : M ka K l) :
    absThreeBack ka K l g x = g x := rfl

theorem absThreeBack_mem (g : proLGeometricGroup ka K l) : absThreeBack ka K l g ∈ geometricSubgroup ka K l :=
  fun x hx => g.commutes ⟨x, hx⟩

def absThreeFwdFun (g : geometricSubgroup ka K l) : proLGeometricGroup ka K l where
  toRingEquiv := (g : Gal ka K l).toRingEquiv
  commutes' := fun c => g.2 (algebraMap (ConstantFieldCompositum₃ ka K) (proL ka K l) c) c.2

theorem absThreeFwdFun_apply (g : geometricSubgroup ka K l) (x : proL ka K l) :
    absThreeFwdFun ka K l g x = (g : Gal ka K l) x := rfl

theorem absThreeBack_inj : Function.Injective (absThreeBack ka K l) := by
  intro a b h
  ext x
  exact congrArg (fun g : Gal ka K l => (g x : AlgebraicClosure K)) h

theorem absThreeBack_fwd (g : geometricSubgroup ka K l) :
    absThreeBack ka K l (absThreeFwdFun ka K l g) = g := by
  ext x; rfl

theorem absThreeFwd_back (g : proLGeometricGroup ka K l) :
    absThreeFwdFun ka K l ⟨absThreeBack ka K l g, absThreeBack_mem ka K l g⟩ = g := by
  ext x; rfl

end

end G
end PadicSections

end
