import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def SeparablePushforwardPrincipal : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E →
  ∀ (a : F →ₐ[k] E), @Algebra.IsSeparable F E _ _ a.toRingHom.toAlgebra →
  ∀ (D' : B.HDiv k E) (D : B.HDiv k F), D' ∈ B.Prin k E → ZarhinThetaJacobians.IsDivisorPushforward a D' D → D ∈ B.Prin k F

def PurelyInseparablePushforwardPrincipal : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E →
  ∀ (a : F →ₐ[k] E), @IsPurelyInseparable F E _ _ a.toRingHom.toAlgebra →
  ∀ (D' : B.HDiv k E) (D : B.HDiv k F), D' ∈ B.Prin k E → ZarhinThetaJacobians.IsDivisorPushforward a D' D → D ∈ B.Prin k F

end PadicSections.G.Mv
