import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DivisorPullbackUnique : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E →
  ∀ (a : F →ₐ[k] E) (D : B.HDiv k F) (D₁ D₂ : B.HDiv k E), ZarhinThetaJacobians.IsDivisorPullback₂ a D D₁ → ZarhinThetaJacobians.IsDivisorPullback₂ a D D₂ → D₁ = D₂

def DivisorPullbackAdditive : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E →
  ∀ (a : F →ₐ[k] E) (D₁ D₂ : B.HDiv k F) (D₁' D₂' : B.HDiv k E), ZarhinThetaJacobians.IsDivisorPullback₂ a D₁ D₁' → ZarhinThetaJacobians.IsDivisorPullback₂ a D₂ D₂' →
    ZarhinThetaJacobians.IsDivisorPullback₂ a (D₁ + D₂) (D₁' + D₂')

def DivisorPullbackOfPrincipal : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E →
  ∀ (a : F →ₐ[k] E) (g : F) (D : B.HDiv k F) (D' : B.HDiv k E), g ≠ 0 → B.IsDivOf k F g D →
    ZarhinThetaJacobians.IsDivisorPullback₂ a D D' → B.IsDivOf k E (a g) D'

def DivisorPushforwardAdditive : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E →
  ∀ (a : F →ₐ[k] E), (∀ D' : B.HDiv k E, ∃ D : B.HDiv k F, ZarhinThetaJacobians.IsDivisorPushforward a D' D) ∧
    (∀ (D' : B.HDiv k E) (D₁ D₂ : B.HDiv k F), ZarhinThetaJacobians.IsDivisorPushforward a D' D₁ → ZarhinThetaJacobians.IsDivisorPushforward a D' D₂ → D₁ = D₂) ∧
    ∀ (D₁' D₂' : B.HDiv k E) (D₁ D₂ : B.HDiv k F), ZarhinThetaJacobians.IsDivisorPushforward a D₁' D₁ → ZarhinThetaJacobians.IsDivisorPushforward a D₂' D₂ →
      ZarhinThetaJacobians.IsDivisorPushforward a (D₁' + D₂') (D₁ + D₂)

def DivisorPushforwardPrincipal : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E →
  ∀ (a : F →ₐ[k] E) (D' : B.HDiv k E) (D : B.HDiv k F), D' ∈ B.Prin k E → ZarhinThetaJacobians.IsDivisorPushforward a D' D → D ∈ B.Prin k F

def PushforwardPullbackDegree : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E →
  ∀ (a : F →ₐ[k] E) (D : B.HDiv k F) (D' : B.HDiv k E) (D'' : B.HDiv k F), ZarhinThetaJacobians.IsDivisorPullback₂ a D D' →
    ZarhinThetaJacobians.IsDivisorPushforward a D' D'' → D'' = (@Module.finrank F E _ _ a.toRingHom.toAlgebra.toModule) • D

def PullbackPushforwardGaloisSum : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E →
  ∀ (a : F →ₐ[k] E) (H : Subgroup (E ≃ₐ[k] E)) [Fintype H], IntermediateField.fixedField H = a.fieldRange →
    ∀ (Y : B.HDiv k E) (D : B.HDiv k F) (D' : B.HDiv k E), ZarhinThetaJacobians.IsDivisorPushforward a Y D → ZarhinThetaJacobians.IsDivisorPullback₂ a D D' →
      D' = ∑ γ : H, B.HDiv.push (kaA (γ : E ≃ₐ[k] E)) Y

def DivisorPullbackComp : Prop :=
  ∀ (k F E G : Type) [Field k] [Field F] [Field E] [Field G] [Algebra k F] [Algebra k E] [Algebra k G],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E → B.IsFunField k G →
  ∀ (a : F →ₐ[k] E) (b : E →ₐ[k] G) (D : B.HDiv k F) (D' : B.HDiv k E) (D'' : B.HDiv k G),
    ZarhinThetaJacobians.IsDivisorPullback₂ a D D' → ZarhinThetaJacobians.IsDivisorPullback₂ b D' D'' → ZarhinThetaJacobians.IsDivisorPullback₂ (b.comp a) D D''

def DivisorPushforwardComp : Prop :=
  ∀ (k F E G : Type) [Field k] [Field F] [Field E] [Field G] [Algebra k F] [Algebra k E] [Algebra k G],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E → B.IsFunField k G →
  ∀ (a : F →ₐ[k] E) (b : E →ₐ[k] G) (D'' : B.HDiv k G) (D' : B.HDiv k E) (D : B.HDiv k F),
    ZarhinThetaJacobians.IsDivisorPushforward b D'' D' → ZarhinThetaJacobians.IsDivisorPushforward a D' D → ZarhinThetaJacobians.IsDivisorPushforward (b.comp a) D'' D

def PullbackPushforwardEquivariant : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E →
  ∀ (a : F →ₐ[k] E) (s : B.ConstantPreservingAut₃ k F) (s' : B.ConstantPreservingAut₃ k E), (∀ x : F, s'.σ (a x) = a (s.σ x)) →
    (∀ (D : B.HDiv k F) (D' : B.HDiv k E), ZarhinThetaJacobians.IsDivisorPullback₂ a D D' →
      ZarhinThetaJacobians.IsDivisorPullback₂ a (B.HDiv.push s D) (B.HDiv.push s' D')) ∧
    ∀ (D' : B.HDiv k E) (D : B.HDiv k F), ZarhinThetaJacobians.IsDivisorPushforward a D' D →
      ZarhinThetaJacobians.IsDivisorPushforward a (B.HDiv.push s' D') (B.HDiv.push s D)

end PadicSections.G.Mv
