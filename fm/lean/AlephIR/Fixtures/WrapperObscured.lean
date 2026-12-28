-- Adversarial: wrapper-obscured equality (spec section 1, pair1 pattern).
-- FibreConstant's body is a wrapper application, so body trees differ,
-- yet rfl passes. Body-tree matching misses this bridge; type bucket +
-- Lean replay finds it. A body mismatch is not a separation.
namespace Adv.WrapperObscured

def FiberConstant {X Y Z : Type} (r : X → Y) (d : X → Z) : Prop :=
  ∀ x₁ x₂, r x₁ = r x₂ → d x₁ = d x₂

def ConstantOnFibers {X Y Z : Type} (r : X → Y) (d : X → Z) : Prop :=
  ∀ x₁ x₂, r x₁ = r x₂ → d x₁ = d x₂

def FibreConstant {X Y Z : Type} (r : X → Y) (d : X → Z) : Prop :=
  FiberConstant r d

theorem wrapper_rfl {X Y Z : Type} (r : X → Y) (d : X → Z) :
    FibreConstant r d = ConstantOnFibers r d := rfl

theorem plain_rfl {X Y Z : Type} (r : X → Y) (d : X → Z) :
    FiberConstant r d = ConstantOnFibers r d := rfl

end Adv.WrapperObscured
