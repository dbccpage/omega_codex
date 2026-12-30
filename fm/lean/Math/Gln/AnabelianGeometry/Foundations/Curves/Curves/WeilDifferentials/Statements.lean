import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Defs

universe u

namespace PadicSections
namespace K

open B

def RepartitionMemSomeBound : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F], FunctionFieldBasicFacts k F →
  ∀ a ∈ RepartitionSpace k F, ∃ D : HDiv k F, a ∈ RrA D

def RepartitionSpaceAddPlace : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F], FunctionFieldBasicFacts k F →
  ∀ (D : HDiv k F) (V : HPlace k F) (t : F), IsUnif V t →
    RrE D V t ∈ RrA (D + Finsupp.single V 1) ∧ RrE D V t ∉ RrA D ∧
      RrA (D + Finsupp.single V 1) = RrA D ⊔ Submodule.span k {RrE D V t}

def RepartitionSpaceSup : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F],
  ∀ D D' : HDiv k F, RrA (D ⊔ D') = RrA D ⊔ RrA D'

def WeilDifferentialStepDichotomy : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F], FunctionFieldBasicFacts k F →
  ∀ g : ℤ, IsGenus k F g → ∀ (D : HDiv k F) (V : HPlace k F),
    (Module.finrank k (LSp (D + Finsupp.single V 1)) = Module.finrank k (LSp D) + 1 ∧
        WeilDifferentialsOfDivisor (D + Finsupp.single V 1) = WeilDifferentialsOfDivisor D) ∨
      (Module.finrank k (LSp (D + Finsupp.single V 1)) = Module.finrank k (LSp D) ∧
        ∃ ω₀ ∈ WeilDifferentialsOfDivisor D, ω₀ ∉ WeilDifferentialsOfDivisor (D + Finsupp.single V 1) ∧
          ∀ ω ∈ WeilDifferentialsOfDivisor D, ∃ c : k, ω - c • ω₀ ∈ WeilDifferentialsOfDivisor (D + Finsupp.single V 1))

def WeilDifferentialDimension : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F], FunctionFieldBasicFacts k F →
  ∀ g : ℤ, IsGenus k F g → ∀ D : HDiv k F, FiniteDimensional k (WeilDifferentialsOfDivisor D) ∧
    (Module.finrank k (WeilDifferentialsOfDivisor D) : ℤ) = Module.finrank k (LSp D) - HDiv.deg D + g - 1

def WeilDifferentialSmulMem : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F],
  ∀ (D B : HDiv k F) (f : F) (ω : Module.Dual k (RepartitionSpace k F)),
    f ∈ LSp B → ω ∈ WeilDifferentialsOfDivisor D → RepartitionDualSmul f ω ∈ WeilDifferentialsOfDivisor (D - B)

def FunctionalActionModule : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F],
  ∀ (f f' : F) (c : k) (ω ω' : Module.Dual k (RepartitionSpace k F)),
    RepartitionDualSmul 1 ω = ω ∧ RepartitionDualSmul (f * f') ω = RepartitionDualSmul f (RepartitionDualSmul f' ω) ∧
      RepartitionDualSmul (f + f') ω = RepartitionDualSmul f ω + RepartitionDualSmul f' ω ∧ RepartitionDualSmul f (ω + ω') = RepartitionDualSmul f ω + RepartitionDualSmul f ω' ∧
      RepartitionDualSmul (algebraMap k F c) ω = c • ω ∧ RepartitionDualSmul f (c • ω) = c • RepartitionDualSmul f ω ∧
      (f ≠ 0 → RepartitionDualSmul f ω = 0 → ω = 0)

def WeilDifferentialDegreeBound : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F], FunctionFieldBasicFacts k F →
  ∀ g : ℤ, IsGenus k F g → ∀ (D : HDiv k F) (ω : Module.Dual k (RepartitionSpace k F)),
    ω ∈ WeilDifferentialsOfDivisor D → ω ≠ 0 → HDiv.deg D ≤ 2 * g - 2

def WeilDifferentialsProportional : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F], FunctionFieldBasicFacts k F →
  ∀ g : ℤ, IsGenus k F g → ∀ (D : HDiv k F) (ω ω' : Module.Dual k (RepartitionSpace k F)),
    ω ∈ WeilDifferentialsOfDivisor D → ω' ∈ WeilDifferentialsOfDivisor D → ω ≠ 0 → ∃ f : F, ω' = RepartitionDualSmul f ω

def WeilDifferentialHasDivisor : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F], FunctionFieldBasicFacts k F →
  ∀ g : ℤ, IsGenus k F g → ∀ (ω : Module.Dual k (RepartitionSpace k F)) (D₁ : HDiv k F),
    ω ∈ WeilDifferentialsOfDivisor D₁ → ω ≠ 0 → ∃ K : HDiv k F, ∀ D : HDiv k F, ω ∈ WeilDifferentialsOfDivisor D ↔ D ≤ K

def WeilDifferentialSerreDuality : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F], FunctionFieldBasicFacts k F →
  ∀ g : ℤ, IsGenus k F g → ∀ (ω : Module.Dual k (RepartitionSpace k F)) (K : HDiv k F), ω ≠ 0 →
    (∀ D : HDiv k F, ω ∈ WeilDifferentialsOfDivisor D ↔ D ≤ K) → ∀ D : HDiv k F, FiniteDimensional k (WeilDifferentialsOfDivisor D) →
      Module.finrank k (WeilDifferentialsOfDivisor D) = Module.finrank k (LSp (K - D))

def ExistsNonzeroWeilDifferential : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F], FunctionFieldBasicFacts k F →
  ∀ g : ℤ, IsGenus k F g → ∃ (D : HDiv k F) (ω : Module.Dual k (RepartitionSpace k F)), ω ∈ WeilDifferentialsOfDivisor D ∧ ω ≠ 0

end K
end PadicSections
