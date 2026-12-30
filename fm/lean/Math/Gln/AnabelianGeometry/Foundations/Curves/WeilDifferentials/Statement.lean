import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Defs

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.K

variable (k F : Type) [Field k] [Field F] [Algebra k F]

def WeilDifferentialHypotheses (g : ℤ) : Prop :=
  (∀ V : HPlace k F, ∃ t : F, IsUnif V t) ∧ (∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) ∧
    (∀ D : HDiv k F, HDiv.deg D < 0 → LSp D = ⊥) ∧ (∀ V : HPlace k F, 1 ≤ V.deg) ∧
    Nonempty (HPlace k F) ∧ IsGenus k F g

def AdeleSpaceAddPlace : Prop := ∀ (D : HDiv k F) (V : HPlace k F) (t : F), IsUnif V t → 1 ≤ V.deg →
  ∃ e : Fin V.deg → (HPlace k F → F), (∀ i, e i ∈ RrA (D + Finsupp.single V 1)) ∧
    RrA (D + Finsupp.single V 1) = RrA D ⊔ Submodule.span k (Set.range e) ∧
    ∀ c : Fin V.deg → k, ∑ i, c i • e i ∈ RrA D → c = 0

def WeilDifferentialDimStep : Prop := ∀ (D : HDiv k F) (V : HPlace k F), (∃ t : F, IsUnif V t) → 1 ≤ V.deg →
  FiniteDimensional k (LSp D) →
    (FiniteDimensional k (WeilDifferentialsOfDivisor D) ↔ FiniteDimensional k (WeilDifferentialsOfDivisor (D + Finsupp.single V 1))) ∧
    (FiniteDimensional k (WeilDifferentialsOfDivisor (D + Finsupp.single V 1)) →
      Module.finrank k (WeilDifferentialsOfDivisor D) + Module.finrank k (LSp (D + Finsupp.single V 1)) =
        Module.finrank k (WeilDifferentialsOfDivisor (D + Finsupp.single V 1)) + Module.finrank k (LSp D) + V.deg)

def WeilDifferentialDimFormula (g : ℤ) : Prop := ∀ D : HDiv k F, FiniteDimensional k (WeilDifferentialsOfDivisor D) ∧
  (Module.finrank k (WeilDifferentialsOfDivisor D) : ℤ) = Module.finrank k (LSp D) - HDiv.deg D + g - 1

def WeilDifferentialMaxDivisor : Prop := ∃ (K0 : HDiv k F) (ω : Module.Dual k (RepartitionSpace k F)), ω ≠ 0 ∧
  (∀ D : HDiv k F, ω ∈ WeilDifferentialsOfDivisor D ↔ D ≤ K0) ∧
  ∀ D : HDiv k F, ∀ μ ∈ WeilDifferentialsOfDivisor D, ∃ f ∈ LSp (K0 - D), μ = RepartitionDualSmul f ω

end G
end PadicSections
