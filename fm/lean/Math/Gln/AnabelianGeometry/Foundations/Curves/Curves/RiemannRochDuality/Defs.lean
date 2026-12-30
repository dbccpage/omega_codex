import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Defs

universe u

namespace PadicSections
namespace K

open B

section Defs

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def HasOrderBoundAwayFrom (P0 : HPlace k F) (D : HDiv k F) (f : F) : Prop :=
  ∀ (V : HPlace k F) (t : F), V ≠ P0 → IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-(D V))

def HasOrderBoundAt (P0 : HPlace k F) (D : HDiv k F) (f : F) : Prop :=
  ∀ t : F, IsUnif P0 t → P0.1.valuation f ≤ P0.1.valuation t ^ (-(D P0))

def OrderBoundedAwaySubmodule (P0 : HPlace k F) (D : HDiv k F) : Submodule k F :=
  Submodule.span k {f | HasOrderBoundAwayFrom P0 D f}

def OrderBoundedAtSubmodule (P0 : HPlace k F) (D : HDiv k F) : Submodule k F :=
  Submodule.span k {f | HasOrderBoundAt P0 D f}

def OrderBoundedSumSubmodule (P0 : HPlace k F) (D : HDiv k F) : Submodule k F := OrderBoundedAwaySubmodule P0 D ⊔ OrderBoundedAtSubmodule P0 D

def OrderBoundedSumAnnihilator (P0 : HPlace k F) (D : HDiv k F) : Submodule k (Module.Dual k F) :=
  (OrderBoundedSumSubmodule P0 D).dualAnnihilator

def DualMulLeft (f : F) (ω : Module.Dual k F) : Module.Dual k F := ω ∘ₗ LinearMap.mulLeft k f

noncomputable def IndexOfSpeciality (g : ℕ) (D : HDiv k F) : ℤ :=
  (Module.finrank k (LSp D) : ℤ) - D.deg - 1 + g

end Defs

def MemOrderBoundedSubmodules : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F]
  (P0 : HPlace k F) (D : HDiv k F),
  (∀ f, f ∈ OrderBoundedAwaySubmodule P0 D ↔ HasOrderBoundAwayFrom P0 D f) ∧ (∀ f, f ∈ OrderBoundedAtSubmodule P0 D ↔ HasOrderBoundAt P0 D f) ∧
    LSp D = OrderBoundedAwaySubmodule P0 D ⊓ OrderBoundedAtSubmodule P0 D

def MulMapsOrderBoundedSum : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F]
  (P0 : HPlace k F) (X E : HDiv k F) (f x : F), f ∈ LSp E → x ∈ OrderBoundedSumSubmodule P0 X →
    f * x ∈ OrderBoundedSumSubmodule P0 (X + E)

def OrderBoundedSumAddPlace : Prop := V.CurveBasicProperties.{u} → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F]
  [Algebra k F], IsFunField k F → ∀ (P0 : HPlace k F) (D : HDiv k F),
    (Module.finrank k (LSp (D + Finsupp.single P0 1)) = Module.finrank k (LSp D) + 1 →
      OrderBoundedSumSubmodule P0 (D + Finsupp.single P0 1) = OrderBoundedSumSubmodule P0 D) ∧
    (Module.finrank k (LSp (D + Finsupp.single P0 1)) = Module.finrank k (LSp D) →
      ∃ u : F, u ∉ OrderBoundedSumSubmodule P0 D ∧
        OrderBoundedSumSubmodule P0 (D + Finsupp.single P0 1) = OrderBoundedSumSubmodule P0 D ⊔ Submodule.span k {u})

def OrderBoundedSumTopOfLargeDegree : Prop := V.CurveBasicProperties.{u} → RiemannRochLargeDegree.{u} → ∀ (k F : Type u) [Field k]
  [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F → ∀ g : ℕ, IsGenus k F g →
    ∀ (P0 : HPlace k F) (D : HDiv k F), 2 * (g : ℤ) - 1 ≤ D.deg → OrderBoundedSumSubmodule P0 D = ⊤

def CodimEqIndexOfSpeciality : Prop := V.CurveBasicProperties.{u} → RiemannRochLargeDegree.{u} → ∀ (k F : Type u) [Field k]
  [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F → ∀ g : ℕ, IsGenus k F g →
    ∀ (P0 : HPlace k F) (D : HDiv k F), FiniteDimensional k (F ⧸ OrderBoundedSumSubmodule P0 D) ∧
      (Module.finrank k (F ⧸ OrderBoundedSumSubmodule P0 D) : ℤ) = IndexOfSpeciality g D

def OrderBoundedSumMaxEqSup : Prop := V.CurveBasicProperties.{u} → RiemannRochLargeDegree.{u} → ∀ (k F : Type u) [Field k]
  [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F → ∀ (P0 : HPlace k F) (D₁ D₂ : HDiv k F),
    OrderBoundedSumSubmodule P0 (D₁ ⊔ D₂) = OrderBoundedSumSubmodule P0 D₁ ⊔ OrderBoundedSumSubmodule P0 D₂

def ExistsMaximalDivisorOfForm : Prop := V.CurveBasicProperties.{u} → RiemannRochLargeDegree.{u} → ∀ (k F : Type u) [Field k]
  [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F → ∀ P0 : HPlace k F,
    ∃ (K : HDiv k F) (ω : Module.Dual k F), ω ≠ 0 ∧ ω ∈ OrderBoundedSumAnnihilator P0 K ∧
      ∀ D : HDiv k F, ω ∈ OrderBoundedSumAnnihilator P0 D → D ≤ K

def AnnihilatorEqRiemannRochSmul : Prop := V.CurveBasicProperties.{u} → RiemannRochLargeDegree.{u} → ∀ (k F : Type u) [Field k]
  [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F → ∀ (P0 : HPlace k F) (K : HDiv k F)
    (ω : Module.Dual k F), ω ≠ 0 → ω ∈ OrderBoundedSumAnnihilator P0 K → (∀ D : HDiv k F, ω ∈ OrderBoundedSumAnnihilator P0 D → D ≤ K) →
    ∀ (D : HDiv k F), ∀ ω' ∈ OrderBoundedSumAnnihilator P0 D, ∃ f ∈ LSp (K - D), ω' = DualMulLeft f ω

end K
end PadicSections
