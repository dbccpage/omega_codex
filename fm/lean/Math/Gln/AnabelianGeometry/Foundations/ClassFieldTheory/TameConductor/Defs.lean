import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

def InertiaFixesClosureConstants : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [CharP K p] (w : ValuationSubring (HE.Cl K)),
    w ≠ ⊤ → ∀ i : HE.GK K, HE.InertAt i w → ∀ c ∈ HE.kSet (K := K) p, i c = c

def FrobeniusOfFiniteExtension : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (K1 : IntermediateField K (HE.Cl K)), FiniteDimensional K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
  ∀ (φ : HE.Cl K1 ≃+* HE.Cl K),
    (∀ x : K1, φ (algebraMap K1 (HE.Cl K1) x) = ((RingEquiv.refl K1) x : HE.Cl K)) →
  ∀ (Φ : HE.GK K1 ≃* K1.fixingSubgroup), (∀ (σ : HE.GK K1) (x : HE.Cl K1),
      φ (σ x) = (Φ σ : HE.GK K) (φ x)) →
  ∀ (w1 : B.HPlace ka1 K1) (v : B.HPlace ka K), PlaceLiesOver₄ w1 v →
  ∀ g : HE.GK K1, IsFrobeniusOverPlace w1 g → ∀ r : ℕ, Nat.card ka1 ^ w1.deg = Nat.card ka ^ (v.deg * r) →
    ∃ (F : HE.GK K) (W : ValuationSubring (HE.Cl K)), W ≠ ⊤ ∧ HE.below W = v.1 ∧
      HE.FrobAt F W ∧ ∃ i : HE.GK K, HE.InertAt i W ∧ (Φ g : HE.GK K) = F ^ r * i

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
