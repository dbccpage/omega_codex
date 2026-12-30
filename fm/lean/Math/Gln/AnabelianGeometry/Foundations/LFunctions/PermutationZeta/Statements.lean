import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement
import Gln.AnabelianGeometry.Foundations.Algebra.LambdaOperations.Statements
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.FunctionFieldStatements

namespace PadicSections
namespace G

open HR
open Classical

def WeightZetaRules : Prop := ∀ (k X : Type) [Field k] (ph : Equiv.Perm X),
  (∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) →
  (∀ (w : X → k) (a : k), weightedOrbitZeta ph (fun x => a * w x) = PowerSeries.rescale a (weightedOrbitZeta ph w)) ∧
  (∀ (Y : Set X) (L : ℕ), 1 ≤ L → Y.Finite → Y.Nonempty → Nat.card Y = L →
    (∀ x ∈ Y, ∀ y ∈ Y, ∃ i : ℕ, (ph ^ i) x = y) → (∀ x, ph x ∈ Y ↔ x ∈ Y) →
    weightedOrbitZeta ph (Y.indicator (1 : X → k)) * (1 - (PowerSeries.X : PowerSeries k) ^ L) = 1) ∧
  (∀ (w : X → k) (Y : Set X), (∀ x, ph x ∈ Y ↔ x ∈ Y) →
    weightedOrbitZeta ph w = weightedOrbitZeta ph (Y.indicator w) * weightedOrbitZeta ph (Yᶜ.indicator w)) ∧
  (∀ (w : X → k) (O : Type) (ρ : Equiv.Perm O) (π : X → O) (o0 : O) (f : ℕ),
    f = Function.minimalPeriod ρ o0 → 1 ≤ f → (∀ x, π (ph x) = ρ (π x)) →
    (∀ x, (¬ ∃ i : ℕ, (ρ ^ i) o0 = π x) → w x = 0) →
    ∀ m : ℕ, PowerSeries.coeff (f * m) (weightedOrbitZeta ph w) =
        PowerSeries.coeff m (weightedOrbitZeta (ph ^ f) (fun x => if π x = o0 then ∏ i ∈ Finset.range f, w ((ph ^ i) x) else 0)) ∧
      (¬ f ∣ m → PowerSeries.coeff m (weightedOrbitZeta ph w) = 0)) ∧
  (∀ (k' : Type) [Field k'] (io : k →+* k') (w : X → k), PowerSeries.map io (weightedOrbitZeta ph w) = weightedOrbitZeta ph (io ∘ w)) ∧
  (∀ (X' : Type) (ph' : Equiv.Perm X') (ι : X' → X) (w : X → k), Function.Injective ι →
    (∀ x, ι (ph' x) = ph (ι x)) → (∀ x, x ∉ Set.range ι → w x = 0) → weightedOrbitZeta ph w = weightedOrbitZeta ph' (w ∘ ι)) ∧
  weightedOrbitZeta ph (0 : X → k) = 1 ∧
  ∀ w : X → k, PowerSeries.coeff 1 (weightedOrbitZeta ph w) = ∑ᶠ x ∈ Function.fixedPoints ⇑ph, w x

def ZetaEqWeightZeta : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], B.IsFunField k F →
  ∀ (s : B.ConstantPreservingAut₃ k F) (ph : Equiv.Perm (B.HPlace k F)), (∀ P, ph P = B.HPlace.push s P) →
  ∀ (S : B.HDiv k F) (H : F), grdZeta s S H = weightedOrbitZeta ph (fun P => if S P = 0 then grdVal P H else 0)

def MultisetProductDeterminant : Prop := ∀ (X : Type) (UU : Subring (X → UnitsGroupRing₂)), IsLambdaClosedSubring UU →
  ∀ (A A' : X → Multiset Qbˣ) (rh m : ℕ) (α : X → Qbˣ), 1 ≤ m →
    (∀ x, Multiset.card (A x) = rh ∧ Multiset.card (A' x) = rh ∧ (A' x).prod ^ m = 1 ∧ (A x).prod = α x * (A' x).prod) →
    (fun x => ((A x).map (fun a => MonoidAlgebra.single a (1 : ℤ))).sum) ∈ UU →
    (fun x => ((A' x).map (fun a => MonoidAlgebra.single a (1 : ℤ))).sum) ∈ UU →
    (fun x => MonoidAlgebra.single (α x) (1 : ℤ)) ∈ UU

end G
end PadicSections
