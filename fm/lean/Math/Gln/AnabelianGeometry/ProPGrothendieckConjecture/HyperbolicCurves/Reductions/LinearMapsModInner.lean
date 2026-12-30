import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.InnerElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def X0 : Prop := ForAllOuterActionKernels fun G _ I _ _ => I.Normal ∧ I.index = 0 ∧ ∀ g ∉ I, ∃ U : Subgroup G, U.Normal ∧ U.FiniteIndex ∧ I ≤ U ∧ g ∉ U
def X1 : Prop := ForAllOuterActionKernels fun G _ I u c => OneOfThreeCases u c → ∀ A B : Subgroup G, A.Normal → B.Normal → ⁅A, B⁆ ≤ I → I.relIndex A = 0 → I.relIndex B ≠ 0
def X2 : Prop := ∀ (G : Type) [Group G] (I : Subgroup G), I.Normal → I.index = 0 → (∀ g ∉ I, ∃ U : Subgroup G, U.Normal ∧ U.FiniteIndex ∧ I ≤ U ∧ g ∉ U) →
  (∀ A B : Subgroup G, A.Normal → B.Normal → ⁅A, B⁆ ≤ I → I.relIndex A = 0 → I.relIndex B ≠ 0) → Pm' G I
def XPg : Prop := ForAllOuterActionKernels fun G _ I u c => OneOfThreeCases u c → Pm' G I
def XSg : Prop := AX' fun u c i => OneOfThreeCases u c → i
def X3 : Prop := AW' fun p _ K Ω _ _ _ L C => ∃ T : Finset (Ω ≃ₐ[K] Ω), ∀ (s : Ω ≃+* Ω) (θ : Ω ≃ₐ[K] Ω), (∀ x ∈ L, s x = x) → (∀ x, IsAlgebraic K (s x) ↔ IsAlgebraic K x) → (∀ x, IsAlgebraic K x → θ x = x) →
  ActsTriviallyOnProGroup {p} L C (θ.toRingEquiv * s) → ∃ τ ∈ T, ∀ x ∈ L, θ x = τ x
def OfX : Prop := SubPadicGaloisFieldClass → TrivialCentraliserInfiniteImageUp → X0 ∧ X3 ∧ (X3 → NBg → X1) ∧ (X0 → X1 → X2 → XPg) ∧ (XPg → XSg) ∧ (N0p → (XPg → OuterActionKernelProperty) ∧ (XSg → InnerElementsStatement)) ∧ (X0 → X3 → FiniteImageNongeometricAutomorphism)
end ProPGrothendieck.HyperbolicCurves
