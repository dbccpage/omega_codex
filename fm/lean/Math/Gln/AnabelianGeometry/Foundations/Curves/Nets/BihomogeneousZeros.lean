import Gln.AnabelianGeometry.Foundations.Curves.Nets.Defs

namespace PadicSections
namespace G

variable (k : Type) [Field k]

def BihomogDiagonalZerosInfinite : Prop := ∀ H : MvPolynomial (Fin 3 ⊕ Fin 3) k, IsBihomogeneousForm H → ¬ IsUnit H →
  {s : NetPlanePoint k | ProductFormVanishesAt H s s}.Infinite

def BihomogSliceLeft : Prop := ∀ H : MvPolynomial (Fin 3 ⊕ Fin 3) k, IsBihomogeneousForm H → Irreducible H →
  {s : NetPlanePoint k | ∀ s', ProductFormVanishesAt H s s'}.Infinite →
  ∃ F : MvPolynomial (Fin 3) k, (∃ d, F.IsHomogeneous d) ∧ Irreducible F ∧
    Associated H (MvPolynomial.rename Sum.inl F) ∧ ∀ s s', (ProductFormVanishesAt H s s' ↔ TernaryFormVanishesAt F s)

def BihomogSliceRight : Prop := ∀ H : MvPolynomial (Fin 3 ⊕ Fin 3) k, IsBihomogeneousForm H → Irreducible H →
  {s' : NetPlanePoint k | ∀ s, ProductFormVanishesAt H s s'}.Infinite →
  ∃ F : MvPolynomial (Fin 3) k, (∃ d, F.IsHomogeneous d) ∧ Irreducible F ∧
    Associated H (MvPolynomial.rename Sum.inr F) ∧ ∀ s s', (ProductFormVanishesAt H s s' ↔ TernaryFormVanishesAt F s')

def PrimeFormLineFinite : Prop := ∀ (l : Module.Dual k (Fin 3 → k)) (D : MvPolynomial (Fin 3) k),
  l ≠ 0 → Irreducible D → (∃ d, 2 ≤ d ∧ D.IsHomogeneous d) → {s : NetPlanePoint k | PlanePointOnLine l s ∧ TernaryFormVanishesAt D s}.Finite

def LinePointsInfinite : Prop := ∀ l : Module.Dual k (Fin 3 → k), l ≠ 0 → {s : NetPlanePoint k | PlanePointOnLine l s}.Infinite

def VanishOnPointProdLine : Prop := ∀ (l : Module.Dual k (Fin 3 → k)) (h : MvPolynomial (Fin 3 ⊕ Fin 3) k)
  (p : NetPlanePoint k), l ≠ 0 → IsBihomogeneousForm h → {s' | PlanePointOnLine l s' ∧ ¬ ProductFormVanishesAt h p s'}.Finite →
  ∀ s', PlanePointOnLine l s' → ProductFormVanishesAt h p s'

def VanishOnLineProdPoint : Prop := ∀ (l : Module.Dual k (Fin 3 → k)) (h : MvPolynomial (Fin 3 ⊕ Fin 3) k)
  (p : NetPlanePoint k), l ≠ 0 → IsBihomogeneousForm h → {s | PlanePointOnLine l s ∧ ¬ ProductFormVanishesAt h s p}.Finite →
  ∀ s, PlanePointOnLine l s → ProductFormVanishesAt h s p

def ComponentOnLineProdLine : Prop := ∀ (l : Module.Dual k (Fin 3 → k)) (H : MvPolynomial (Fin 3 ⊕ Fin 3) k)
  (T : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k)) (Bad : Set (NetPlanePoint k)) (p : NetPlanePoint k),
  l ≠ 0 → IsBihomogeneousForm H → (∀ h ∈ T, IsBihomogeneousForm h) → Bad.Finite →
  (∃ s s', PlanePointOnLine l s ∧ PlanePointOnLine l s' ∧ ¬ ProductFormVanishesAt H s s') → PlanePointOnLine l p → ProductFormVanishesAt H p p →
  (∀ s s', PlanePointOnLine l s → PlanePointOnLine l s' → s ∉ Bad → s' ∉ Bad → ProductFormVanishesAt H s s' → ∀ h ∈ T, ProductFormVanishesAt h s s') →
  (∀ h ∈ T, ProductFormVanishesAt h p p) ∨ (∀ s', PlanePointOnLine l s' → ProductFormVanishesAt H p s') ∨ (∀ s, PlanePointOnLine l s → ProductFormVanishesAt H s p)

def ComponentOnLineProdPlane : Prop := ∀ (l : Module.Dual k (Fin 3 → k)) (H : MvPolynomial (Fin 3 ⊕ Fin 3) k)
  (T : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k)) (Bad : Set (NetPlanePoint k)) (D : MvPolynomial (Fin 3) k)
  (p : NetPlanePoint k), l ≠ 0 → IsBihomogeneousForm H → (∀ h ∈ T, IsBihomogeneousForm h) → Bad.Finite →
  (∃ d, D.IsHomogeneous d) → {s' | PlanePointOnLine l s' ∧ TernaryFormVanishesAt D s'}.Finite → PlanePointOnLine l p →
  (∃ s s', PlanePointOnLine l s ∧ PlanePointOnLine l s' ∧ ¬ ProductFormVanishesAt H s s') → (∃ s', ¬ ProductFormVanishesAt H p s') →
  (∀ s', PlanePointOnLine l s' → ProductFormVanishesAt H p s') →
  (∀ s s', PlanePointOnLine l s → s ∉ Bad → ¬ TernaryFormVanishesAt D s' → ProductFormVanishesAt H s s' → ∀ h ∈ T, ProductFormVanishesAt h s s') →
  ∀ h ∈ T, ∀ s', PlanePointOnLine l s' → ProductFormVanishesAt h p s'

def ComponentOnPlaneProdLine : Prop := ∀ (l : Module.Dual k (Fin 3 → k)) (H : MvPolynomial (Fin 3 ⊕ Fin 3) k)
  (T : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k)) (Bad : Set (NetPlanePoint k)) (D : MvPolynomial (Fin 3) k)
  (p : NetPlanePoint k), l ≠ 0 → IsBihomogeneousForm H → (∀ h ∈ T, IsBihomogeneousForm h) → Bad.Finite →
  (∃ d, D.IsHomogeneous d) → {s | PlanePointOnLine l s ∧ TernaryFormVanishesAt D s}.Finite → PlanePointOnLine l p →
  (∃ s s', PlanePointOnLine l s ∧ PlanePointOnLine l s' ∧ ¬ ProductFormVanishesAt H s s') → (∃ s, ¬ ProductFormVanishesAt H s p) →
  (∀ s, PlanePointOnLine l s → ProductFormVanishesAt H s p) →
  (∀ s s', PlanePointOnLine l s' → s' ∉ Bad → ¬ TernaryFormVanishesAt D s → ProductFormVanishesAt H s s' → ∀ h ∈ T, ProductFormVanishesAt h s s') →
  ∀ h ∈ T, ∀ s, PlanePointOnLine l s → ProductFormVanishesAt h s p

structure BihomogFormFacts : Prop where
  diag : BihomogDiagonalZerosInfinite k
  slice : BihomogSliceLeft k
  slice' : BihomogSliceRight k
  line : PrimeFormLineFinite k
  lineInf : LinePointsInfinite k
  lineAll : VanishOnPointProdLine k
  lineAll' : VanishOnLineProdPoint k
  caseA : ComponentOnLineProdLine k
  caseB : ComponentOnLineProdPlane k
  caseB' : ComponentOnPlaneProdLine k

end G
end PadicSections
