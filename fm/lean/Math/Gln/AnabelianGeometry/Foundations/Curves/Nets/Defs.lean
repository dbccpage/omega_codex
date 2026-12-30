import Mathlib

open scoped LinearAlgebra.Projectivization

namespace PadicSections
namespace G

abbrev NetPlanePoint (k : Type) [Field k] : Type := ℙ k (Fin 3 → k)

variable {k : Type} [Field k]

def TernaryFormVanishesAt (F : MvPolynomial (Fin 3) k) (s : NetPlanePoint k) : Prop := MvPolynomial.eval s.rep F = 0

def ProductFormVanishesAt (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (s s' : NetPlanePoint k) : Prop :=
  MvPolynomial.eval (Sum.elim s.rep s'.rep) H = 0

def IsBihomogeneousForm (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) : Prop :=
  ∃ a b : ℕ, ∀ d ∈ H.support,
    (∑ i : Fin 3, d (Sum.inl i)) = a ∧ (∑ i : Fin 3, d (Sum.inr i)) = b

def PlanePointOnLine (l : Module.Dual k (Fin 3 → k)) (s : NetPlanePoint k) : Prop := l s.rep = 0

def IsBihomogeneousClosedOn (P Si : NetPlanePoint k → NetPlanePoint k → Prop) : Prop :=
  ∃ T : Set (MvPolynomial (Fin 3 ⊕ Fin 3) k), (∀ h ∈ T, IsBihomogeneousForm h) ∧
    ∀ s s', P s s' → (Si s s' ↔ ∀ h ∈ T, ProductFormVanishesAt h s s')

end G

structure DivisorNet (k : Type) [Field k] where
  X : Type
  Red : G.NetPlanePoint k → Prop
  RedX : X → G.NetPlanePoint k → Prop
  l : X → Module.Dual k (Fin 3 → k)
  l_ne : ∀ x, l x ≠ 0
  sx : X → G.NetPlanePoint k
  point_on_line : ∀ x, G.PlanePointOnLine (l x) (sx x)
  nonred : ∀ s, ¬ Red s → ∃ x, s = sx x
  redX_of_red : ∀ x s, G.PlanePointOnLine (l x) s → Red s → RedX x s
  De : MvPolynomial (Fin 3) k
  Form_irreducible : Irreducible De
  Form_homogeneous_degree : ∃ d, 2 ≤ d ∧ De.IsHomogeneous d
  Form_vanishes_at_point : ∀ x, G.TernaryFormVanishesAt De (sx x)
  finite_exceptional_points : {x | ¬ RedX x (sx x)}.Finite
  Form_divisibility : ∀ F : MvPolynomial (Fin 3) k, (∃ d, F.IsHomogeneous d) →
    {x | G.TernaryFormVanishesAt F (sx x)}.Infinite → De ∣ F

namespace G

variable {k : Type} [Field k]

def NetClosedOnPencilSquare (N : DivisorNet k) (Si : NetPlanePoint k → NetPlanePoint k → Prop) : Prop :=
  ∀ x, IsBihomogeneousClosedOn (fun s s' => PlanePointOnLine (N.l x) s ∧ PlanePointOnLine (N.l x) s' ∧ N.RedX x s ∧ N.RedX x s') Si

def NetClosedOnPencilTimesNet (N : DivisorNet k) (Si : NetPlanePoint k → NetPlanePoint k → Prop) : Prop :=
  ∀ x, IsBihomogeneousClosedOn (fun s s' => PlanePointOnLine (N.l x) s ∧ N.RedX x s ∧ N.Red s') Si

def NetClosedOnNetTimesPencil (N : DivisorNet k) (Si : NetPlanePoint k → NetPlanePoint k → Prop) : Prop :=
  ∀ x, IsBihomogeneousClosedOn (fun s s' => N.Red s ∧ PlanePointOnLine (N.l x) s' ∧ N.RedX x s') Si

end G
end PadicSections
