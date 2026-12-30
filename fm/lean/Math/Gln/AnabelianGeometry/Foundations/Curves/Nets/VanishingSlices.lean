import Gln.AnabelianGeometry.Foundations.Curves.Nets.BihomogeneousZeros

namespace PadicSections
namespace G

variable (k : Type) [Field k]

def SliceAssociatedDualForm : Prop := ∀ (X : Type) (sx : X → NetPlanePoint k) (De : MvPolynomial (Fin 3) k)
  (H : MvPolynomial (Fin 3 ⊕ Fin 3) k), IsBihomogeneousForm H → Irreducible H → Irreducible De →
  (∀ F : MvPolynomial (Fin 3) k, (∃ d, F.IsHomogeneous d) → {x | TernaryFormVanishesAt F (sx x)}.Infinite → De ∣ F) →
  {x | ∀ s', ProductFormVanishesAt H (sx x) s'}.Infinite → Associated H (MvPolynomial.rename Sum.inl De)

def SliceAssociatedDualFormSwap : Prop := ∀ (X : Type) (sx : X → NetPlanePoint k) (De : MvPolynomial (Fin 3) k)
  (H : MvPolynomial (Fin 3 ⊕ Fin 3) k), IsBihomogeneousForm H → Irreducible H → Irreducible De →
  (∀ F : MvPolynomial (Fin 3) k, (∃ d, F.IsHomogeneous d) → {x | TernaryFormVanishesAt F (sx x)}.Infinite → De ∣ F) →
  {x | ∀ s, ProductFormVanishesAt H s (sx x)}.Infinite → Associated H (MvPolynomial.rename Sum.inr De)

structure BihomogFormFactsDual : Prop where
  diag : BihomogDiagonalZerosInfinite k
  sliceDualForm : SliceAssociatedDualForm k
  sliceDualFormSwap : SliceAssociatedDualFormSwap k
  line : PrimeFormLineFinite k
  lineInf : LinePointsInfinite k
  lineAll : VanishOnPointProdLine k
  lineAll' : VanishOnLineProdPoint k
  caseA : ComponentOnLineProdLine k
  caseB : ComponentOnLineProdPlane k
  caseB' : ComponentOnPlaneProdLine k

end G
end PadicSections
