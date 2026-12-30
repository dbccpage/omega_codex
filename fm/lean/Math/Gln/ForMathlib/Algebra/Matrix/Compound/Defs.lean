import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Hom.PowersetCard

namespace Science.SubspaceTheorem

noncomputable def compound {n : ℕ} {R : Type*} [CommRing R] (p : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Set.powersetCard (Fin n) p) (Set.powersetCard (Fin n) p) R :=
  fun I J => (A.submatrix (I.1.orderEmbOfFin (Set.powersetCard.card_eq I))
    (J.1.orderEmbOfFin (Set.powersetCard.card_eq J))).det

end Science.SubspaceTheorem
