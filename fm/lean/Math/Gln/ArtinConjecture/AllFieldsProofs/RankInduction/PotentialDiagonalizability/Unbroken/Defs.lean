import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def sLeast (i : ℕ) (v : Fin n → ℕ) : ℕ := (((List.ofFn v).mergeSort fun a b => decide (a ≤ b)).take i).sum

def minorsM (i : ℕ) {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix {s : Finset (Fin n) // s.card = i} {s : Finset (Fin n) // s.card = i} R :=
  fun s t => (A.submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det

def cycProd {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] (Bm : SpecialFibreComponents E → Matrix ι ι (Fl p)) (ψ : SpecialFibreComponents E) :
    Matrix ι ι (Fl p) :=
  ((List.range (Function.minimalPeriod frobeniusInvComponent ψ)).map fun k =>
    (Bm (frobeniusInvComponent^[k] ψ)).map ((frobenius (Fl p) p)^[k])).prod

variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}
def DistinguishedElementData.IsUnbrokenTuple (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (z : (X.sf n st).Tp X.S) : Prop :=
  ∀ i, 0 < i → i < n → ∃ Bm : SpecialFibreComponents E → Matrix {s : Finset (Fin n) // s.card = i} {s : Finset (Fin n) // s.card = i} (Fl p),
    (∀ ψ, minorsM i (((X.sf n st).mat z ψ).map X.S.subtype) = (∏ τ, (PadicHodge.red ψ (X.ξ τ)) ^ sLeast i (lamOfK n st τ)) • Bm ψ) ∧
    ∀ ψ, IsNilpotent ((cycProd Bm ψ).map (pi0 p))
end ArtinAllFieldsProofs.PotentialDiagonalisability
