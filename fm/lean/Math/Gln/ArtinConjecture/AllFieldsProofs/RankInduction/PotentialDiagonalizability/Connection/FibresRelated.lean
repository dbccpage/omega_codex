import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.RationalDatumFibres.FibreClass
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem connectsWithin_of_fibres (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (lam : SgK B.𝒦 E → Fin n → ℕ) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : PadicHodge.Dom E A)
    (δ : Dat (liftLam lam) S.o) (H : Subgroup (Γ p)) (hR : Rational B.𝒦 B.M ϖ δ H) (x y : S.X)
    (δx : Dat (liftLam lam) (inc (S.le x))) (δy : Dat (liftLam lam) (inc (S.le y)))
    (hx : Over (S.pt x) δ δx) (hy : Over (S.pt y) δ δy) (ρ ρ' : LRep p n) :
    IsAttachedWithin B.𝒦 B.M ϖ δx ρ → IsAttachedWithin B.𝒦 B.M ϖ δy ρ' → ConnectsWithin B.M ρ ρ' :=
  ArtinAllFieldsProofs.RationalDatumFibres.fib51Chain B ϖ hE lam S δ H hR x y δx δy hx hy ρ ρ'
end ArtinAllFieldsProofs.PotentialDiagonalisability
