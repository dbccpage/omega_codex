import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalTupleEquivalence.Basic
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem diagSame {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ} (X : DistinguishedElementData 𝒦 E)
    (st : Fin N → SgK 𝒦 E × ℕ) (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (z z' : (X.sf n st).Tp X.S)
    (hd : (X.sf n st).IsDiagonalChain w z) (hd' : (X.sf n st).IsDiagonalChain w z') (hs : (X.sf n st).Sol z) (hs' : (X.sf n st).Sol z') :
    (X.sf n st).SameLatticeChain z z' := by
  have := X.isDiscreteValuationRing₈
  have : Finite (X.sf n st).J := PadicHodge.O.J_fin (E := E)
  refine ArtinAllFieldsProofs.DiagonalPermutationEquivalence.diag_same (X.sf n st) ?_ p (Fact.out : p.Prime).one_lt ?_ w z z' hd hd' hs hs'
  · exact fun (a b : SpecialFibreComponents E) (h : frobeniusInvComponent a = frobeniusInvComponent b) =>
      AlgHom.ext fun x => (frobeniusEquiv (Fl p) p).symm.injective (DFunLike.congr_fun h x)
  · intro a
    apply Subtype.ext
    show frobenius (Fl p) p (a : Fl p) = (a : Fl p) ^ p
    exact frobenius_def p _
end ArtinAllFieldsProofs.PotentialDiagonalisability
