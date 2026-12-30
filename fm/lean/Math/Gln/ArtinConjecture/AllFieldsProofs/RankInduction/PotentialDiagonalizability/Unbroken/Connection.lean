import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Equivalence
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Family
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem unbroken_of_conn {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ} (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ)
    (z z' : (X.sf n st).Tp X.S) (hz : (X.sf n st).Sol z) (hc : (X.sf n st).Conn z z') :
    X.IsUnbrokenTuple st z → X.IsUnbrokenTuple st z' := by
  intro hu
  induction hc with
  | refl => exact hu
  | tail _ s ih =>
    rcases s with s | s | s
    · exact unbroken_of_equiv X st _ _ s ih
    · exact (unbroken_iff_of_family X st _ _ s).1 ih
    · exact (unbroken_iff_of_family X st _ _ s).2 ih
end ArtinAllFieldsProofs.PotentialDiagonalisability
