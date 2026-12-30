import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenFamilies.NilpotencyTransfer
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem unbroken_iff_of_family {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ} (X : DistinguishedElementData 𝒦 E)
    (st : Fin N → SgK 𝒦 E × ℕ) (z z' : (X.sf n st).Tp X.S) (hf : (X.sf n st).IsFamilyEndpoints z z') :
    X.IsUnbrokenTuple st z ↔ X.IsUnbrokenTuple st z' :=
  ArtinAllFieldsProofs.NilpotencyTransferInFamily.isUnbrokenTuple_iff_of_family X st z z' hf
end ArtinAllFieldsProofs.PotentialDiagonalisability
