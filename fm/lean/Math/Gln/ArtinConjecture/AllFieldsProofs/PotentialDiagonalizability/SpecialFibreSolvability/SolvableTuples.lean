import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TriangularMinors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.SpecialFibreSolvable
open Polynomial

theorem solStep {V : Type} [CommRing V] [IsDomain V] {n N : ℕ} (S : PadicHodge.SpecialFibreDatum V n N) {a b : S.Tp V}
    (hs : S.Sol a) (hl : S.SameLatticeChain a b ∨ S.IsFamilyEndpoints a b ∨ S.IsFamilyEndpoints b a) : S.Sol b := by
  rcases hl with e | ⟨H, hH, e⟩ | ⟨H, hH, e⟩
  · exact PadicHodge.SpecialFibreDatum.SameLatticeChain.sol S e hs
  · exact PadicHodge.TriangularMinors.sol_of_fam S hH 1 b (map_one _) fun ψ i => (e ψ i).2
  · exact PadicHodge.TriangularMinors.sol_of_fam S hH 0 b (map_zero _) fun ψ i => (e ψ i).1

end ArtinAllFieldsProofs.SpecialFibreSolvable
