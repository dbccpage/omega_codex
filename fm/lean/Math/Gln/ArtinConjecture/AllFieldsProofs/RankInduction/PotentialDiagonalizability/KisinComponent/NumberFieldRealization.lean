import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.LocalSteps
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KrasnerRealisation.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem realise (𝒦' : PField p) (h : FiniteDimensional ℚ_[p] 𝒦') :
    ∃ (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p), Realises 𝒦' k P j :=
  ArtinAllFieldsProofs.KrasnerRealisation.exists_realises 𝒦' h

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
