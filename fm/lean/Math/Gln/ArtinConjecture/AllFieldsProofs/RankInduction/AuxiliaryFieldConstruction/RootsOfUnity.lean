import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Existence
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedEnlargement.Main
noncomputable section
namespace ArtinAllFieldsProofs.AuxiliaryFieldChoice
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def ContainsPrimeToPRoots (M : PField p) : Prop :=
  ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∀ ζ : PadicAlgCl p, ζ ^ m = 1 → ζ ∈ M

theorem exists_plainTower_containsPrimeToPRoots (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) (h : CompatibleRootsHypotheses 𝒦 π x) :
    ∃ M : PField p, IsPlainTowerUnion 𝒦 π x M ∧ ExInt M ∧ ContainsPrimeToPRoots M :=
  ArtinAllFieldsProofs.UnramifiedExtensionBasis.main 𝒦 π x (exists_M 𝒦 π x h)

end ArtinAllFieldsProofs.AuxiliaryFieldChoice
