import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.KummerLayers
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.AuxiliaryFieldConstruction.Main
noncomputable section
namespace ArtinAllFieldsProofs.AuxiliaryFieldChoice
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem exists_M (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) (h : CompatibleRootsHypotheses 𝒦 π x) :
    ∃ M : PField p, IsPlainTowerUnion 𝒦 π x M ∧ ExInt M :=
  ArtinAllFieldsProofs.TrinomialRootField.exists_M_of_layer 𝒦 π x h fun L hT hL hW hx S hS N₀ => layer 𝒦 L x hT hL hW hx S hS N₀

end ArtinAllFieldsProofs.AuxiliaryFieldChoice
