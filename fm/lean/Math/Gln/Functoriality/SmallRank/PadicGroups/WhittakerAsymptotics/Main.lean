import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.GeneralLinearBounds
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.FlatSectionStatements
namespace SymplecticTransfer
theorem tMat : SymplecticTransfer.MatrixObligation := fun _ _ _ _ _ _ _ hn hc hψ _ _ =>
  ⟨fun 𝒲 => ⟨LB.stMatG 𝒲 hc hψ, LB.whittakerBoundSp_of_ne_one 𝒲 hc hψ⟩, fun _ => ⟨LB.stMatGL hc hψ, LB.whittakerBoundGL_of_ne_one hn hc hψ⟩⟩
end SymplecticTransfer
