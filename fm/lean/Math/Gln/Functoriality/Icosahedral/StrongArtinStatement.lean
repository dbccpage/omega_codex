import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
open NumberField
namespace IcosahedralArtin.StrongArtinStatements
def StrongArtinRankTwo : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F ∨ IsCMField F → SolubleTowers.ArtinIf F fun N _ => N = 2
end IcosahedralArtin.StrongArtinStatements
