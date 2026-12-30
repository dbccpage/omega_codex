import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
open NumberField
namespace IcosahedralArtin.StrongArtinStatements
def StrongArtinA5 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F ∨ IsCMField F →
  SolubleTowers.ArtinIf F fun _ ρ => Nonempty ((ρ.range ⧸ Subgroup.center ρ.range) ≃* alternatingGroup (Fin 5))
end IcosahedralArtin.StrongArtinStatements
