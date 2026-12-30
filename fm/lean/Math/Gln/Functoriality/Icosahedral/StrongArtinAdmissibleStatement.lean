import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
open NumberField
namespace IcosahedralArtin.StrongArtinStatements
def StrongArtinRankTwoAdmissible : Prop := ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → SolubleTowers.ArtinIf F fun N _ => N = 2
def StrongArtinA5Admissible : Prop := ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F →
  SolubleTowers.ArtinIf F fun _ ρ => Nonempty ((ρ.range ⧸ Subgroup.center ρ.range) ≃* alternatingGroup (Fin 5))
end IcosahedralArtin.StrongArtinStatements
