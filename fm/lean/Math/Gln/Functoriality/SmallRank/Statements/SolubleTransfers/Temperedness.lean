import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
open NumberField RamanujanSelberg
namespace SolubleTowers
def TemperedAll : Prop := ∀ (K : Type) [Field K] [NumberField K], Admissible K → ∀ f : Form K, f.IsTemperedAtAlmostAllPlaces → f.Tempered
end SolubleTowers
