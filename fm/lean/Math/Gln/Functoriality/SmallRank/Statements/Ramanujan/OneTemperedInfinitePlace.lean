import Gln.Functoriality.SmallRank.Statements.Ramanujan.Temperedness
namespace CyclicBaseChange
open RamanujanSelberg
def OneInf : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, (∃ τ, IsTemperedAtInfinitePlace τ f.φ) → f.Tempered
end CyclicBaseChange
