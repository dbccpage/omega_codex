import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.Statements.Statements.LocalLanglands.WeilDeligneOperations
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
open LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary
def OpSum : Prop := ∀ (x : LF) (ι : Type) [Fintype ι] (d : ι → ℕ) (V : ∀ i, WD x (d i)) (s : ι → ℂ),
  OneClass fun U : WD x (∑ i, d i) => WD.IsSum V s U
def OpSym : Prop := ∀ (x : LF) k (V : WD x 2), OneClass fun U : WD x (k + 1) => V.IsSym k U
def ModelExtendsAlong : Prop := ∀ x y (e : Ext x y) (M : LocalFieldModel x), ∃ M' : LocalFieldModel y, ModelLiesOver e M M' 1
end WeilDeligneDictionary
