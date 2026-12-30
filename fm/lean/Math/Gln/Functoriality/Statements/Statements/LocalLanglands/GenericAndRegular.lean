import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.SatakeNormalisation
import Gln.Functoriality.Statements.Statements.LocalLanglands.WeilDeligneOperations
open LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary
def AdjointLRegularAtOne {x : LF} {n : ℕ} (V : WD x n) : Prop :=
  ∀ (V' : WD x n) (U : WD x (n * n)) Φ, V.IsDual V' → V.IsTensorProductWD V' U → deg Φ = -1 → U.WeilDeligneLFactorInv Φ 1 ≠ 0
def GenericIffAdjointLRegular (r : Rec) : Prop := ∀ x n (σ : Irr x n), σ.Generic ↔ AdjointLRegularAtOne (r x n σ)
def Main : Prop := Operations ∧ ∀ a ε r, IsLocalLanglandsData a ε r → Satake r ∧ GenIff r ∧ GenericIffAdjointLRegular r
end WeilDeligneDictionary
