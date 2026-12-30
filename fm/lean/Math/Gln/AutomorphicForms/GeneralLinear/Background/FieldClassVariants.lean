import Gln.AutomorphicForms.GeneralLinear.Background.FieldClasses
import Gln.AutomorphicForms.GeneralLinear.Background.CofiniteProducts

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.FieldClass
open GeneralLinearForms.SatakeSystemBackground

def Reach (K : Type) [Field K] [NumberField K] : Prop := ∃ C, FieldsBelow.IsSolubleClosedTransferClass C ∧ C K
def LevelPlaces {K : Type} [Field K] [NumberField K] (S : Finset (Pl K)) : Prop := ∃ N : ℕ, FieldsBelow.OvN N S
def LiftsAndProducts : Prop := ∀ (K : Type) [Field K] [NumberField K], WeakBaseChangeThreeQuadraticSteps K ∧ (Reach K → ∀ S : Finset (Pl K), LevelPlaces S → ProductsExactOff S)
def ReachOfTransfers : Prop := SatakeSystemBackground.LiftsAndProducts → (FieldsBelow.TransfersInClass (fun _ _ _ => True) → ∀ (K : Type) [Field K] [NumberField K], Reach K) ∧
  ∀ d ≤ 4, FieldsBelow.TransfersAlongSteps d → ∀ (K : Type) [Field K] [NumberField K], FieldsBelow.Wide d K → Reach K

end GeneralLinearForms.FieldClass
