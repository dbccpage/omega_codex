import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
open NumberField
namespace CyclicBaseChange
open RamanujanSelberg SolubleTowers
def CyclicBaseChangeConclusions (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] : Prop :=
  (IsTower K K' → C1 K K' ∧ BaseChangeExists K K') ∧ (IsGalois K K' → (Module.finrank K K').Prime → Criteria K K' ∧ Fibres K K')
def CyclicBaseChangeTotallyComplex : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field K'] [NumberField K'] [Algebra K K'],
  CyclicBaseChangeConclusions K K'
def BaseChangeAny : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'], CyclicBaseChangeConclusions K K'
end CyclicBaseChange
