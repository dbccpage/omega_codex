import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TowerLiftsInductions

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.FieldFamilies
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.FieldsTogether GeneralLinearForms.WeakTransferTowers GeneralLinearForms.SatakeUniqueness GeneralLinearForms.SphericalVectors

def ConjugationIffTotallyRealOrCM : Prop := ∀ (k : Type) [Field k] [NumberField k], HasUniformConjugation k ↔ TotallyRealOrCM k
def CommonGaloisOverfield : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'], ∃ (L : Type) (_ : Field L) (_ : NumberField L), IsGalois ℚ L ∧ Nonempty (k →+* L) ∧ Nonempty (k' →+* L) ∧ (TotallyRealFields k → TotallyRealFields k' → TotallyRealFields L) ∧ (HasUniformConjugation k → HasUniformConjugation k' → HasUniformConjugation L)
def St_box : Prop := RamanujanSelberg.TotallyRealFunctorialityTheorem → TransfersInClass TotallyRealFields
def ReachIffSolubleTowerOverTotallyReal : Prop := ∀ (K : Type) [Field K] [NumberField K], (Reach K ↔ Abv TotallyRealFields K) ∧ ∀ C : NumberFieldClass, C K → Abv C K
def FieldFamiliesHold : Prop := FieldFamiliesOfTransfers

end GeneralLinearForms.FieldFamilies
