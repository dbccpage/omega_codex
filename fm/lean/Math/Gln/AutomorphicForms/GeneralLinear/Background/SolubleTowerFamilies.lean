import Gln.AutomorphicForms.GeneralLinear.Background.SphericalAtRealPlace
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Defs
import Gln.AutomorphicForms.GeneralLinear.Background.NearlyEquivalentForms
import Gln.AutomorphicForms.GeneralLinear.Background.FieldClassVariants

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.FieldsTogether
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow

def Fam (C : NumberFieldClass) : Prop := (∀ (k : Type) [Field k] [NumberField k], C k → FieldClass.Reach k) ∧ (∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], C K → C k) ∧
  (∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'], C k → C k' → ∃ (L : Type) (_ : Field L) (_ : NumberField L), IsGalois ℚ L ∧ C L ∧ Nonempty (k →+* L) ∧ Nonempty (k' →+* L)) ∧ TransfersInClass C
def Abv (C : NumberFieldClass) : NumberFieldClass := fun K _ _ => ∀ 𝒯 : NumberFieldClass, (∀ (k : Type) [Field k] [NumberField k], C k → 𝒯 k) → Up 𝒯 → 𝒯 K
def FieldFamiliesOfTransfers : Prop := LiftsAndProducts → (TransfersInClass (fun _ _ _ => True) → Fam fun _ _ _ => True) ∧ (∀ d ≤ 4, TransfersAlongSteps d → (TransfersInClass TotallyRealFields → Fam TotallyRealFields) ∧ (TransfersInClass TotallyRealOrCM → Fam TotallyRealOrCM)) ∧
  (RamanujanSelberg.TotallyRealFunctorialityTheorem → TransfersInClass TotallyRealFields) ∧ ∀ (K : Type) [Field K] [NumberField K], (Reach K ↔ Abv TotallyRealFields K) ∧ ∀ C : NumberFieldClass, C K → Abv C K
def SolubleTowerConsequences : Prop := ∀ C, Fam C → ∀ (K : Type) [Field K] [NumberField K], Abv C K → FieldClass.Reach K ∧ StF ℚ K ∧ (RiemannHypothesisCuspForms ℚ → RiemannHypothesisCuspForms K) ∧
  ((∀ f : Form ℚ, Eigen f → f.IsTemperedAtAlmostAllPlaces) → ∀ f : Form K, Eigen f → f.IsTemperedAtAlmostAllPlaces)

end GeneralLinearForms.FieldsTogether
