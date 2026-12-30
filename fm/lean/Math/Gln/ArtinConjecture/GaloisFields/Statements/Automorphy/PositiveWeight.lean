import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Loc ArtinGalois.Data
open DworkFamily.St (Fld Zb Ql AbsGaloisRat)
open ArtinGalois.BEnd (StepAt SameBreaks)
noncomputable section
namespace ArtinGalois.BNodes4

def CharacterSumsConnectedPos : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (b κ : ℕ)
  (χ χ' : Fin (2 * b + 1) → AbsGaloisRat → (Ql p)ˣ), 0 < κ → IsPadicPlace p k P →
  (∀ a, IsPotentiallyCrystallineAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ a)) → (∀ a, IsPotentiallyCrystallineAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ' a)) →
  StepAt k P b κ (TensorProductLifting.dg χ) → StepAt k P b κ (TensorProductLifting.dg χ') → SameBreaks k P κ (TensorProductLifting.dg χ) (TensorProductLifting.dg χ') →
  Approx k P (TensorProductLifting.dg χ) (TensorProductLifting.dg χ')
def CharacterSumsConnectedOfBreaks : Prop := B1_1 → CharacterSumsConnectedPos

end ArtinGalois.BNodes4
