import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.AllFields
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers

def St_real : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (S : Finset (Pl K)) (v : Pl K), OvN N S → v ∉ S →
  ∃ (F' : Type) (_ : Field F') (_ : NumberField F') (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (_ : Algebra F' K'),
    IsTotallyReal F' ∧ IsGalois ℚ F' ∧ ∃ N' : ℕ, N ∣ N' ∧ N' ≠ 0 ∧ 6 * discr K' ∣ N' ∧
      ∃ v' : Pl K', v'.under (𝓞 K) = v ∧ (N' : 𝓞 K') ∉ v'.asIdeal ∧ v'.asIdeal.inertiaDeg (𝓞 K) = 1 ∧ HasResidueDegreeOne F' v'

end GeneralLinearForms.AllFields
