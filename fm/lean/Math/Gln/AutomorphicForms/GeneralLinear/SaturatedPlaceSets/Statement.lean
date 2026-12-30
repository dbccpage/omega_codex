import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.NearlyEquivalentForms

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.SaturatedPlaceSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets

def St_sat : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (Pl K)), ∃ S' ⊇ S, LevelPlaces S'

end GeneralLinearForms.SaturatedPlaceSets
