import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.TemperedRankinSelbergFiniteness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.BaseChangeIntermediate
def Claim : Prop := AllF fun k _ _ => WeakTensorProductExists k → ∀ π π' : RamanujanSelberg.Form k, Sph π.φ → Sph π'.φ → ∃ (r : ℕ) (τ : Fin r → RamanujanSelberg.Form k),
  ∀ π'' : RamanujanSelberg.Form k, Sph π''.φ → π''.IsTemperedAtAlmostAllPlaces → ∃ U : RamanujanSelberg.RealIsobaricSum k, IsSum U ∧ EqAtAlmostAllPlaces (isobaricSumDatum U) (cuspFormDatum π * cuspFormDatum π'') ∧
    ((∀ j, ¬ Pair.Near π'' (τ j)) → Pair (isobaricSumDatum U) (cuspFormDatum π') 0)
def NClaim : Prop := Main → Base → Claim
end ArtinGalois.TemperedRankinSelbergFiniteness
