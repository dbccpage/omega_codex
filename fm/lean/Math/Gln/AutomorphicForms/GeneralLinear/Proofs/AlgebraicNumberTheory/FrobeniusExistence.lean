import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain RamanujanSelberg Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LegendreFrobeniusExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.NumberFieldPlaces

section gal
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

instance isInv [IsGalois k L] : Algebra.IsInvariant (𝓞 k) (𝓞 L) Gal(L/k) := by
  have h := (Algebra.isInvariant_of_isGalois (𝓞 k) k L (𝓞 L)).isInvariant
  refine ⟨fun b hb => h b (fun g => ?_)⟩
  change galRestrict (𝓞 k) k L (𝓞 L) g b = b
  apply FaithfulSMul.algebraMap_injective (𝓞 L) L
  rw [algebraMap_galRestrict_apply]
  exact congrArg (algebraMap (𝓞 L) L) (hb g)

theorem frob_exists [IsGalois k L] (W : Pl L) :
    ∃ σ : Gal(L/k), IsArithFrobAt (𝓞 k) σ W.asIdeal := by
  have := W.isMaximal
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 k) Gal(L/k) W.asIdeal

end gal

end GeneralLinearForms.Proofs₂.LegendreFrobeniusExistence
