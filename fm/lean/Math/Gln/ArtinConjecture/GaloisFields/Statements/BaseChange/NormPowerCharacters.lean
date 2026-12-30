import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
open NumberField Complex
noncomputable section
namespace ArtinGalois.IdeleNormCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
def NormPowerCharacterExists : Prop := AllF fun F _ _ => ∀ t : ℝ, ∃ χ : RamanujanSelberg.Form F, χ.n = 1 ∧ Sph χ.φ ∧
  ∀ v, RamanujanSelberg.Sat v χ.φ {((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I)} ∧ ∀ y : (LocalCorrespondence.lf v).Kˣ, EL.loc χ v y = (‖(y : (LocalCorrespondence.lf v).K)‖ : ℂ) ^ (-(t * I))
end ArtinGalois.IdeleNormCharacters
