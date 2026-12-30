import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalSupport.Assembly
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.IdeleNormCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenfunctionCuspidalSupport

theorem detTwistSatakeParameters_holds : DetTwistSatakeParameters := by
  intro F _ _ n φ y hφ
  obtain ⟨⟨m, pos, χ, hc⟩, hn, -, hχ⟩ := ArtinGalois.IdeleNormCharacters.absT_holds F y
  dsimp only at hn
  subst hn
  refine ⟨ArtinGaloisProofs.e_tw.twist hc φ, ArtinGaloisProofs.e_tw.cusp_twist hc hφ, fun v a ha => ?_⟩
  have := ArtinGaloisProofs.e_tw.sat_twist hc ha (hχ v).1
  rwa [show (a.map fun x => ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((y : ℂ) * I) * x) = a.map fun b => b * (RamanujanSelberg.q v : ℂ) ^ ((y : ℂ) * I) from
    Multiset.map_congr rfl fun _ _ => mul_comm _ _] at this

end ArtinGaloisProofs.EigenfunctionCuspidalSupport
