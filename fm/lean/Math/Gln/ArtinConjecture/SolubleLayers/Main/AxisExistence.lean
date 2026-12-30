import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicCharacterModule.AxisData
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.RestrictionSurjective
open ArtinGalois.AutomorphyLiftingGlobalData ArtinGaloisProofs.InvolutionExistence in
theorem ArtinSoluble.Main.b2_exists_holds {B : ArtinGalois.Fam.Base} (Δ : ArtinSoluble.Main.Data B) : ArtinGalois.Data.CExists Δ.d9 ∧ ArtinGalois.Data.AxisExist Δ.d9 :=
  ⟨conjugationExistsOfOnto_holds ArtinGalois.BNodes6.i9Onto_holds _ _ _ _ _ _ _ _ _ Δ.d9, ArtinGalois.AutomorphyLiftingGlobalData.c_axis_holds _ _ _ _ _ _ _ _ _ Δ.d9⟩
