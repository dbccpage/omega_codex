import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.Steinberg
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.DeligneHenniart
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.CharacterFiniteness.Main
import Gln.ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.TensorConductor.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistsAndBoundedness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.Induction
set_option autoImplicit false

theorem ArtinGaloisProofs.e_st.nSt_of_finSub (hFS : ArtinGalois.WeilRepBoundedConductorFiniteness.FinSub) : ArtinGalois.ComparisonReductions.NSt := by
  unfold ArtinGalois.ComparisonReductions.NSt ArtinGalois.LocalConstantReductions.NSt
  intro hL2 hP hLent hCs
  have llc : LocalCorrespondence.LLC := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have hWa := ArtinGalois.EL.weilRepFirstReduction_holds llc
  have hWb := ArtinGalois.EL.weilRepSecondReduction_holds llc hWa
  have hWc := ArtinGalois.EL.weilRepThirdReduction_holds llc hWa
  have hTC := ArtinGalois.ComparisonReductions.tensorConductorReduction_holds hL2 hP hLent hCs
  have hCF := ArtinGalois.BoundedConductorCharacters.nChrFin_holds llc hL2 hP hWb
  exact ArtinGaloisProofs.e_st.st_of (ArtinGalois.ConditionalReductions.nFinCond_holds hTC hCF llc hL2 hP hWa hWb hWc ArtinGalois.WeilRepBoundedConductorFiniteness.jordan_holds hFS) hCs

theorem ArtinGalois.ConditionalReductions.nSt_holds : ArtinGalois.ConditionalReductions.NSt := ArtinGaloisProofs.e_st.nSt_of_finSub
