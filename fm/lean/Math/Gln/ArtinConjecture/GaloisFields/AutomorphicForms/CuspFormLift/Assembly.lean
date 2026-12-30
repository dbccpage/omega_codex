import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormLift.Reduction
import Gln.ArtinConjecture.GaloisFields.Statements.PairingFiniteness.LiftAssembly
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormLift.RealPart
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LevelConductor
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalComponents
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ConductorAndParameter
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Main
set_option autoImplicit false
namespace ArtinGaloisProofs.FixedVectorLift

theorem cuspFormLiftOfPremises_of (hCo : ArtinGalois.AutomorphicHeckeAnalysis.CuspFormCharacterConductor.TwistConductorExponentBound) : ArtinGalois.AutomorphicHeckeAnalysis.CuspFormLiftPremises.CuspFormLiftOfPremises := by
  intro hI hL hB hA hInf hC
  have llc : LocalCorrespondence.LLC := AutomorphicRepMainTheorems.localLanglands.1
  have cd : WeilDeligneDictionary.Conductors := AutomorphicRepMainTheorems.conductors.2.1
  have lev : ArtinGalois.AutomorphicAnalyticInputs.LevCond := ArtinSoluble.X.A12.CLevCond_holds hI cd hA llc
  have cf : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂ := ArtinSoluble.X.A12.CCompF_holds hI llc hL hB hC
  have dict : ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat := ArtinSoluble.X.A12.conductorDictionaryOfArtin_holds hI hB cd hA llc hL hInf hC cf
  exact cuspFormLiftOfConductorCompat_of ArtinGalois.AutomorphicHeckeAnalysis.CuspFormCharacterConductor.infCharacterSumImaginary_holds hCo lev dict cf

end ArtinGaloisProofs.FixedVectorLift
