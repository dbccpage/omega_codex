import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.FromBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.PrincipalSeriesDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.ArchimedeanIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.ArchimedeanFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.QuadraticBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.BiquadraticBaseChange
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.MatrixCoefficients
namespace GT.H
theorem mbX' : TotallyRealFunctoriality.MbX := mbX ArchimedeanWhittakerTheory.Coef.coefI
theorem quadratic_baseChange_gl2_totallyComplex : QuadraticBaseChangeGL2Exists := baseChangeOfNiceness_holds nm dat cen (asmNice (asmArch mbX' (asmKey mbX' nm)))
theorem c3two (C : AutomorphicTensorProduct.Core) (t : CMBaseChange.ParahoricTensorTransfer) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (i : TensorProductLocalParameters.T4i) : C3two := c3_of asmTop quadratic_baseChange_gl2_totallyComplex C t S mbX' i
theorem c3twoCoh (h : UnitarySimilitudeShimura.HasCoh) : C3two := c3_coh asmTop quadratic_baseChange_gl2_totallyComplex ArchimedeanWhittakerTheory.Coef.coefI h
end GT.H
