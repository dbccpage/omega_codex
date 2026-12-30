import Gln.Functoriality.TensorProducts.Statements.TensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Basic
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.BlockUnipotent
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.LeviCentreFinite
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Descent
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.FrobeniusReciprocity
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.MonicPolynomialFactors
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Gln.Functoriality.SmallRank.Statements.MaassForms.ModerateGrowth
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.ModerateGrowth
import Gln.Functoriality.SmallRank.Statements.MaassForms.SatoTate
namespace AutomorphicRepresentation
def Parent : Prop := Functoriality ∧ ((MaassForm.Selberg ∧ MaassForm.Ramanujan) ∧ MaassForm.SelbergMod ∧ MaassForm.RamanujanMod) ∧ GT.Main ∧ GT.MainMod ∧
  RamanujanSelberg.TotallyRealFunctorialityTheorem ∧ ArtinSatoTate.Artin ∧ ArtinSatoTate.Dedekind ∧ ArtinSatoTate.SatoTate
def FunctorialityTensorTotallyComplex : Prop := Parent ∧ TensorProductsTotallyComplex ∧ RecUnique ∧ LanglandsConv
def Joint : Prop := Parent ∧ TensorProductsAdmissible ∧ RecUnique ∧ LanglandsConv
end AutomorphicRepresentation
