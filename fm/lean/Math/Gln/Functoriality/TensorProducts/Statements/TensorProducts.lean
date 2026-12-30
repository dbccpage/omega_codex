import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
open NumberField
namespace AutomorphicRepresentation
def TensorAll (F : Type) [Field F] [NumberField F] (rec : LocalCorrespondence.Rec) : Prop :=
  ∀ n n' (π : Rep F n) (π' : Rep F n'), π.Cuspidal → π'.Cuspidal →
    ∃ (φ : Fam F n) (φ' : Fam F n') (ψ : Fam F (n * n')) (P : Rep F (n * n')),
      π.Rec rec φ ∧ π'.Rec rec φ' ∧ φ.IsTensorFamily φ' ψ ∧ P.Rec rec ψ
def TensorProductsTotallyComplex : Prop := LocalCorrespondence.LLC ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyComplex F], SolubleTowers.Admissible F → TensorAll F rec
def TensorProductsAdmissible : Prop := LocalCorrespondence.LLC ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → TensorAll F rec
def FunctorialityWithTensorProducts : Prop := Functoriality ∧ TensorProductsAdmissible
end AutomorphicRepresentation
