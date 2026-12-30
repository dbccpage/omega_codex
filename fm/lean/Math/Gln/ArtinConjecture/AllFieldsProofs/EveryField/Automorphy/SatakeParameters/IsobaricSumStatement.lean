import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.UnitarityStatement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.TwistStatement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.CuspFormStatement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.CardinalityStatement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.FrobeniusStatement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.ElementarySymmetricStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField

def Step5J : Prop := S5Unit → S5Twist → S5Form → S5Card → S5Frob → S5Esymm → Step5

end ArtinAllFieldsProofs.EfAuto
