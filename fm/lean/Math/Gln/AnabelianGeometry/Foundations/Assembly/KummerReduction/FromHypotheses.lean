import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import Gln.AnabelianGeometry.Foundations.LocalFields.Teichmuller.Lift
import Gln.AnabelianGeometry.Foundations.Assembly.ConstantBaseChange.Main
import Gln.AnabelianGeometry.Foundations.Assembly.KummerClasses.Main

namespace PadicSections
namespace G

theorem h0_of_open (hY : KummerReductionSourceData.ReductionHypothesisOfKummer) (hM : KummerReductionSourceData.ModelsWithoutBaseChange) (hT : KummerReductionSourceData.TgtEx) (hC : KummerReductionSourceData.CoreM) :
    FiniteFieldElementStatement :=
  KummerReductionSourceData.top' KummerReductionSourceData.kummerSourceDichotomy_holds KummerReductionSourceData.constantBaseChange_holds hY teichmuller_lift_exists_holds hM hT hC

end G
end PadicSections
