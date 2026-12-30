import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.OfTwist
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.Main

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

theorem weak_chebotarev_holds : WeakChebotarevFunctionField := weak_chebotarev_of_constantTwistExists chebotarev_twist_holds

end FunctionFieldChebotarev
end G
end PadicSections
