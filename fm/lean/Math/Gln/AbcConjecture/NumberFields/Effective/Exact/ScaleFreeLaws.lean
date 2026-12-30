import Gln.AbcConjecture.NumberFields.Effective.Exact.ContactTorsion
import Gln.AbcConjecture.NumberFields.Effective.Exact.TaylorCoefficients
import Gln.AbcConjecture.NumberFields.Effective.Exact.CongruenceLevel
import Gln.AbcConjecture.NumberFields.Effective.Exact.CongruentLevel
import Gln.AbcConjecture.NumberFields.Effective.Exact.GroupInvariance
import Gln.AbcConjecture.NumberFields.Effective.Exact.TwistBounds
import Gln.AbcConjecture.NumberFields.Effective.Exact.TwistedDegreeSupermodular
import Gln.AbcConjecture.NumberFields.Effective.Exact.FiltrationIntervalCut
import Gln.AbcConjecture.NumberFields.Effective.Exact.TruncatedIndexInequalities
import Gln.AbcConjecture.NumberFields.Effective.Exact.TruncatedIndexInvariance
import Gln.AbcConjecture.NumberFields.Effective.Exact.BusemannRayLemma
import Gln.AbcConjecture.NumberFields.Effective.Exact.CrossDefect

namespace AbcNumberFields.E.Exact

theorem laws : Out :=
  out_of sum_contactTorsion_mul_log_le gam_le_img_taylor exactFifthStageOfSecond_holds exists_mul_lenAt_le_tot twist_smul_invariant
    twist_lipschitz twist_box phi_add_iotaOff_le rest_window lenAt_laws_off_prime truncatedIndex_renaming_invariant busemann_boxSum_ray_lower_bound
    crossDefect_smul_le_col

end AbcNumberFields.E.Exact
