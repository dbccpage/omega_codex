module

public import LGGR.NumberedClaims

@[expose] public section

export LGGR.Contingency (DefectContingency contingencyAt ngd_bounds egd_bounds contingencyAt_margins ngd_feasible_iff sharp_defect_endpoints egd_parity bounds_attained_at_100_80_80)

namespace DefectContingency
export LGGR.Contingency.DefectContingency (mk hasMargins joint ngd pgd reject)
end DefectContingency

namespace PaperAE004
scoped infixl:25 " ≃ " => BoundaryBijection
end PaperAE004
