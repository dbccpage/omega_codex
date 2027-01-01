import Coda.A.D01D02Records
import Coda.A.T01AnomalonTerminal
import Coda.A.T02ResidualNonCreation
import Coda.A.T03ToyAnomalonWitness
import Coda.A.Algebra

/-!
# CODA-A programme wrapper (binding only)

Re-exports kernels and reconstruction A algebra. Not a second theorem home.
AuthorityEffect: None.
-/

namespace CodaA

open CodaA

#print axioms closedResidual_is_anomalon
#print axioms openResidual_is_not_anomalon
#print axioms residual_not_auth
#print axioms authExtractor_empty
#print axioms authority_only_via_evidence
#print axioms firewall_toy
#print axioms toy_anomalon_exists
#print axioms firewall_from_toy_anomalon

end CodaA
