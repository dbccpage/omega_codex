import Coda.Or.D01D02Records
import Coda.Or.L01NonCreation
import Coda.Or.L02SupportSieve
import Coda.Or.T01SquareClassification
import Coda.Or.T02LimitAuthority
import Coda.Or.Algebra

/-!
# CODA-OR programme wrapper (binding only)

Re-exports kernels and reconstruction OR algebra. Not a second theorem home.
-/

-- Axiom audits
#print axioms CodaOr.completion_reflector_does_not_create_authority
#print axioms CodaOr.empty_support_sieve_implies_zero_authority
#print axioms CodaOr.exact_repair_is_closed
#print axioms CodaOr.limit_missing_terminalizer_lacks_authority
#print axioms CodaOr.omniversal_not_assumed
