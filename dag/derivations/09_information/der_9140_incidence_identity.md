# DER-9140 · Local distinction and cross-incidence identity

The model supplies an index type, two poles per incidence, and a proposed relation linking poles across incidences. It requires the two poles of each incidence to have distinct occupants. Agreement on each local equality test does not settle whether different incidences reuse an occupant. The shared and fresh fillings give that obstruction. [Source derivation and checks](incidence_identity.md).

The generated equivalence relation describes the identities forced by the supplied links. A locally distinct filling respecting the links exists exactly when that equivalence leaves the two poles distinct at each incidence. When this holds, the quotient carries a filling through which all respecting fillings factor uniquely. Adding one proposed equality tests whether that equality can occur in some completion. The three-link fixture collapses a local pair, while any two of its links have a completion.

The incidence index, poles, equality test, and proposed links are supplied. The directionless single-orbit result motivates the local question. A rule producing further incidences or their links from a single orbit is a separate obligation.

[DAG](../../derivation_dag.json) · [Atlas claim](../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9140) · [Lean](../../../lean4/IncidenceIdentity.lean) · [Lean receipt](../integration/evidence/lean_receipts/incidence_identity_verification.json) · [Rust cases](../../../code/rust/tests/spine/distinction.rs).
