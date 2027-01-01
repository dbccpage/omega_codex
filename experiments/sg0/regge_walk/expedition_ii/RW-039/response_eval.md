The witness is valid: applying \(p\) then \(q\) sends token 0 to 2, while \(q\) then \(p\) sends it to 1, despite equal scalar sum 2 and multiset \(\{1,1\}\). Branch A’s tagged product succeeds conditionally; Branch B reduces to it and gains no separation, so both succeed but A is less demanding. The host receipt passes, and the checker has genuine assertions plus a negative control. No listed antibody is clearly violated.

```json
{
  "separating_witness_valid": true,
  "branch_verdict": "both_succeed",
  "preferred_branch": "A",
  "claims": [
    {"id": "RW-039.C-1", "assigned_status": "PROVED", "reason": "Projection, equality refinement, and coordinatewise composition follow directly from the tagged-product construction."},
    {"id": "RW-039.C-2", "assigned_status": "PROVED", "reason": "Conditional on C-14, the tagged product carries the recorded componentwise demands; minimality and uniqueness are expressly not claimed."},
    {"id": "RW-039.C-3", "assigned_status": "CHECKED", "reason": "The checker and scalar arithmetic verify equal sum/multiset and distinct token transport; receipt passed."},
    {"id": "RW-039.C-4", "assigned_status": "CHECKED", "reason": "Checker verifies the stated finite projection and concatenation cases, including permutation separation; receipt passed."},
    {"id": "RW-039.C-5", "assigned_status": "CHECKED", "reason": "Floyd-Warshall check gives route minimum 5 below direct 10; receipt passed."},
    {"id": "RW-039.C-6", "assigned_status": "CHECKED", "reason": "Checker verifies CHSH 82/29, normalized signed weights, all four moments, and a negative weight; receipt passed."},
    {"id": "RW-039.C-7", "assigned_status": "PROVED", "reason": "Function identities, composition closure, and associativity hold for total maps preserving fixed equations."},
    {"id": "RW-039.C-8", "assigned_status": "CHECKED", "reason": "Checker verifies the noninvertible two-to-one action-preserving map and all four maps between trivial two-state actions; receipt passed."},
    {"id": "RW-039.C-9", "assigned_status": "PROVED", "reason": "Certificates compose only through demands preserved by every adjacent map, yielding at most their intersection."},
    {"id": "RW-039.C-10", "assigned_status": "CHECKED", "reason": "Checker exhibits two nonempty partial maps with empty composite support; receipt passed."},
    {"id": "RW-039.C-11", "assigned_status": "REFUTED", "reason": "The checked noninvertible action-preserving map refutes universal invertibility and necessary groupoid structure."},
    {"id": "RW-039.C-12", "assigned_status": "OPEN", "reason": "No argument settles minimality, necessity, or uniqueness against future cross-component demands."},
    {"id": "RW-039.C-13", "assigned_status": "OPEN", "reason": "The record does not settle existence of composition structure beyond total maps and declared-demand intersections."},
    {"id": "RW-039.C-14", "assigned_status": "ASSUMED", "reason": "The inherited finite data and absence of undeclared cross-demand constraints are explicitly taken as assumptions."},
    {"id": "RW-039.C-15", "assigned_status": "REFUTED", "reason": "The checked equal-sum yet transport-distinct pair refutes sufficiency of a scalar-only presentation."},
    {"id": "RW-039.NEG-1", "assigned_status": "REFUTED", "reason": "The checker confirms a negative Fourier weight and CHSH 82/29>2, rejecting the nonnegative-global-distribution assertion."}
  ],
  "checker_assessment": "non_trivial",
  "antibody_violations": [],
  "additional_residuals": [
    "Branch B's witness separates scalar-only from ordered transport, not Branch B from Branch A.",
    "Future cross-coordinate constraints and higher transition-composition rules remain unresolved.",
    "Checks are finite and do not establish universal minimality or necessity."
  ],
  "summary": "Witness valid (0->2 vs 0->1; equal sum 2 and multiset). Tagged product suffices; local-chart B is equivalent and offers no separation, so A is preferred. Checks execute and include a genuine negative control. Minimality and future cross-coordinate or higher-transition questions remain open."
}
```