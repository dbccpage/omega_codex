The Branch B pair differs under R34 because parallel-map equality fails when one edge is identity and the other a swap; it is equal only under the older scalar-Q view, so it is not a new separator for D_PRES. Branch A already satisfies the demand by finite enumeration of local-bijection orbits, while Branch B claims no additional admitted capacity. The checker is non-trivial, includes negative controls, and the host receipt is EXECUTED_PASS for the listed claims; unlisted or future-condition claims remain outside it.

```json
{"separating_witness_valid": false, "branch_verdict": "A_suffices", "preferred_branch": "A",
 "claims": [
  {"id": "RW-035.C-1", "assigned_status": "PROVED", "reason": "Pointwise products of local bijections form a product group, and the displayed transport action follows by cancellation."},
  {"id": "RW-035.C-2", "assigned_status": "PROVED", "reason": "Common endpoint relabellings are bijections, so equality of parallel total maps is preserved."},
  {"id": "RW-035.C-3", "assigned_status": "PROVED", "reason": "Relabelling conjugates closed endomaps; identity and, for bijections, conjugacy class, cycle type, and order are conjugacy invariants."},
  {"id": "RW-035.C-4", "assigned_status": "CHECKED", "reason": "Direct calculation gives (12)(01)(12)=(02) and changes the value at 0 from 1 to 2; checker PASS with negative control."},
  {"id": "RW-035.C-5", "assigned_status": "PROVED", "reason": "Bijective endpoint changes merely permute inputs and output fibers, preserving image, injectivity, surjectivity, constancy, and fiber-size multiset."},
  {"id": "RW-035.C-6", "assigned_status": "CHECKED", "reason": "The constant and swap two-state maps have image sizes 1 and 2 and no local-bijection transport between them; checker PASS."},
  {"id": "RW-035.C-7", "assigned_status": "CHECKED", "reason": "The swap fixes the identity two-state loop, giving a non-trivial stabilizer; C8 also permits differing mark cardinalities."},
  {"id": "RW-035.C-8", "assigned_status": "PROVED", "reason": "Bijective intertwiners are closed under composition and inverses; cardinality and image invariants block mismatched morphisms."},
  {"id": "RW-035.C-9", "assigned_status": "CHECKED", "reason": "The two-to-one quotient is compatible, non-bijective, non-invertible by cardinality, and collapses source states; checker PASS."},
  {"id": "RW-035.C-10", "assigned_status": "PROVED", "reason": "The stated contents of R34 contain only finite scalar, cellular, and state-map data, with no metric, connection, continuum, or curvature predicate."},
  {"id": "RW-035.C-11", "assigned_status": "PROVED", "reason": "Finite products of local bijections are finite and enumerable, so orbit signatures decide presentation equivalence and Branch A meets D_PRES."},
  {"id": "RW-035.C-12", "assigned_status": "REFUTED", "reason": "Branch A's finite permutation enumeration satisfies D_PRES without postulating any additional group."},
  {"id": "RW-035.C-13", "assigned_status": "REFUTED", "reason": "The C-4 three-state transposition witness changes exact loop entries and anchored values."},
  {"id": "RW-035.C-14", "assigned_status": "OPEN", "reason": "No admitted demand decides future lossy, partial, or cardinality-refining presentations."},
  {"id": "RW-035.C-15", "assigned_status": "OPEN", "reason": "Minimal algebra across alternative future representations and physical-gauge identifiability are unresolved."},
  {"id": "RW-035.C-16", "assigned_status": "ASSUMED", "reason": "The finite carriers, total edge semantics, and bijective-renaming boundary are inherited or stipulated, not derived here."}
 ],
 "checker_assessment": "non_trivial",
 "antibody_violations": [],
 "additional_residuals": [
  "The Branch-B identity/swap pair is not an R34-to-D_PRES separator; its scalar-Q distinction was already admitted in RW-033/R34.",
  "Mechanical checks cover only small finite carrier sizes; general finite claims rely on the visible general arguments.",
  "Claims C-10 and C-14 through C-16 are appropriately outside executable coverage.",
  "Lossy quotients, partial maps, and carrier refinement remain conditional on a future admitted demand."
 ],
 "summary": "Identity/swap is q-equal only for scalar Q; R34 already separates it, so no valid Branch-B escape witness. Branch A suffices by finite orbit enumeration. Checker is nontrivial and host-passed; general claims rely on visible finite arguments beyond small checked cases."}
```