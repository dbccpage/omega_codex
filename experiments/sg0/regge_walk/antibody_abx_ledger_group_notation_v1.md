# Antibody ABX-LEDGER-GROUP-NOTATION-001 (proposed; AuthorityEffect: None)

**Pattern rejected:** a compressed ledger or summary that writes an abelian group as `Z<n>` (or otherwise drops `/` or `^`), so a cyclic group Z/n and a free group Z^n become the same string.

**Observed instance:** RW-006. The claim text says "H2 is 0,0,Z,Z^3" and "H1 is ... Z/3+Z". The model's `ledger_line` says `H1=Z6/Z4/0/Z3+Z; H2=0/0/Z/Z3`. The ambiguous line was carried into the prompts of RW-007 and RW-008 (later rounds not checked), and is in `summary.json`.

**Rule:** a ledger line may state a group only as `Z/n` (cyclic), `Z^n` (free of rank n) or `Z`, or give a reference to the full claim (`RW-006 C3`) instead of a restated group. A bare `Z<digit>` is refused.

**Scope:** regge_walk ledger lines only. Evidence: the scan over RW-001 to RW-007 flags bare `Z<n>` in RW-005, RW-006 and RW-007. Only RW-006 (Z3) and RW-007 (Z2) have claims that use both Z/n and Z^n, so only those are truly ambiguous; the others are notation drift that the claims text can disambiguate. Not claimed valid for other notations (for example `Z_n`, `Z(n)`, or non-abelian groups) or other pipelines.

**Enforcement status:** CANDIDATE plus a scan-only check, `antibody_ledger_group_notation.py`. It compares ledger tokens against the same round's claims and prints findings. It does not edit records, is not wired into `run_walk.py`, and is not a gate.

**Unresolved obligations:**

1. Wire the check into the runner (or the prompt) for a later rerun. Not done here, to keep RW-001 to RW-030 comparable.
2. Test on a negative control. The check fires on any bare `Z<n>` that matches a claims token, so it over-flags drift that the claims disambiguate (see `claims_disagree_on_form`), and no false-negative test exists yet.
3. Check other lossy compressions (subscripts, Smith normal form tuples such as `(1,6)`).
4. Aleph IR coverage: an intermediate representation would need typed group constructors rather than strings. That is not designed here.
