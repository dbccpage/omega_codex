# MUB6 wall verification bundle — entry points.
# Requires CPython >= 3.11.  The proof paths are standard-library-only;
# pytest (and numpy/sympy for the provenance modules) are only needed
# for `make test`.

.PHONY: verify-global test

# Referee-facing proof checker for the global theorem
# max f = (88+3*sqrt(6))/100.  Stdlib-only, shares no code with the
# construction pipeline; loads the stored exact Q, rebuilds the
# canonical triple from first principles, and re-proves the polynomial
# identity (full symbolic expansion) and exact PSD (kernel kill +
# strict dominance + complement invertibility).  ~150 s / ~0.9 GB on
# commodity hardware; reference transcript at
# evidence/verify-global-certificate-run-log-2026-06-12.txt.
verify-global:
	python3 verify_global_certificate.py

test:
	python3 -m pytest tests -q
