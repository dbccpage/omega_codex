.PHONY: all check-contracts verify-scores test-oracles delta-manifest build-index clean

PY ?= py -3
RUNNER := ../../governance/rust/make_contract.py

all: check-contracts verify-scores test-oracles

check-contracts:
	$(PY) $(RUNNER) check-contracts --strict

verify-scores:
	$(PY) $(RUNNER) verify-scores --strict

test-oracles:
	$(PY) $(RUNNER) test-oracles

delta-manifest:
	$(PY) $(RUNNER) delta-manifest

build-index:
	$(PY) $(RUNNER) build-index

%.contract.score.yaml: %.rs
	$(PY) $(RUNNER) verify-scores --path $< --strict

clean:
	$(PY) -c "import pathlib, shutil; p = pathlib.Path('../../.cache/rust_governance_records.sqlite3'); p.unlink(missing_ok=True)"
