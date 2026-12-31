#!/usr/bin/env bash
# The checks, one name each. CI runs exactly these (.github/workflows/symbol-game-pr.yml).
#   tools/check.sh rust python demo contracts lean fixtures      # or any of them
# rust, python and demo need Rust, and Python with requirements.txt.
# contracts needs the commit before the modules were retired. lean and fixtures need Lean and Mathlib.
set -euo pipefail
cd "$(dirname "$0")/.."

engine() { # build this checkout and point every caller at that binary
  cargo build --locked --quiet
  export SG_ENGINE="$PWD/target/debug/sg"
}

rust() {
  rustc --version && cargo --version
  cargo fmt --check
  cargo clippy --locked --all-targets -- -D warnings
  cargo test --locked
}

python() {
  python3 --version
  python3 -m pytest -q -p no:cacheprovider
}

demo() {
  engine
  python3 demo.py | diff tests/fixtures/demo.txt -
  echo "the demonstration printed what is recorded"
}

contracts() { python3 tools/audit_contracts.py --search; }

lean() { # every supported theorem compiles and rests on Lean's standard axioms only
  (
    cd ../lean
    lake env lean --version
    lake build DiscreteCochainRetractionAndInvolutions Rewriting HostFixtures SymbolGame OmegaEngine Protocol Supplement >"$out/build.log" 2>&1 ||
      { grep -A5 "^error" "$out/build.log" || tail -40 "$out/build.log"; exit 1; }
    # An unproved theorem in a supported file fails here; the ledger lists those in the older files.
    if grep -E "^warning: (DiscreteCochain|Rewriting|HostFixtures).*sorry" "$out/build.log"; then exit 1; fi
    lake env lean AxiomLedger.lean >"$out/axioms.json" || { head -20 "$out/axioms.json"; exit 1; }
  )
  diff axiom_ledger.json "$out/axioms.json"
  echo "axiom ledger is current"
}

fixtures() { # Lean answers the shared cases, then new ones; Rust must agree with both
  engine
  local cases=tests/fixtures/host_cases.jsonl seed="${SG_SEED:-77}"
  answer <"$cases" >"$out/again.jsonl"
  diff "$cases" "$out/again.jsonl" | cut -c1-300
  echo "Lean gives the recorded answers"
  echo "new cases, seed $seed"
  python3 tools/make_cases.py "$seed" 400 | answer >"$out/new.jsonl"
  SG_CASES="$out/new.jsonl" cargo test --locked --test fixtures
}
answer() { (cd ../lean && lake env lean --run HostFixtures.lean); }

out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
for name in "${@:-rust}"; do
  case "$name" in
  rust | python | demo | contracts | lean | fixtures) echo "== $name" && "$name" ;;
  *) echo "unknown check: $name" >&2 && exit 2 ;;
  esac
done
