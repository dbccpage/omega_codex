#!/usr/bin/env bash
# QC-H1-03 finite core checks. AuthorityEffect: None; staged only.
set -euo pipefail
cd "$(dirname "$0")"

LEAN="${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}"
"$LEAN" --version
python3 --version

echo "== forbidden-token scan (Lean sources) =="
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom\b|\bFloat\b' \
    QcH103.lean Audit.lean; then
  echo "FAIL: forbidden token found" >&2
  exit 1
fi
echo "clean"

echo "== hype-word scan (all staged text) =="
if grep -niE '\b(proves|guarantees|fundamentally|universal|impossible|clearly|obviously|simply|merely)\b' \
    QcH103.lean Audit.lean check_qc_h1_03.py README.md; then
  echo "FAIL: hype word found" >&2
  exit 1
fi
echo "clean"

echo "== Lean kernel check (core/Init only, no imports in QcH103.lean) =="
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
"$LEAN" -o "$TMP/QcH103.olean" QcH103.lean
echo "QcH103.lean: OK"

echo "== axiom audit =="
LEAN_PATH="$TMP" "$LEAN" Audit.lean

echo "== Python exact-Fraction mirror =="
python3 check_qc_h1_03.py
