#!/usr/bin/env bash
# PR #1513 standalone reference-model controls runner. Fail-closed:
# any failed version check, forbidden-token scan, compilation, axiom
# audit, or Python assertion exits nonzero. These controls are
# independent reference models; they do NOT exercise canonical Aleph
# implementations (see AlephOwnerControls.lean, which requires the
# fm/lean Aleph closure and is built only in the integrated build).
set -u
cd "$(dirname "$0")" || exit 1
LEAN="${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean}"
fail=0
echo "== lean version (pinned 4.33.0 required) =="
version="$("$LEAN" --version 2>&1)" || { echo "LEAN_NOT_RUNNABLE"; exit 1; }
echo "$version"
case "$version" in
  *"version 4.33.0"*) ;;
  *) echo "WRONG_LEAN_VERSION"; exit 1 ;;
esac
echo "== forbidden proof declarations in AdversarialControls.lean =="
if grep -nwE 'sorry|admit|native_decide' AdversarialControls.lean \
   || grep -nE '^[[:space:]]*axiom[[:space:]]' AdversarialControls.lean; then
  echo "FORBIDDEN_TOKEN_FOUND"; fail=1
else
  echo "no forbidden proof declarations"
fi
echo "== AdversarialControls.lean (core-only, no imports) =="
"$LEAN" AdversarialControls.lean > lean_output.txt 2>&1; lean_exit=$?
cat lean_output.txt; echo "LEAN_EXIT=$lean_exit"
[ "$lean_exit" -ne 0 ] && fail=1
if grep -q 'sorryAx' lean_output.txt; then echo "SORRY_AX_FOUND"; fail=1; fi
echo "== exhaustive axiom audit (every theorem declaration) =="
audit="$(mktemp --suffix=.lean)"
trap 'rm -f "$audit"' EXIT
cat AdversarialControls.lean > "$audit"
grep -oE '^theorem [A-Za-z0-9_]+' AdversarialControls.lean \
  | awk '{print "#print axioms SliceC." $2}' >> "$audit"
"$LEAN" "$audit" > axiom_output.txt 2>&1; audit_exit=$?
cat axiom_output.txt; echo "AXIOM_AUDIT_EXIT=$audit_exit"
[ "$audit_exit" -ne 0 ] && fail=1
if grep -q 'sorryAx' axiom_output.txt; then echo "SORRY_AX_FOUND"; fail=1; fi
if grep -oE 'depends on axioms: \[[^]]*\]' axiom_output.txt \
   | tr ',' '\n' | grep -vE 'depends on axioms:|propext|Quot\.sound|Classical\.choice|\]' \
   | grep -q '[A-Za-z]'; then
  echo "UNAUTHORIZED_AXIOM_FOUND"; fail=1
fi
echo "== controls.py (exact exhaustive reference model) =="
python3 controls.py > python_output.txt 2>&1; py_exit=$?
cat python_output.txt; echo "PYTHON_EXIT=$py_exit"
[ "$py_exit" -ne 0 ] && fail=1
if [ "$fail" -ne 0 ]; then echo "CONTROLS FAILED"; exit 1; fi
echo "ALL CONTROLS PASSED"
