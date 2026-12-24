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
echo "== control files present and non-empty =="
for f in AdversarialControls.lean controls.py; do
  if [ ! -s "$f" ]; then echo "MISSING_OR_EMPTY $f"; fail=1; fi
done
echo "== forbidden proof declarations in AdversarialControls.lean =="
if grep -nwE 'sorry|admit|native_decide|sorryAx|ofReduceBool|Lean\.trustCompiler|unsafe|partial|implemented_by|extern' AdversarialControls.lean \
   || grep -nE '^[[:space:]]*(private[[:space:]]+|local[[:space:]]+)?axiom[[:space:]]' AdversarialControls.lean; then
  echo "FORBIDDEN_TOKEN_FOUND"; fail=1
else
  echo "no forbidden proof declarations"
fi
# Every theorem declaration must be auditable below: only column-0
# `theorem NAME` declarations are extracted for #print axioms, so any
# private/protected/indented/attribute-prefixed theorem (which would
# evade the audit) fails closed, as does a file with no theorems.
theorem_count="$(grep -cE '^theorem [A-Za-z0-9_]+' AdversarialControls.lean 2>/dev/null || true)"
theorem_decl_count="$(grep -cE '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?theorem[[:space:]]' AdversarialControls.lean 2>/dev/null || true)"
attr_theorem_count="$(grep -cE '^@\[.*\][[:space:]]+(private[[:space:]]+|protected[[:space:]]+)?theorem[[:space:]]' AdversarialControls.lean 2>/dev/null || true)"
theorem_count="${theorem_count:-0}"; theorem_decl_count="${theorem_decl_count:-0}"
attr_theorem_count="${attr_theorem_count:-0}"
echo "THEOREM_COUNT auditable=$theorem_count declared=$theorem_decl_count attr_prefixed=$attr_theorem_count"
if [ "$theorem_count" -eq 0 ] || [ "$theorem_count" -ne "$theorem_decl_count" ] \
   || [ "$attr_theorem_count" -ne 0 ]; then
  echo "UNAUDITED_THEOREM_DECLARATION"; fail=1
fi
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
echo "== AdversarialControls.lean (core-only, no imports) =="
"$LEAN" AdversarialControls.lean > "$WORK/lean_output.txt" 2>&1; lean_exit=$?
cat "$WORK/lean_output.txt"; echo "LEAN_EXIT=$lean_exit"
[ "$lean_exit" -ne 0 ] && fail=1
if grep -q 'sorryAx' "$WORK/lean_output.txt"; then echo "SORRY_AX_FOUND"; fail=1; fi
echo "== exhaustive axiom audit (every theorem declaration) =="
audit="$WORK/audit.lean"
cat AdversarialControls.lean > "$audit"
grep -oE '^theorem [A-Za-z0-9_]+' AdversarialControls.lean \
  | awk '{print "#print axioms SliceC." $2}' >> "$audit"
"$LEAN" "$audit" > "$WORK/axiom_output.txt" 2>&1; audit_exit=$?
cat "$WORK/axiom_output.txt"; echo "AXIOM_AUDIT_EXIT=$audit_exit"
[ "$audit_exit" -ne 0 ] && fail=1
if grep -q 'sorryAx' "$WORK/axiom_output.txt"; then echo "SORRY_AX_FOUND"; fail=1; fi
# Parse each bracketed axiom list into names and reject any name outside
# the allowed set, in any position. (The previous line-filter removed
# every fragment containing ']' or 'depends on axioms:', so an
# unauthorized axiom fired only in a middle list position.)
if grep -oE 'depends on axioms: \[[^]]*\]' "$WORK/axiom_output.txt" \
   | sed -E 's/.*\[//; s/\].*//' | tr ',' '\n' \
   | sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' \
   | grep -vE '^(propext|Quot\.sound|Classical\.choice)$' \
   | grep -q '[A-Za-z]'; then
  echo "UNAUTHORIZED_AXIOM_FOUND"; fail=1
fi
echo "== controls.py (exact exhaustive reference model) =="
python3 controls.py > "$WORK/python_output.txt" 2>&1; py_exit=$?
cat "$WORK/python_output.txt"; echo "PYTHON_EXIT=$py_exit"
[ "$py_exit" -ne 0 ] && fail=1
# Exit 0 alone does not establish the controls ran (an empty/truncated
# controls.py exits 0); require the success marker it prints last.
if ! grep -q '^ALL PYTHON CONTROLS PASSED$' python_output.txt; then
  echo "PYTHON_MARKER_MISSING"; fail=1
fi
if [ "$fail" -ne 0 ]; then echo "CONTROLS FAILED"; exit 1; fi
echo "ALL CONTROLS PASSED"
