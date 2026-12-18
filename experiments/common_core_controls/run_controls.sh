#!/usr/bin/env bash
# Slice C controls runner. Records exit codes; fails if either suite fails.
set -u
cd "$(dirname "$0")"
LEAN="${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean}"
echo "== lean version =="; "$LEAN" --version
echo "== Controls.lean (core-only, no imports) =="
"$LEAN" Controls.lean > lean_output.txt 2>&1; lean_exit=$?
cat lean_output.txt; echo "LEAN_EXIT=$lean_exit"
echo "== controls.py (exact exhaustive) =="
python3 controls.py > python_output.txt 2>&1; py_exit=$?
cat python_output.txt; echo "PYTHON_EXIT=$py_exit"
grep -nwE 'sorry|admit' Controls.lean; grep -nE '^\s*axiom\s' Controls.lean && echo "FORBIDDEN_TOKEN_FOUND" || echo "no sorry/admit/axiom declarations"
if [ "$lean_exit" -ne 0 ] || [ "$py_exit" -ne 0 ]; then exit 1; fi
echo "ALL CONTROLS PASSED"
