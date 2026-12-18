#!/usr/bin/env bash
# ANA-051 reconstructed-kernel build + axiom audit + regression controls.
# Fail-closed: any failure exits nonzero.  Pinned Lean v4.33.0, explicit
# dependency order, isolated temp build dir, only the explicit module list
# below is copied out of this directory (no resolution against historical
# modules elsewhere in the repo), .olean files exist only in the temp dir.
# AuthorityEffect: None.
#
# Usage:  bash build_reconstructed.sh
# Env:    LEAN_BIN      (default ~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean;
#                        version is verified to be 4.33.0 regardless)
#         EXPECTED_HEAD (if set and git HEAD is resolvable, mismatch fails;
#                        recorded in the receipt either way)
#         RECEIPT_OUT   (if set, receipt markdown is also written there)
#         KEEP_BUILD=1  (keep the temp build dir; default: removed on exit)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PINNED_VERSION="4.33.0"
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean}"
EXPECTED_HEAD="${EXPECTED_HEAD:-}"
RECEIPT_OUT="${RECEIPT_OUT:-}"

# Explicit dependency order, from the modules' own import lines:
#   DiscreteStructures, PFP, Recovered, RecoveredMechanisms: no imports
#   SymbolGame -> DiscreteStructures
#   GrammarRewriting -> SymbolGame
#   ProjectionFidelity -> GrammarRewriting
#   NormalForms -> DiscreteStructures
#   OmegaEngine -> PFP, DiscreteStructures
#   Frontier -> GrammarRewriting, ProjectionFidelity, OmegaEngine, PFP, NormalForms
#   Examples -> Frontier
MODULES=(DiscreteStructures PFP Recovered RecoveredMechanisms SymbolGame
         GrammarRewriting ProjectionFidelity NormalForms OmegaEngine
         Frontier Examples)
CONTROLS="RegressionControls"
ALLOWED_AXIOMS="propext Classical.choice Quot.sound"

fail() { echo "FAIL: $*" >&2; [ -n "${RECEIPT:-}" ] && [ -f "$RECEIPT" ] && cat "$RECEIPT" >&2; exit 1; }

[ -x "$LEAN_BIN" ] || fail "pinned Lean not found/executable: $LEAN_BIN"
TOOLCHAIN_VERSION="$("$LEAN_BIN" --version)"
case "$TOOLCHAIN_VERSION" in
  *"version $PINNED_VERSION"*) ;;
  *) fail "toolchain is not pinned v$PINNED_VERSION: $TOOLCHAIN_VERSION" ;;
esac
command -v python3 >/dev/null 2>&1 || fail "python3 required for axiom-audit generation"

# No committed .olean next to the sources.
if compgen -G "$SCRIPT_DIR/*.olean" >/dev/null; then
  fail ".olean present in source dir $SCRIPT_DIR (must not be committed)"
fi
for m in "${MODULES[@]}" "$CONTROLS"; do
  [ -f "$SCRIPT_DIR/$m.lean" ] || fail "missing source $SCRIPT_DIR/$m.lean"
done

# HEAD: actual git HEAD if resolvable, else EXPECTED_HEAD as supplied.
ACTUAL_HEAD=""
if git -C "$SCRIPT_DIR" rev-parse HEAD >/dev/null 2>&1; then
  ACTUAL_HEAD="$(git -C "$SCRIPT_DIR" rev-parse HEAD)"
fi
if [ -n "$EXPECTED_HEAD" ] && [ -n "$ACTUAL_HEAD" ] && [ "$EXPECTED_HEAD" != "$ACTUAL_HEAD" ]; then
  fail "git HEAD $ACTUAL_HEAD != EXPECTED_HEAD $EXPECTED_HEAD"
fi
RECORDED_HEAD="${ACTUAL_HEAD:-$EXPECTED_HEAD}"
[ -n "$RECORDED_HEAD" ] || RECORDED_HEAD="(unresolved: no git HEAD, no EXPECTED_HEAD)"
HEAD_SOURCE="git"
[ -n "$ACTUAL_HEAD" ] || HEAD_SOURCE="EXPECTED_HEAD (git HEAD not resolvable here)"

BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/ana051-reconstructed-build.XXXXXX")"
cleanup() { [ "${KEEP_BUILD:-}" = "1" ] || rm -rf "$BUILD_DIR"; }
trap cleanup EXIT
RECEIPT="$BUILD_DIR/receipt.md"
: > "$RECEIPT"
log() { echo "$*" >> "$RECEIPT"; }

log "# ANA-051 reconstructed kernel — build receipt"
log ""
log "- Date (UTC): $(date -u +%Y-%m-%dT%H:%M:%SZ)"
log "- HEAD: \`$RECORDED_HEAD\` (source: $HEAD_SOURCE)"
log "- Toolchain: \`$LEAN_BIN\`"
log "- Toolchain version: \`$TOOLCHAIN_VERSION\` (pinned v$PINNED_VERSION, verified)"
log "- Source dir: \`$SCRIPT_DIR\`"
log "- Build dir: isolated temp dir (removed on exit unless KEEP_BUILD=1);"
log "  only the explicit modules below plus $CONTROLS.lean were copied into it;"
log "  LEAN_PATH pointed only at the temp dir, so no historical module"
log "  elsewhere in the repo could be resolved. No .olean in source dir"
log "  (checked before and after); .olean files exist only in the temp dir."
log "- Allowed axioms: $ALLOWED_AXIOMS (anything else, incl. sorryAx, fails)"
log ""
log "## Module build (explicit dependency order)"
log ""
log "| # | module | imports | exit | seconds |"
log "|---|--------|---------|------|---------|"

# Copy only the explicit files.
for m in "${MODULES[@]}" "$CONTROLS"; do
  cp "$SCRIPT_DIR/$m.lean" "$BUILD_DIR/$m.lean"
done

# Every import in the copied files must name an explicit module above.
python3 - "$BUILD_DIR" "${MODULES[@]}" "$CONTROLS" <<'PY' || fail "import outside explicit module list"
import pathlib, re, sys
build = pathlib.Path(sys.argv[1]); allowed = set(sys.argv[2:])
bad = []
for f in sorted(build.glob("*.lean")):
    for line in f.read_text().splitlines():
        m = re.match(r'import\s+([\w\.]+)\s*$', line)
        if m and m.group(1) not in allowed:
            bad.append(f"{f.name}: import {m.group(1)}")
if bad:
    print("\n".join(bad), file=sys.stderr); sys.exit(1)
PY

# Generate the exhaustive axiom audit: one `#print axioms` per theorem
# declaration in the kernel modules (comments/strings stripped before
# scanning, namespace stack tracked).  Private theorems are audited by
# appending their `#print axioms` to the temp copy of their own module
# (private names are not visible from another module); the staged source
# is never modified.  Also refuses sorry/admit/axiom tokens in code.
python3 - "$BUILD_DIR" "${MODULES[@]}" <<'PY' || fail "axiom-audit generation / sorry-admit-axiom scan"
import pathlib, re, sys
build = pathlib.Path(sys.argv[1]); mods = sys.argv[2:]

def strip_comments(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith('--', i):
            j = src.find('\n', i); j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j
        elif src.startswith('/-', i):
            depth += 1; out.append('  '); i += 2
        elif depth > 0 and src.startswith('-/', i):
            depth -= 1; out.append('  '); i += 2
        elif depth > 0:
            out.append('\n' if src[i] == '\n' else ' '); i += 1
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            j = min(j + 1, n)
            out.append(''.join('\n' if c == '\n' else ' ' for c in src[i:j])); i = j
        else:
            out.append(src[i]); i += 1
    if depth != 0:
        print("unterminated block comment", file=sys.stderr); sys.exit(1)
    return ''.join(out)

public, private, counts = [], [], {}
for mod in mods:
    code = strip_comments((build / f"{mod}.lean").read_text())
    for tok in ("sorry", "admit", "sorryAx"):
        if re.search(rf'\b{tok}\b', code):
            print(f"{mod}.lean: forbidden token {tok}", file=sys.stderr); sys.exit(1)
    if re.search(r'^\s*axiom\s', code, re.M):
        print(f"{mod}.lean: axiom declaration", file=sys.stderr); sys.exit(1)
    stack, count = [], 0
    for line in code.splitlines():
        m = re.match(r'namespace\s+([\w\'\.]+)\s*$', line)
        if m: stack.append(m.group(1).split('.')); continue
        m = re.match(r'end\s+([\w\'\.]+)\s*$', line)
        if m:
            parts = m.group(1).split('.')
            for k in range(len(stack) - 1, -1, -1):
                if stack[k] == parts or stack[k][-len(parts):] == parts:
                    del stack[k:]; break
            continue
        m = re.match(r'(private\s+)?theorem\s+([\w\'\.]+)', line)
        if m:
            full = '.'.join([c for s in stack for c in s] + [m.group(2)])
            (private if m.group(1) else public).append((mod, full)); count += 1
    counts[mod] = count

with open(build / "AxiomAudit.lean", "w") as f:
    f.write("import Examples\nimport Recovered\nimport RecoveredMechanisms\n")
    for _, full in public:
        f.write(f"#print axioms {full}\n")
with open(build / "private_axioms.tsv", "w") as f:
    for mod, full in private:
        f.write(f"{mod}\t{full}\n")
with open(build / "theorem_counts.tsv", "w") as f:
    for mod in mods:
        f.write(f"{mod}\t{counts[mod]}\n")
    f.write(f"TOTAL\t{len(public) + len(private)}\n")
    f.write(f"PUBLIC\t{len(public)}\nPRIVATE\t{len(private)}\n")
PY

# Append private-theorem axiom prints to the temp module copies.
while IFS=$'\t' read -r mod full; do
  [ -n "$mod" ] || continue
  printf '\n#print axioms %s\n' "$full" >> "$BUILD_DIR/$mod.lean"
done < "$BUILD_DIR/private_axioms.tsv"

export LEAN_PATH="$BUILD_DIR"
unset LEAN_SRC_PATH || true

i=0
for m in "${MODULES[@]}"; do
  i=$((i + 1))
  imports="$(grep -E '^import ' "$SCRIPT_DIR/$m.lean" | sed 's/^import //' | paste -sd, - || true)"
  [ -n "$imports" ] || imports="(none)"
  start="$(date +%s)"
  if "$LEAN_BIN" --root="$BUILD_DIR" -o "$BUILD_DIR/$m.olean" "$BUILD_DIR/$m.lean" \
       > "$BUILD_DIR/$m.log" 2>&1; then code=0; else code=$?; fi
  secs=$(( $(date +%s) - start ))
  log "| $i | $m | $imports | $code | $secs |"
  if [ "$code" -ne 0 ]; then
    cat "$BUILD_DIR/$m.log" >&2
    fail "module $m failed with exit $code"
  fi
done

# Regression controls (R4) against the built kernel.
start="$(date +%s)"
if "$LEAN_BIN" --root="$BUILD_DIR" "$BUILD_DIR/$CONTROLS.lean" > "$BUILD_DIR/$CONTROLS.log" 2>&1; then
  code=0; else code=$?; fi
secs=$(( $(date +%s) - start ))
log ""
log "## Regression controls"
log ""
log "- \`$CONTROLS.lean\` exit: $code (${secs}s; #guard + example controls C1-C12)"
if [ "$code" -ne 0 ]; then
  cat "$BUILD_DIR/$CONTROLS.log" >&2
  fail "regression controls failed with exit $code"
fi

# Axiom audit run + verdict.
start="$(date +%s)"
if "$LEAN_BIN" --root="$BUILD_DIR" "$BUILD_DIR/AxiomAudit.lean" > "$BUILD_DIR/axiom_audit.log" 2>&1; then
  code=0; else code=$?; fi
secs=$(( $(date +%s) - start ))
log ""
log "## Axiom audit (exhaustive over kernel theorem declarations)"
log ""
log "- Generated \`AxiomAudit.lean\` (#print axioms per public theorem) exit: $code (${secs}s)"
if [ "$code" -ne 0 ]; then
  cat "$BUILD_DIR/axiom_audit.log" >&2
  fail "axiom audit failed with exit $code"
fi
cat "$BUILD_DIR"/*.log > "$BUILD_DIR/all_axiom_output.log"
python3 - "$BUILD_DIR" $ALLOWED_AXIOMS <<'PY' >> "$RECEIPT" || fail "axiom verdict"
import collections, pathlib, re, sys
build = pathlib.Path(sys.argv[1]); allowed = set(sys.argv[2:])
counts = dict(line.split('\t') for line in
              (build / "theorem_counts.tsv").read_text().splitlines())
total = int(counts.pop("TOTAL")); public = int(counts.pop("PUBLIC"))
private = int(counts.pop("PRIVATE"))
out = (build / "all_axiom_output.log").read_text()
entries = re.findall(
    r"^'(.+?)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])",
    out, re.M | re.S)
if len(entries) != total:
    print(f"axiom entries {len(entries)} != theorem declarations {total}",
          file=sys.stderr); sys.exit(1)
per_axiom, combos, bad = collections.Counter(), collections.Counter(), []
for name, lst in entries:
    axioms = tuple(a.strip() for a in lst.split(',') if a.strip()) if lst else ()
    combos[axioms] += 1
    for a in axioms:
        per_axiom[a] += 1
        if a not in allowed:
            bad.append((name, a))
if bad or "sorryAx" in out:
    print(f"disallowed axioms: {bad}", file=sys.stderr); sys.exit(1)
print(f"- Theorem declarations audited: {total} "
      f"({public} public via AxiomAudit.lean, {private} private in-module)")
print("- Per module: " + ", ".join(f"{m} {counts[m]}" for m in counts))
print(f"- No axioms: {combos[()]}; with axioms: {total - combos[()]}")
for a in sorted(per_axiom):
    print(f"- Depends on {a}: {per_axiom[a]} theorems")
for combo in sorted(combos, key=lambda c: (len(c), c)):
    if combo:
        print(f"- Axiom set [{', '.join(combo)}]: {combos[combo]} theorems")
print("- sorryAx: absent (checked); every axiom is in the allowed set")
PY

if compgen -G "$SCRIPT_DIR/*.olean" >/dev/null; then
  fail ".olean appeared in source dir $SCRIPT_DIR during build"
fi
log ""
log "## Result"
log ""
log "PASS — all ${#MODULES[@]} kernel modules, regression controls, and the"
log "exhaustive axiom audit succeeded under pinned Lean v$PINNED_VERSION."
cat "$RECEIPT"
if [ -n "$RECEIPT_OUT" ]; then
  cp "$RECEIPT" "$RECEIPT_OUT"
fi
