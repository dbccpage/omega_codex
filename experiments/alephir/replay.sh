#!/usr/bin/env bash
# Run in a checkout with the pinned Lake dependencies available.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
papers="$root/atlas/papers/000_anomalon_cosmos"
one="$papers/ANA-666-ONE-AND-ALEPH/lean4"
sg="$papers/ANA-051-PFP-SYMGAME/lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/normal_forms"
(
  cd "$one"
  lake build One
  lake env lean -DwarningAsError=true --run One.lean
)
cd "$root/fm/lean"
lake build 'Aleph.«0.2.3.1.5.FutureFaithfulCompression»' \
  'Aleph.«0.2.3.1.2.ObservationalAdequacy»' 'Aleph.«0.2.4.0.20.ThreePointMapInvalidation»' \
  'Aleph.«0.8.1.0.3.LastLiteralReportLaws»' 'Aleph.«1.1.0.0.205.GenerativeHistoryCompression»'
prefix=$(lake env lean --print-prefix)
"$prefix/bin/lean" --version | grep -F 'version 4.33.0'
export LEAN_PATH="$out:$one/.lake/build/lib/lean"
for f in SymbolGame OmegaEngine GrammarRewriting normal_forms/AlephIR normal_forms/NormalForms; do
  "$prefix/bin/lean" -R "$sg" -o "$out/$f.olean" "$sg/$f.lean" | tee -a "$out/audit"
done
for f in PFP016FutureFaithfulness PFP016Replay; do
  lake env lean -DwarningAsError=true -R "$sg" -o "$out/$f.olean" "$sg/$f.lean" | tee -a "$out/audit"
done
lake env lean -DwarningAsError=true "$here/PFP016Audit.lean" | tee -a "$out/audit"
if grep -q 'sorryAx' "$out/audit"; then exit 1; fi
cd "$out"
export PYTHONPATH="$root/omega_engine_one_aleph_ir"
"$prefix/bin/lean" --run "$PYTHONPATH/lean/ExportIR.lean" --pairs --include-proofs \
  PFP016FutureFaithfulness PFP016FutureFaithfulness.olean \
  PFP016Replay PFP016Replay.olean > export.jsonl
python3 "$here/pack.py" export.jsonl
