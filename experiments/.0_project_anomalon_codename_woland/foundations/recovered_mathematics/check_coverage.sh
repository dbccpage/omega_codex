#!/usr/bin/env bash
# Every source line in SOURCE_INVENTORY.tsv must fall inside some section row of the ledger.
# Checks line intervals only, not whether the mathematics in them was captured.
# Exits 1 on any SHORT source, and on a missing or empty inventory or ledger.
set -o pipefail
cd "$(dirname "$0")" || exit 1
[[ -s SOURCE_INVENTORY.tsv && -s RECOVERY_LEDGER.jsonl ]] || { echo "missing input" >&2; exit 1; }
status=0 seen=0
while IFS=$'\t' read -r path _ _ lines; do
  base=${path##*/}
  jq -r --arg b "$base" 'select(.type=="section" and (.source|sub(".*/";""))==$b)|"\(.start) \(.end)"' RECOVERY_LEDGER.jsonl |
  sort -n | awk -v p="$path" -v n="$lines" '{ if ($1>end+1) gap=1; if ($2>end) end=$2 }
    END { short=(gap || end<n); print (short ? "SHORT" : "OK") "\t" p "\t" end+0 "/" n; exit short }' || status=1
  seen=$((seen+1))
done < <(tail -n +2 SOURCE_INVENTORY.tsv)
(( seen > 0 )) || { echo "no sources listed" >&2; status=1; }
exit $status
