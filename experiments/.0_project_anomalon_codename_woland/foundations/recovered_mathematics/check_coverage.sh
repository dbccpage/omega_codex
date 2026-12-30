#!/usr/bin/env bash
# Every source line in SOURCE_INVENTORY.tsv must fall inside some section row of the ledger.
cd "$(dirname "$0")" || exit 1
tail -n +2 SOURCE_INVENTORY.tsv | while IFS=$'\t' read -r path _ _ lines; do
  base=${path##*/}
  jq -r --arg b "$base" 'select(.type=="section" and (.source|sub(".*/";""))==$b)|"\(.start) \(.end)"' RECOVERY_LEDGER.jsonl |
  sort -n | awk -v p="$path" -v n="$lines" '{ if ($1>end+1) gap=1; if ($2>end) end=$2 }
    END { print ((gap || end<n) ? "SHORT" : "OK") "\t" p "\t" end+0 "/" n }'
done
