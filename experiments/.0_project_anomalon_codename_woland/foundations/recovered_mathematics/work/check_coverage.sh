#!/usr/bin/env bash
# Every source line must be covered exactly once by the section rows. Run from foundations/.
W=recovered_mathematics/work
cat "$W"/sections_*.tsv | awk -F'\t' '$2 ~ /^[0-9]+$/' | sort -t$'\t' -k1,1 -k2,2n |
awk -F'\t' 'FNR==NR && NR==1{}{ if($1!=f){f=$1; end=0} if($2>end+1) print "GAP\t" f "\t" end+1 "-" $2-1; if($2<=end) print "OVERLAP\t" f "\t" $2 "-" end; if($3>end) end=$3; last[f]=end } END{for(f in last) print "END\t" f "\t" last[f]}' > /tmp/claude-0/-home-user/f80d367c-9795-5208-b92e-51d7cca50346/scratchpad/cov.tsv
tail -n +2 "$W"/source_inventory.tsv | while IFS=$'\t' read -r p _ _ n; do
  e=$(awk -F'\t' -v p="$p" '$1=="END" && ($2==p || $2 ~ ("/" p "$") || p ~ ("/" $2 "$")){print $3}' /tmp/claude-0/-home-user/f80d367c-9795-5208-b92e-51d7cca50346/scratchpad/cov.tsv | sort -n | tail -1)
  [ "${e:-0}" -ge "$n" ] && echo -e "OK\t$p\t$e/$n" || echo -e "SHORT\t$p\t${e:-0}/$n"
done
grep -E '^(GAP|OVERLAP)' /tmp/claude-0/-home-user/f80d367c-9795-5208-b92e-51d7cca50346/scratchpad/cov.tsv
