# Subprompts for targets 029 to 043

**AuthorityEffect:** None. **Status:** prompts only. No model has been called.

Each of the fifteen prompts of [campaign 029–043](../campaign_029_043.md) is split into parts that one
call can carry. There is one file per target. It has the system prompt once at the top, a table of
parts with what each needs, and one user prompt per part. 131 parts in all.

## How a part is sent

1. Send the file's system prompt, then the part's user prompt.
2. Replace each `<paste ...>` line with the file it names: the whole `NNN.00` file under
   SUPPLIED DEFINITIONS, and only the `BEGIN..END` block of each earlier part under SUPPLIED RESULTS.
3. Save the reply as `../../responses/NNN/NNN.KK.lean`.

Part `NNN.00` writes the shared definitions. Read it, and compile it, before anything that needs it
is sent: every later part copies it unchanged, so a wrong definition spoils all of them.

The **Waves** line under each table lists parts that can be sent at the same time. A part is sent
once all parts in its Needs column are compiled and read.

The model column of the campaign carries over. Where a target had a second, separate attempt
(031, 033, 039), the file names the parts that get it.

## How the parts are joined

Every reply keeps its own work between `-- ==== BEGIN NNN.KK ====` and `-- ==== END NNN.KK ====`,
followed by its `#print axioms` lines. The target's file is `NNN.00` followed by each later part's own
block, in part order, so no definition or proof appears twice:

```sh
cd atlas/000-ANOMALON/docs/responses/029
out=../029_invariant_language_completeness.lean
cat 029.00.lean > "$out"
for f in 029.[0-9][0-9].lean; do
  k=${f%.lean}; [ "$k" = 029.00 ] && continue
  awk -v k="$k" '
    index($0, "-- ==== BEGIN " k " ====") == 1 { on = 1 }
    on { print; if (index($0, "-- ==== END " k " ====") == 1) { on = 0; after = 1 }; next }
    after && /^#print axioms/ { print }
  ' "$f" >> "$out"
done
```

The joined file then goes through the checks in section 5 of the campaign: compile it, read its
`#print axioms` output, compare each theorem type with the target, run `StatementCensus.lean`.

## Known before sending

029.01 has a proof on paper (Jeremy, 2026-12-31): completeness forces reachability to be closed in
X × X. The part asks only for the Lean proof. The converse is the open part. Other parts carry no proof
idea of ours beyond an occasional "for example" that the model may ignore.
