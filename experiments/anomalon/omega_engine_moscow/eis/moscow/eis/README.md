# Finite EIS rule maintenance

**AuthorityEffect:** None. **GenesisEffect:** None.

This is the first finite Python reconstruction of `ATL-P006-009`: invalid
regular expressions produce a typed refusal, a match on a supplied benign
fixture produces a record, and a non-match produces no record. It does not
complete the EIS pillar or its `ImmuneScreenPort`.

Read the [source claim packet](docs/source_claim_packet.json),
[exact source crosswalk](docs/source_crosswalk.json) and
[claim ledger](paper_claim_ledger.md) for terms, differences and limits.
The original PFP repository, audit records and native note remain unchanged.

## Use and replay

Python 3.12 and its standard library are sufficient. From the repository root:

```powershell
py -3.12 -m unittest discover -s experiments/pfp/eis/code/tests -v
py -3.12 experiments/pfp/eis/code/tests/test_clonal_selection.py --replay
```

To compare the projected outcomes against the pinned source bytes, with Git
and a source checkout containing that commit:

```powershell
py -3.12 experiments/pfp/eis/code/tests/compare_source.py --source-repo C:/path/to/proposal_fidelity_protocol_pfp
```

This reads and hashes the eight source artifacts, executes the two original
Python modules from temporary byte-exact files, and compares four controlled
cases. It also checks both evidence relations against the original match table.
It does not run or modify the Rust module.

The replay prints the three finite outcomes as deterministic JSON. The syntax
refusal returns `killed=false` and `INVALID_MATCH_PATTERN`; a benign match
returns `killed=true` and a digest-bound record; the clean non-match returns
`killed=false` with `record=null`. Callers must inspect the record type/code:
a false Boolean alone does not distinguish a refusal from a non-match.

The callable entry is
`code/pfp_eis/clonal_selection.py::check_kill_condition`. Supply two immutable
`ClonalCandidate` values and `SelfPanel.from_strings([...])`. The clone's
`parent_id` must name the supplied parent. Fixtures are labeled benign by the
caller; the code does not establish their cleanliness.

`SelfPanel` validates entry contents, IDs, counts and seals. A match receipt
binds the projected clone, parent, matched entry and full panel. Its constructor
rejects an altered seal or missing required field. `matches_inputs` checks
custody against supplied inputs; it neither authenticates a host nor proves
that the verdict was computed correctly. Re-run the checker to check behavior.

## Evidence boundary

- Source `AUDIT-P006-009 → ATL-P006-009` retains `states_same_claim_as`.
- Source `NATIVE-EIS-001 → ATL-P006-009` retains the narrower `narrows` relation.
- The native note's absent `atl_p006_009.md` link is recorded in the crosswalk;
  resolve the claim through the pinned source ledger.
- `PURGED_SELF_REACTIVE` is preserved as historical status vocabulary. This
  function emits a record without mutating or retiring the parent or clone.
- Patterns use Python `re.IGNORECASE`, as in the source. Only the controlled
  finite replay is checked here. A bounded service for untrusted regexes,
  general false-positive claims, native parity and Lean correspondence remain
  outside this slice.

[Acceptance evidence](docs/acceptance.json) records executed checks and tested
source hashes. No canonical DAG node or `supplies_terms` edge is registered.
The existing operads kernel and the separate `pfp_cc` consumer are unchanged.
