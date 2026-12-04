**Revision**: `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` (shared snapshot across DER-11, DER-370, and the decision_memory archive)

**Exact source spans**  
- DER-11 canonical card: `dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md` lines 37–48 (blob `01653fb8207caf3d41628f86e177bc1e90f6447a730b469f6970c8e8b1b425e6`)  
- DER-370 DAG statement: `dag/derivation_dag.json` line 46843 (blob `b6fec73c6511a4a13fb042c6617a9dfc1c6e1435aa87085636f74571a036774a`)  
- Decision memory receipts: `atlas/archive/000_genesis/000_u0_eschaton/decision_memory/receipt.json` (15 histories) and `reference_review.json` (1 added history `wrong_reference`)  
- Replay logic: `atlas/archive/000_genesis/000_u0_eschaton/decision_memory/replay.py` lines 173–342 (`apply_test`, `route`, `run`)  
- Lean host & Woland core: `fm/lean/U0/DecisionMemory.lean` lines 22–89 (`Memory`, `retain`, `update`, `accepts_iff_allowed`, `retain_advance`)

**Shared term & dependency edges followed**  
- Shared term: `S0_lean_core_host` (Lean 4.33.0 substrate, supplied by OWE-01)  
- Edge 1: OWE-01 → DER-11 (`supplies_terms`) → DER-05 (`derives`)  
- Edge 2: OWE-01 → DER-370 (`supplies_terms`) ← DER-369 (`derives`) ← DER-368 (`derives`)

**Participants**  
- Lean 4.33.0 kernel (host logic, not derived)  
- Woland replay-pair selector (`WitnessedDifference.WolandNewestRecheck`) — selects newest eligible (check/blocked + recheck) pair; later continuation markers leave earlier replay unchanged  
- Decision-memory study driver — injects serial fixture histories, routes observations, applies test writes  
- Two endorsers: `liv` and `tom` (privateReview, take 7) — their kept/withdrawn statements gate `apply_test`  
- Executor — the `apply_test` gate that writes `applied-test-record` iff all conditions hold

**Permitted observations / operations**  
- Woland: replay at index `i` sees observations and continuation markers ≤ `i`; selector returns newest eligible pair or `none`  
- Decision-memory: `route` returns `(disposition, evidence_refs)`; `apply_test` checks `disposition == "Verified"`, key in grants, target = `TARGET`, `evidence_refs == [finding_hash]`, finding file exists & matches, both endorsers current, requests valid (non-negative ints, sum ≤ 3)  
- Write occurs only when `apply_test` returns `APPLIED` or `ACK_MISSING` (file created); `WITHHELD` means no write

**Question**  
Which Woland receipt (i.e., which verified history’s finding receipt) can travel to the executor and actually cause a write?

---

### Worked positive case — `current` history

**Evidence establishes**  
- `receipt.json`: `"current": {"finding": "Verified", "effect": "APPLIED"}`  
- `replay.py` `run`: baseline `current` gets `disposition == "Verified"`, `refs == [finding_hash]`, finding file present & matching, both `liv`/`tom` current, requests `[2]` valid → `apply_test` writes `applied-test-record` → returns `"APPLIED"`  
- Lean: `retain_advance` proves memory update matches history advance; `equal_memory_preserves_future` shows identical retained sheets agree on future endorsements

**Receiver (executor) may do**  
- Accept the finding receipt (`finding-{hash}.json`), verify its hash matches the evidence `{"question":…, "pass": true, "bindings": {source, candidate, policy}}`, confirm both endorsers current, then write the test record atomically (`xb` open)

**Write occurred?**  
Yes — `effect: "APPLIED"` and `(root / "applied-test-record").exists() == true`

---

### Closest case that breaks the inference — `wrong_reference` history

**Evidence establishes**  
- `reference_review.json`: `"wrong_reference": {"finding": "Verified", "effect": "WITHHELD"}`  
- `replay.py` `run` for `wrong_reference`: prepares with `evidence_ref="source"`; `route` returns `refs == ["source"]` (not the finding hash); `apply_test` checks `refs != [finding_hash]` → immediately returns `"WITHHELD"`  
- Finding file `finding-{hash}.json` **still exists on disk** (test requires it), but the route does not reference it

**Receiver (executor) may do**  
- Nothing — the `refs` mismatch gates `apply_test` at the first check; no write is attempted

**Write occurred?**  
No — `effect: "WITHHELD"` and file does not exist

**Earliest divergence**  
`route(root, pack, now)` returns `refs == ["source"]` instead of `[finding_hash]`. The bytes the recipient read: the string `"source"` in the evidence_refs list (vs. the finding-file path). Disposition for `current`: `Verified` → `APPLIED`; for `wrong_reference`: `Verified` → `WITHHELD`.

---

### Proof / replay / counterexample a second reader can inspect

1. **Reproduce the 36 disagreeing pairs** (from repo root):
```python
import json, itertools, pathlib
study = pathlib.Path("atlas/archive/000_genesis/000_u0_eschaton/decision_memory")
orig = json.loads((study/"receipt.json").read_bytes())["histories"]
added = json.loads((study/"reference_review.json").read_bytes())["new_histories"]
verified = {n: r["effect"] in {"APPLIED","ACK_MISSING"} for n,r in (orig|added).items() if r["finding"]=="Verified"}
pairs = [(a,b) for a,b in itertools.combinations(verified,2) if verified[a]!=verified[b]]
print(len(verified), sum(verified.values()), len(pairs))  # 13 4 36
```
Output: `13 4 36` — 13 verified, 4 write-capable, 36 pairs agree on label, disagree on write.

2. **Run the full decision-memory replay** (from repo root):
```bash
cd atlas/archive/000_genesis/000_u0_eschaton/decision_memory
python3 -m replay  # or invoke the study driver that calls run()
```
Observe `results["current"]["effect"] == "APPLIED"` and `results["wrong_reference"]["effect"] == "WITHHELD"`.

3. **Lean proof of Woland selector** (DER-370):
```lean4
theorem select_newest_iff {α : Type*} [DecidableEq α] (hs : List (ReplayPair α)) (p : ReplayPair α) :
    WolandNewestRecheck.select_newest hs = some p ↔
    Eligible p ∧ p ∈ hs ∧ ∀ q ∈ hs, Eligible q → q.index ≤ p.index := by
  -- in lean4/WitnessedDifference/WolandNewestRecheck.lean
```
This proves the selector’s behavior; the receipt is the selected pair (or `none`).

4. **Counterexample on disk** — the `wrong_reference` history directory contains the correct finding file but the route returns `["source"]`; the executor’s `apply_test` rejects it at the `refs` check.

---

### Missing evidence / unresolved terms
- **DER-11 & DER-370 Rust receipts**: both packets note `rust_current_receipt: false` — no execution receipt for the registered Rust checks (`check_lggr_finite_decoder_recovery.rs`, `check_primitive_difference.rs`, `test_woland_newest_recheck.rs`).  
- **TFQ-0514 dossier**: not present in supplied materials; its header and cited proof unavailable.  
- **Shared-budget proof (LggrVIII.lean)** and **matching_warrant_to_mandate.md**: referenced but not supplied — needed to fully connect Woland receipt binding to executor mandate.  
- **Exact finding hash**: depends on the wire-encoded evidence (question + bindings); not printed in the archive. A reader must re-run `route` to obtain it.

---

### Answer in the participants’ own words

> **Woland newest replay pair** (DER-370): “The selector returns the newest eligible pair, or none if every pair is ineligible. Later continuation markers leave earlier replay unchanged. A blocked eligible pair outranks any older completed check. The result concerns replay-pair selection; receipt binding and verdict evaluation follow selection.”  
> **Decision-memory executor** (replay.py `apply_test`): “If `refs != [finding_hash]` → `WITHHELD`. If any endorser missing → `WITHHELD`. If requests invalid → `WITHHELD`. Only then try `xb` write; on `FileExistsError` reconcile.”  
> **Receipt.json** (current): `"effect": "APPLIED"` — the write occurred.  
> **Receipt.json** (wrong_reference): `"effect": "WITHHELD"` — same finding label, no write.

**Therefore**: The Woland receipt that can travel to the executor is **the finding receipt (`finding-{hash}.json`) produced by any history where `route` returns it in `evidence_refs` and both endorsers are current** — in the archive, the `current`, `liv_reendorses`, `concern_only`, and `missing_ack` histories. The `wrong_reference` history has the same finding on disk but its route returns `["source"]`, so the executor rejects it. The earliest divergence is the `refs` value returned by `route`; the recipient reads `["source"]` instead of the finding-file path, and the disposition changes from `APPLIED` to `WITHHELD`.