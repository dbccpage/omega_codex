# Change Log — Finite to Continuum (`ana_000_to_continuum`)

**AuthorityEffect:** None.

---

## 2026-12-16 — Flat experiment layout

- Moved all five SVG plates and three documents to the experiment root; removed four empty-directory placeholders. No mathematical claims promoted. See the [retention review](README.md#one--aleph--continuum-q-retention-review).
- The central crosswalk retains its historical source path and revision, not a current file locator.

## 2026-12-15 — Relocation repair

- `check_monograph.py` now takes the repository root as the parent of `experiments/`.
- Links that used three `../` segments for the old package depth now use two.
- `read_inventory` and `check_index` are marked historical. `main` does not call them.
- The Wilsonian bridge splits finite-sample, extrapolant, scaling, remainder, and certified-limit fields. The certified limit stays absent. Imports from the removed `omega_engine_projects` tree were not replaced.
- `circle_haar.lean` was not rebuilt. OWE-48 stays open. OWE-10 stays open.
- After the depth repair, `check_monograph.py` still stops on citations whose targets are absent, including `lean4/PrimitiveDifference.lean`. That run is not a current pass.

## 2026-12-08 — Standard Paper Package Structure Alignment

- Preserved the existing authored [`paper.md`](paper.md) (Parts I–VI monograph, *What can two marks on a page determine?*) and [`paper_claim_ledger.md`](paper_claim_ledger.md) (`P01`–`P38`, inline Lean 4.33.0 replays, DAG records, and 22 witness bindings) untouched.
- Added standard package directories [`code/`](https://github.com/dbccpage/omega_codex/blob/63c6241779e5ea6fc88753941f42a98f6f31be05/experiments/ana_000_to_continuum/code/.gitkeep), [`code/tests/`](https://github.com/dbccpage/omega_codex/blob/63c6241779e5ea6fc88753941f42a98f6f31be05/experiments/ana_000_to_continuum/code/tests/.gitkeep), [`lean4/`](https://github.com/dbccpage/omega_codex/blob/63c6241779e5ea6fc88753941f42a98f6f31be05/experiments/ana_000_to_continuum/lean4/.gitkeep), and [`docs/`](https://github.com/dbccpage/omega_codex/blob/63c6241779e5ea6fc88753941f42a98f6f31be05/experiments/ana_000_to_continuum/docs/.gitkeep) with `.gitkeep` placeholders while leaving existing root scripts ([`check_monograph.py`](check_monograph.py), [`test_monograph.py`](test_monograph.py), [`meron_source_response.py`](meron_source_response.py), [`meron_wilsonian_bridge.py`](meron_wilsonian_bridge.py)) and [`circle_haar.lean`](circle_haar.lean) in place to avoid breaking existing relative paths.
- Created this `paper_change_log.md` to record package provenance and future edits.

## Prior Recorded History (from [`README.md`](README.md))

- **2026-11-21 Edition & PR #503 (Rounds 1–3):**
  - Consolidated `OWE-08`, `OWE-10`, `DER-177`, `Q-T1`/`Q-T3`, `PC-1`, `LE-2`, `LE-4`, `P01`–`P24`, and added `P25`–`P38` (`DER-16216`/`OWE-49`, `DER-16203`/`OWE-50`, `F5`–`F8`, `circle_haar.lean`, `DER-9700`).
  - Scoped `P13` to uniformly continuous extension equivalence and `P27` to rings without zero divisors; bound all 22 claim witnesses and `G1`–`G4` extension edges.
  - `OWE-10` (realized common state on the parties' carrier) and `OWE-48` (internal circle Haar reconstruction) remain `OPEN`.
- **Source baseline & discovery scan:** Mathematical source revision `81a3eaa6abf2066f7a0497afb35b0c51f3c00207`; historical discovery checkout `03c9a30c1000621b2a5cae345fd5bdacc988d81e` (958 paths scanned; 154 reviewed, 804 incidental pending), condensed upon relocation into `experiments/ana_000_to_continuum/`.

