# Paper 012 TFQM — Child A Inventory

**Repo/path:** `dbccpage/omega_codex` · `experiments/012_gr_sr_gm_bell_aleph_one/`
**AuthorityEffect:** None. **Genesis:** None. No deletions; archive preserved. Nothing pushed/merged.
**Method:** sequential throttled (≥3 s) `get_file_contents` via `/opt/hatch/bin/github` connector only; no raw-download bypass. No 429 encountered (one false-positive substring match in spine content, corrected; that fetch had succeeded). Download-URL commit seen in too-large notices: `6acdeb94bf340af0a780560facd5325b4a1d443b`.

## Layout found (spine/DAG/tfqm.lean are under `docs/tfqm_notes/`, not root)

- Root: `code/`, `docs/`, `lean/`, `paper.md` (193,574 B), `paper_change_log.md` (4,810 B), `paper_claim_ledger.md` (11,619 B).
- `docs/`: `historical_archive_KEEP/`, 4 audit/receipt md (2,675–7,024 B), `tfqm_notes/`.
- `docs/tfqm_notes/`: `1.md` (1,173,673 B), `code/{python,python_tests,rust}/`, `fq_derivation_dag.json` (17,494 B), `paper.md` (178,352 B), `paper_claim_ledger.md` (96,601 B), `paper_math_spine.json` (103,070 B), `paper_math_spine.md` (65,565 B), `tfqm.lean` (15,799,361 B), `two_sheets.pdf` (34,660 B).
- `lean/`: only `Paper012Claims.lean` (11,640 B).
- `code/`: `CHECKER_REUSE_AND_CI_AUDIT.md` (12,027 B), `Cargo.{toml,lock}`, `check_track_d_exact.py` (54,993 B), `src/lib.rs` (15,893 B), `tests/paper_claims.rs` (13,270 B).
- `docs/tfqm_notes/code/python/`: 33 files, 617,017 B total — mostly `*_control.py` exact-check scripts (algebraic spectra, Dirac/Lamb/Hartree-Fock, dressed QED g-2, electroweak, holonomy bridge, observer-QM witness, Page-Wootters/Tsirelson/Wigner, QCD/QED, Regge/gravity/GHZ/Chern, Symanzik, vacuum polarization, etc.; full list in TSV). `python_tests/` and `rust/` listed as dirs only, not descended.

## Fetched (content obtained)

| File | Bytes | Blob SHA |
|---|---|---|
| `paper_claim_ledger.md` (root) | 11,619 | `eccae5b044f0de5c35848f7f3cc69f8ee22d7e18` |
| `lean/Paper012Claims.lean` | 11,640 | `23370a8153577188203aaeb31f5fa9590188d9de` |
| `docs/tfqm_notes/paper_math_spine.md` | 65,565 | `f92006b1ec1ecefa7f3629c56423f9c3ea38de0c` |
| `docs/tfqm_notes/paper_math_spine.json` | 103,070 | `ba22062aabf153484db433b8d9ebd9db87235701` |
| `docs/tfqm_notes/fq_derivation_dag.json` | 17,494 | `309caef5cfe28c4b9fd9a0306e0a347d959b88e5` |
| Directory listings | root, `docs/`, `lean/`, `code/`, `code/src`, `code/tests`, `docs/tfqm_notes/`, `docs/tfqm_notes/code`, `docs/tfqm_notes/code/python` | — |

Listed only, not fetched: root `paper.md`/`paper_change_log.md`, tfqm_notes `paper.md`, `paper_claim_ledger.md` (96,601 B — distinct from root ledger), `two_sheets.pdf`, all `code/` and python control file contents, `historical_archive_KEEP/`, audit receipts.

## Blocked (exact)

- `docs/tfqm_notes/tfqm.lean` — 15,799,361 B, blob `065fea37f7bc81315aa0ae72dadfad46d501a322`. Connector: "too large to display". **Declaration/namespace/sorry/axiom counts and Bell/CHSH/Born/tensor/unitary/contextual/signed keyword census NOT obtained** — do not infer. Fallback `search_code` probes (`sorry`, `namespace`, `filename:tfqm.lean`) each returned `total_count: 0`, i.e. unindexed/not searchable, **not** evidence of absence. Needs local checkout or an approved large-file route, then script census (never dump to context).
- `docs/tfqm_notes/1.md` — 1,173,673 B, blob `e4847dbd1bac94548d2696f5262655534ba8d301`. Same too-large block; content not inventoried.

## Findings

### Root claim ledger (73 lines)
AuthorityEffect None. Claims Rust `cargo test --offline` 14/14 and Lean 4.33.0 `import Init` only, 28 theorems, zero sorry/admit/custom axioms (ledger-supplied receipts; not re-run here). Sections: A-01–A-30 core (echo/record algebra, stationary (R,S,W), Lorentz/Minkowski reconstruction conditional, CHSH |S|≤2, PR signed residuals N*(4)=1/2, weights 3/16/−1/16, tensor/local-tomography conditional, A-30 Einstein dynamics/unique QM/backreaction NOT DERIVED); OP-3.5, OP-06–OP-10 closed only on bounded/finite witnesses or partially closed (general graph solver, minimality lower bounds, differential-geometric phase integral open); S6-01–S6-05 audit dispositions (S6-02 formula REJECTED, S6-03 HELD, S6-05 taxonomy DOWNGRADED); CR-01–CR-20 correction receipts active without weakening.

### `lean/Paper012Claims.lean` (316 lines, script-counted)
Namespace `Paper012Claims`, `import Init` only. 56 declarations: 28 theorems, 27 defs, 1 structure. Zero `axiom` declarations; the single `sorry` token is in the header comment ("Zero `sorry`…"). Keyword hits: CHSH 6, signed 9, Bell 1, Born/tensor/unitary/contextual/Tsirelson 0. Theorems are finite exact witnesses (cycle-sum gauge invariance, CM-P-03 det −1 / five-ship prediction, CHSH deterministic bound, PR-box norm/no-signaling/signed weights, real local-tomography indistinguishability vs Y⊗Y, phase second-difference, drift bounds, one-loop discriminator). Full theorem list in TSV.

### Math spine
`paper_math_spine.md`: 5,214 lines, 866 `## E####` expression entries; header explicitly: expressions, not truth assertions; formalization status not inferred from LaTeX; no generated proof asserted. `paper_math_spine.json`: schema `omega.math-spine.v1`, manuscript `paper.md`, `truth_status: not_assessed_by_conversion`, 1,178 occurrences (1,170 InlineMath, 8 DisplayMath) over 860 unique equation keys. Keyword hits in spine md: CHSH 2; Bell/Born/tensor/unitary/contextual/signed/Tsirelson/PROVED/CHECKED/ASSUMED/CONJECTURE/REFUTED all 0. Spine is a conversion/budget artifact — no claim promotion from it.

### Derivation DAG (`fq_derivation_dag.json`)
Schema `fq-monograph-1`, "Finite QM monograph claim graph": 32 nodes, 42 edges. Node statuses: mechanized 13, fenced 7, conditional 5, imported 5, stated 1, quarantined 1. Edge relations dominated by fences: `does_not_derive` 13, `mints_no_authority` 10. Mechanized nodes (l1 normalization, Born value re-encoding, superposition quotient fiber, interference cross term, conditioning idempotence, declared product factorization, path sum, CPTP population shadow, Mermin-Peres parity, structure≠authority firewall, seven-readings rival, channel-iso, population-table) cite pre-deletion archive / FiniteQM Witnesses sources — **not verified in this fetch**, hence CHECKED (claimed mechanized) in TSV, not PROVED. Conditional/imported/fenced nodes price Born uniqueness (Gleason Terms), unitary dynamics, CP lift, continuum QED/QCD/QG, Lüders, full separability, path integral, I3 participant warrant as unpaid/imported. Every node carries `holds_on` Terms and a source locator (in TSV).

## Source ledger
`source_ledger.tsv` — 141 rows (source decl/file, topic, status, destination candidate): PROVED 42, CHECKED 51, ASSUMED 20, RESIDUAL 12, BUDGET 14, CONJECTURE 1, REFUTED 1 (S6-02). Status mapping fences: ledger CONDITIONAL/PARTIALLY/HELD/DOWNGRADED → ASSUMED; NOT DERIVED/fenced/quarantined/blocked → RESIDUAL; DAG mechanized → CHECKED pending source verification; spine/listed-only code → BUDGET.

## Residuals / next
1. `tfqm.lean` census and `1.md` inventory blocked on connector size limit (above) — the main open item.
2. tfqm_notes `paper.md` + 96,601 B ledger and root `paper.md` not fetched; spine/DAG refer to tfqm_notes manuscript.
3. No checks executed here; Rust/Lean receipts are ledger-supplied. Mechanized DAG claims need source-level verification before any PROVED promotion.
4. `code/python_tests/`, `code/rust/`, `historical_archive_KEEP/` not descended.
