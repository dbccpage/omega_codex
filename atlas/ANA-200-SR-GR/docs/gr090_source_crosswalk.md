# GR090 source crosswalk — every fetched source file

Base: `atlas/papers/006_quantum_mechanics_and_gravity/000_general_relativity/` in `dbccpage/omega_codex`, observed main
`f05817c5271fe97bb1194ed270530eccadcab4c8`. Scope: the 225 files
fetched for this integration (090 folder recursive, `paper.md`,
`paper_claim_ledger.md`, `code/python/` recursive, `lean4/` recursive,
`docs/` recursive, twelve named papers, six extra base files).
Out-of-scope trees present at base but not fetched —
`algebraic_quantization_of_gravity_from_the_null_cone/`, `evidence/`,
`ideas/`, `rust/`, `code/` non-Python parts, base `pyproject.toml`,
`requirements-replay.txt` — are **not** classified here and are
untouched; do not read absence as a disposition.

Classes: **integrated** = content merged into `paper.md` §12 /
`paper_claim_ledger.md` §§10–13 or staged code registration;
**docs** = historical/process/provenance material dispositioned to
`docs/` (archival copies staged under `docs/historical/` where shown;
null-cone docs already live in `docs/`); **unported** = not merged,
not staged, not endorsed, not deleted. Counts: integrated
12, docs 16, unported 197,
total 225. No deletion is staged and no shim is created;
deletion candidates are Jeremy's later decision (ledger §13).
**AuthorityEffect: None.** PO-035 R01–R04 remain
`REQUIRES_CORRECTION`; P01–P29/O01–O08 are unchanged; no GR derivation
is claimed anywhere in this integration.

Staged additions (new files, not source rows): `code/python/gr090_mechanisms.py`,
`code/tests/test_gr090_mechanisms.py`, `lean4/GR090.lean`,
`lean4/GR090/{AxiomAudit,CochainHolonomy,ConstraintClosure,L1CausalLattice,ReggeGaussBonnet,TensorSign}.lean`,
`docs/gr090_source_crosswalk.md` (this file),
`docs/gr090_ownership_audit.md`, `docs/gr090_deletion_manifest.md`,
`docs/gr090_relocated_archival_sha256sums.txt`,
`docs/gr090_historical_process_disposition.md`,
`docs/historical/README.md`, and the archival copies named below.
`lean4/lakefile.toml` is staged with only the `GR090` library
registration added (defaultTargets + `[[lean_lib]]` roots `GR090`,
`GR090.AxiomAudit`); existing GR002/Monograph/shim registrations are
unchanged.

## Verification

Executed from the staged tree for this integration: `lake build
GR090` with the pinned Lean v4.33.0 toolchain completed successfully
(9 jobs: five mechanism modules, aggregate, `GR090.AxiomAudit`);
the 72 `#print axioms` lines report only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`, subsets thereof), no
`sorry`/`admit`/declared `axiom` in `lean4/GR090*`. Python: 29/29 exact `Fraction` tests in `code/tests/test_gr090_mechanisms.py` passed via its explicit-check runner under both `python3` and `python3 -O` (mutation control exits 1 under both). Canonical preservation check:
staged `paper.md` differs from source only by the addendum line and
§12 insertion; staged ledger is purely additive (§§11–13 plus the
`REQUIRES_CORRECTION` vocabulary row); P01–P29 (29 rows), O01–O08
(8 rows), and §10 R01–R04 (4 rows) all present at source status.
Exact declaration and test names are listed in paper §12.4 / ledger
§11. Aggregate `lake build` of the whole existing estate and the 090
float test suite were **not** run.

Archive verification (PR1529 repair, Slice C): every archival copy
named below (22 files under `docs/historical/`, including
`docs/historical/090_po035/`) was recomputed locally as a git blob
SHA-1 (`sha1("blob <bytes>\0" + content)`) and compared with the
Blob SHA-1 and Bytes columns of its crosswalk row: **22/22 match,
0 mismatches, 0 missing**. The only file under `docs/historical/`
that is not a crosswalk archival destination is
`docs/historical/README.md` (the archive's own index, staged new).
This verifies byte-identity with the fetched source blobs only. It
does **not** verify PO-035 deposit custody: the archived
`090_po035/SHA256SUMS` is a stale/incomplete manifest against the
archived tree — SHA-256 mismatches on the archived `README.md`,
`claim_ledger.md`, and
`zero_container_relational_spacetime_and_witness_holonomy.md`
(3 of the 6 archived files it lists match: `LICENSE`,
`claim_ledger.yaml`, `release_identity.json`), and 12 listed paths
are absent from the archive (the 11 unported code-estate rows —
`pyproject.toml`, `verify_deposit.py`, the two `code/*.py`, four
`code/tests/*.py`, three `scripts/*.py` — plus a `.gitignore` with
no crosswalk row, not fetched). `SHA256SUMS`
itself is unlisted, as usual. Retain it as historical provenance;
do not regenerate it silently, and do not delete originals or claim
release custody on its basis. Regeneration/reconciliation is a
separate Jeremy decision alongside the PO-035 folder disposition.


Relocated archival manifest (PR1529 repair, docs slice): the new
separate file `docs/gr090_relocated_archival_sha256sums.txt` lists
SHA-256 for every file currently under `docs/historical/`
(including `090_po035/` and the archive `README.md` index), paths
relative to `docs/historical/`; verify from `docs/historical/`
with `sha256sum -c ../gr090_relocated_archival_sha256sums.txt`.
Scope fence: it certifies current staged bytes only. It does not
repair or supersede the original `090_po035/SHA256SUMS`, which is
preserved byte-identical and remains **3 valid / 3 mismatch /
12 absent** against the archive; it certifies no deposit custody
and no deletion safety. The 22/22 claim covers exactly the 22
archival copies' byte-identity with their crosswalk rows (blob
SHA-1 + byte count); the historical `README.md` is staged new, not
an archival copy. All 197 unported files are retained; deletion
status is RED (nothing deleted or authorized here); deletion
manifest eligibility A15+B7+C6+D1 is unchanged and execution is
Jeremy's alone (`docs/gr090_deletion_manifest.md`).

## Per-file crosswalk (225)

| Source path (rel. base) | Class | Bytes | Blob SHA-1 | Staged destination / note | Deletion disposition |
|---|---|---:|---|---|---|
| `.gitignore` | unported | 77 | `c3b3bcb17415480192cb8facc7c4e7cada1f789a` | — untouched | retain (README map update separate) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/LICENSE` | docs | 729 | `c0b880d341f2ad7df6deef5026ad2ab42f047535` | `docs/historical/090_po035/LICENSE` archival copy + paper §12.2/ledger §10 | delete only with whole PO-035 folder later (Jeremy; code unported) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/README.md` | docs | 3583 | `425c437604865fb6442baf14d6d67529bea5664f` | `docs/historical/090_po035/README.md` archival copy + paper §12.2/ledger §10 | delete only with whole PO-035 folder later (Jeremy; code unported) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/SHA256SUMS` | docs | 1729 | `042c2e1845ae426a491be2be514961f7b1160a15` | `docs/historical/090_po035/SHA256SUMS` archival copy + paper §12.2/ledger §10 | delete only with whole PO-035 folder later (Jeremy; code unported) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/claim_ledger.md` | integrated | 4537 | `85415be04554e409a71cf002fecf01a773ee114e` | `docs/historical/090_po035/claim_ledger.md` archival copy + paper §12.2/ledger §10 | delete only with whole PO-035 folder later (Jeremy; code unported) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/claim_ledger.yaml` | integrated | 12042 | `b5d328b00821bf7e8f72708700989938d0d2d6f0` | `docs/historical/090_po035/claim_ledger.yaml` archival copy + paper §12.2/ledger §10 | delete only with whole PO-035 folder later (Jeremy; code unported) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/code/continuum_lorentz_causality.py` | unported | 45091 | `51b46d5c61a8b13d7149ca723fdf144de7468b85` | — float code/tests/scripts unported; exact finite mechanisms in `code/python/gr090_mechanisms.py`, `lean4/GR090/` | retain until separate code/custody decision (Jeremy) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/code/regge_relational_obstruction.py` | unported | 45251 | `f60a408243aa86ab1098d96854cafb076f42824e` | — float code/tests/scripts unported; exact finite mechanisms in `code/python/gr090_mechanisms.py`, `lean4/GR090/` | retain until separate code/custody decision (Jeremy) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_adversarial_continuum_causality.py` | unported | 19216 | `9e0e1cebe3674d7d114af4ca5afded03d8427dd8` | — float code/tests/scripts unported; exact finite mechanisms in `code/python/gr090_mechanisms.py`, `lean4/GR090/` | retain until separate code/custody decision (Jeremy) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_adversarial_regge_relational_obstruction.py` | unported | 29933 | `6532e106d85191039909c37dd6ec236a52041586` | — float code/tests/scripts unported; exact finite mechanisms in `code/python/gr090_mechanisms.py`, `lean4/GR090/` | retain until separate code/custody decision (Jeremy) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_continuum_lorentz_causality.py` | unported | 23765 | `e33a2584796872ca30f72dd3ab1d45d381480c02` | — float code/tests/scripts unported; exact finite mechanisms in `code/python/gr090_mechanisms.py`, `lean4/GR090/` | retain until separate code/custody decision (Jeremy) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_regge_relational_obstruction.py` | unported | 18934 | `e3112f2137fb21f3f513a63b7159ea1f053fff53` | — float code/tests/scripts unported; exact finite mechanisms in `code/python/gr090_mechanisms.py`, `lean4/GR090/` | retain until separate code/custody decision (Jeremy) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/pyproject.toml` | unported | 845 | `1997e2765c20f4db0e79a6e4abf565bc8dbe82a9` | — float code/tests/scripts unported; exact finite mechanisms in `code/python/gr090_mechanisms.py`, `lean4/GR090/` | retain until separate code/custody decision (Jeremy) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/release_identity.json` | docs | 259 | `105c680746704057f6d635a49fc32b3dabef7c39` | `docs/historical/090_po035/release_identity.json` archival copy + paper §12.2/ledger §10 | delete only with whole PO-035 folder later (Jeremy; code unported) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/scripts/build_release_zip.py` | unported | 4192 | `88a3bfae4bdb3057a474851c6ee67b4559c9bed4` | — float code/tests/scripts unported; exact finite mechanisms in `code/python/gr090_mechanisms.py`, `lean4/GR090/` | retain until separate code/custody decision (Jeremy) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/scripts/regen_sha256sums.py` | unported | 2394 | `70d4a1725f9d345abaf35732f02992c48e115c44` | — float code/tests/scripts unported; exact finite mechanisms in `code/python/gr090_mechanisms.py`, `lean4/GR090/` | retain until separate code/custody decision (Jeremy) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/scripts/release_custody.py` | unported | 4318 | `575d9408a22f56c896eedf40cb72247e76667854` | — float code/tests/scripts unported; exact finite mechanisms in `code/python/gr090_mechanisms.py`, `lean4/GR090/` | retain until separate code/custody decision (Jeremy) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/verify_deposit.py` | unported | 2961 | `59153980edcd4503caf89a40c89594cf0bb78136` | — float code/tests/scripts unported; exact finite mechanisms in `code/python/gr090_mechanisms.py`, `lean4/GR090/` | retain until separate code/custody decision (Jeremy) |
| `090_zero_container_relational_spacetime_and_witness_holonomy/zero_container_relational_spacetime_and_witness_holonomy.md` | integrated | 26509 | `3001db3bb17d3e939b6853db9934a5eb08edc073` | `docs/historical/090_po035/zero_container_relational_spacetime_and_witness_holonomy.md` archival copy + paper §12.2/ledger §10 | delete only with whole PO-035 folder later (Jeremy; code unported) |
| `GR_REVIEW_2026-11-26.md` | docs | 34024 | `eafca13a57692a04bfac85627b08989be5162bf4` | `docs/historical/GR_REVIEW_2026-11-26.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |
| `README.md` | unported | 4244 | `102c90a12f815c5c1c81775b9ba51b8ea86c7cce` | — untouched | retain (README map update separate) |
| `REGGE_WALK.md` | integrated | 24312 | `aad852748191ce6ec5fe7748db551fc02fac011b` | `docs/historical/REGGE_WALK.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |
| `SOURCE_TRIAGE_2026-11-28.md` | docs | 26254 | `7050f2ce5c3b6be7ed5bcb6c0d770b5e4e1f0707` | `docs/historical/SOURCE_TRIAGE_2026-11-28.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |
| `big_bang_and_the_gtoc_universe.md` | integrated | 45352 | `f71aa16d6b6493f499fd33c1a95382a2911f0598` | `docs/historical/big_bang_and_the_gtoc_universe.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |
| `big_bang_and_the_gtoc_universe_claim_ledger.md` | docs | 13383 | `a085596e651d548a2e6f8d114cfb59a3e3e8a498` | `docs/historical/big_bang_and_the_gtoc_universe_claim_ledger.md` archival copy; migrated in ledger §4 | delete original later (Jeremy) |
| `code/python/__init__.py` | unported | 12205 | `a92e1ecc87a2a91de566c96d044a75d4db237ea8` | — untouched in place | retain |
| `code/python/application/__init__.py` | unported | 111 | `1bac3b450f3c2ecda201e9d489865b86437a6c5b` | — untouched in place | retain |
| `code/python/application/ddc/__init__.py` | unported | 984 | `60f9d9a6e03bf33b7c9163d70c56fb7ac2e0901d` | — untouched in place | retain |
| `code/python/application/ddc/cascade_solver.py` | unported | 15945 | `b23769969860f8ef76a6f073c8c69e8045fe8237` | — untouched in place | retain |
| `code/python/application/ddc/engine.py` | unported | 19245 | `817d8b93b4fa75b9e552ee61eb9d5cdf555a7e3b` | — untouched in place | retain |
| `code/python/application/ddc/growth_iterator.py` | unported | 5207 | `711f1e43e4eed415949601aded661865d7a40503` | — untouched in place | retain |
| `code/python/application/ddc/router.py` | unported | 4679 | `7ba7bacd83a0d44be3c6e68c6909601b9fb85ce0` | — untouched in place | retain |
| `code/python/application/fences/__init__.py` | unported | 700 | `b1a7c1de5273e954c32718a8d6cda68f471f5f26` | — untouched in place | retain |
| `code/python/application/fences/l1_topological_defects.py` | unported | 12855 | `19de022f4974b3ad4cff150ab382080ee39f16e8` | — untouched in place | retain |
| `code/python/application/pipelines/__init__.py` | unported | 1469 | `bc7fdffab102af2467e0953c55872052e980eba2` | — untouched in place | retain |
| `code/python/application/pipelines/certified.py` | unported | 6134 | `df1202d4f4649debb5fb05c65abaebcee9bc4077` | — untouched in place | retain |
| `code/python/application/pipelines/higgs_certificate.py` | unported | 7444 | `b086953a0746f8c8da4e584eefb93258503bf6f4` | — untouched in place | retain |
| `code/python/application/pipelines/presheaf_lp_coupling.py` | unported | 32399 | `4f3537616a1bdefe387bdba143af8c38fe31ff86` | — untouched in place | retain |
| `code/python/application/pipelines/pure_diagnostics.py` | unported | 4588 | `df1b537be86c4be2ec6d01c5ad34f6725991afa4` | — untouched in place | retain |
| `code/python/application/regge/__init__.py` | unported | 3600 | `3d79137cc9ee85f3ca2e7e83fd08bed552716d34` | — untouched in place | retain |
| `code/python/application/regge/l1_regge.py` | unported | 47711 | `40af853a59abf993f030daea8cafbf47da9a50b6` | — untouched in place | retain |
| `code/python/application/regge/rust_parity.py` | unported | 50322 | `4d649d802bec1f2e0bb6802b965fb908a252e978` | — untouched in place | retain |
| `code/python/application/regge/wdw_constraint.py` | unported | 30418 | `f0c76db5c4dbe0297994d9450cbf22bba0fb1c35` | — untouched in place | retain |
| `code/python/application/solvers/__init__.py` | unported | 1490 | `1479669dca6905c3c6b9e375c7373f95d5b2aeee` | — untouched in place | retain |
| `code/python/application/solvers/_dual_witness_core.py` | unported | 10059 | `e4941822752accbf07efa0adcbfb9797aacd50ff` | — untouched in place | retain |
| `code/python/application/solvers/degree2_dual_witness.py` | unported | 5569 | `5ad9e0468b663f8e702071ff6fe3b046c5600121` | — untouched in place | retain |
| `code/python/application/solvers/degree_generic_residual.py` | unported | 9235 | `5d4a9db0daf8f8c2b1e7f7d7e2f0fe19cdbea4a4` | — untouched in place | retain |
| `code/python/application/solvers/dual_witness.py` | unported | 5346 | `8f202a0893f3f4fdf6ad69b500fcc4638998dbd1` | — untouched in place | retain |
| `code/python/application/solvers/network_lp.py` | unported | 11857 | `c1a1a58dbaf6cbdd3b995fbe83210f8fdfe05226` | — untouched in place | retain |
| `code/python/application/solvers/phi_l1_lp.py` | unported | 6367 | `56c03d854a2662e6a9a37b7b134726f79ba54f04` | — untouched in place | retain |
| `code/python/core.py` | unported | 8481 | `952034783869856e53934e72061e567d2bcc1a48` | — untouched in place | retain |
| `code/python/dimensional_reduction.py` | unported | 11122 | `ca6412a25fe431e8f61e49a71cf555a2dd398fb0` | — untouched in place | retain |
| `code/python/domain/__init__.py` | unported | 363 | `5654e4c4da861a7249dd1e303cd86f7cddc76623` | — untouched in place | retain |
| `code/python/domain/cochain/__init__.py` | unported | 3412 | `3c64ebabcabc8085ca56da65e8d9bd52f099dc55` | — untouched in place | retain |
| `code/python/domain/cochain/dual_certificate.py` | unported | 19903 | `76efb30307d3665f228142452f0f8ddf3d2157b1` | — untouched in place | retain |
| `code/python/domain/cochain/gluing_detection.py` | unported | 11047 | `465a2aea898294573e977e825a4a14c284f84922` | — untouched in place | retain |
| `code/python/domain/cochain/holonomy.py` | unported | 7451 | `830a277e64e6fe4e2f085e59bba132a9d2f75131` | — untouched in place | retain |
| `code/python/domain/cochain/l1_functor.py` | unported | 964 | `308e0484255c6422343e3f38a2ab5bbf6b0b5924` | — untouched in place | retain |
| `code/python/domain/cochain/l1_seminorm.py` | unported | 1679 | `35ea9df117eefaeebb57b98a41f7f0a589cd8f61` | — untouched in place | retain |
| `code/python/domain/cochain/network.py` | unported | 9940 | `a1539f28c5e1190d92f956e173f6c6912f72def1` | — untouched in place | retain |
| `code/python/domain/cochain/nonabelian_dfm.py` | unported | 53220 | `4b54d6d9cce5ac5823514eefd37d8e7d93781e03` | — untouched in place | retain |
| `code/python/domain/cochain/presentation.py` | unported | 13930 | `b006b8dd55d8b54fa30d6dd928b5f589daf4962c` | — untouched in place | retain |
| `code/python/domain/cochain/relative_extension.py` | unported | 9748 | `3d90332ab4825ea0673aee69d75e32581abe26e1` | — untouched in place | retain |
| `code/python/domain/fences/__init__.py` | unported | 143 | `bf392a70d857833289e461f934c5f53c0e1e46d6` | — untouched in place | retain |
| `code/python/domain/fences/barbero_immirzi.py` | unported | 2998 | `e8df79be3a0dade8c0791e971f400ec2707bdf36` | — untouched in place | retain |
| `code/python/domain/fences/causal_regge_cdt.py` | unported | 3982 | `9234cc3a8e14bb2258af8f9ccc96c317f480e603` | — untouched in place | retain |
| `code/python/domain/fences/cosmological_ads.py` | unported | 2494 | `b25c24715ba8d6328e05ad1e4bccdff1e1f7db44` | — untouched in place | retain |
| `code/python/domain/fences/high_energy.py` | unported | 6792 | `4f17176dccb08bb0269e4d9f09afe82be8ee65da` | — untouched in place | retain |
| `code/python/domain/fences/hodge_dirac_susy.py` | unported | 4682 | `4acc6d06a9f6d10f8769ad338e6e3be7fdfc34b6` | — untouched in place | retain |
| `code/python/domain/fences/hodge_split_c3.py` | unported | 3582 | `209190371e76aed54e8ebb38a1aabb1d2e8c40c1` | — untouched in place | retain |
| `code/python/domain/fences/horizon_boundary.py` | unported | 2882 | `c84dce38a1ada1b508772aba6c51778ca0b03ebe` | — untouched in place | retain |
| `code/python/domain/fences/l1_sm_susy_proximity.py` | unported | 7551 | `96fdec7743096ad7418ecc0ca1a6a08dd8c9e971` | — untouched in place | retain |
| `code/python/domain/fences/linear_energy_obstruction.py` | unported | 2332 | `a026b305ad4be13657f13d4b024418b00a7184af` | — untouched in place | retain |
| `code/python/domain/fences/sm_susy_proximity.py` | unported | 1445 | `dc20bfcbdf01542c0f4e415e5fadef2423e8e958` | — untouched in place | retain |
| `code/python/domain/geometry/__init__.py` | unported | 2271 | `7f2207c8ea5361e64f4a33da7440ac7fe0384329` | — untouched in place | retain |
| `code/python/domain/geometry/complex.py` | unported | 6040 | `5d1f383787a3ce1a0254059e2819ff14d07f124f` | — untouched in place | retain |
| `code/python/domain/geometry/finite_cochain_complex.py` | unported | 4700 | `ca162994c64d517811a2fb91aebd7087836977b3` | — untouched in place | retain |
| `code/python/domain/geometry/higher_simplex_assembly.py` | unported | 9517 | `b6d8393b0251f39734c288452dc7df82211c3949` | — untouched in place | retain |
| `code/python/domain/geometry/poset.py` | unported | 3971 | `fc667d9ca6568acd43b993d796440b1ae27989a2` | — untouched in place | retain |
| `code/python/domain/geometry/simplex.py` | unported | 13511 | `f0968789251d55680f44ddac8934a3623667b0fb` | — untouched in place | retain |
| `code/python/domain/geometry/two_patch_carrier.py` | unported | 1305 | `647fb7afed44d650da0cc665ecdb0b69a7ae75ab` | — untouched in place | retain |
| `code/python/domain/ports.py` | unported | 16104 | `2f350b2a08b266ac48521a9623e1b9966e2f51be` | — untouched in place | retain |
| `code/python/domain/presheaf/__init__.py` | unported | 3652 | `bfdfe46d06f9b6cc57cfdd287c47d65ecf43642f` | — untouched in place | retain |
| `code/python/domain/presheaf/basic_matrix.py` | unported | 34430 | `c492cb737fbefd032af5c58494524eed22560909` | — untouched in place | retain |
| `code/python/domain/presheaf/boundary_filling.py` | unported | 9988 | `3f9471cc9f4c17239fbc63071b5538b126eb1485` | — untouched in place | retain |
| `code/python/domain/presheaf/causal_set.py` | unported | 5884 | `21e2255f34cdf326412966fd8ca061198972f70d` | — untouched in place | retain |
| `code/python/domain/presheaf/decoherence.py` | unported | 16467 | `0af224b955ee11ba9b0e7838dece4c300ddbe14a` | — untouched in place | retain |
| `code/python/domain/presheaf/density.py` | unported | 32575 | `388d7ccd0acb964cef2a0ac89544169106011d64` | — untouched in place | retain |
| `code/python/domain/presheaf/density_matrix.py` | unported | 1115 | `991bf65da67f8ee3b110534b4d36a2ab30e0505f` | — untouched in place | retain |
| `code/python/domain/presheaf/horizon_gluing.py` | unported | 62487 | `2b57946b3fefc5bba1c171eea6b651e7d36ccf63` | — untouched in place | retain |
| `code/python/domain/presheaf/horizon_report_fibre.py` | unported | 31232 | `26011ce89da2fe3c80a884956de7001860d1c584` | — untouched in place | retain |
| `code/python/domain/presheaf/null_cone_clock.py` | unported | 6928 | `ff38a3ad08257eecd3b860422e8a37bae63e2ba8` | — untouched in place | retain |
| `code/python/domain/presheaf/quantum_presheaf.py` | unported | 30625 | `ce4ac185c2ba4cdb96d3ba48bc1dd9dca90f4904` | — untouched in place | retain |
| `code/python/domain/regge/__init__.py` | unported | 8959 | `f2c89158d82b2b37728cc4ab1425f045d57ac712` | — untouched in place | retain |
| `code/python/domain/regge/alpha_wall.py` | unported | 9315 | `99414a32d9f9a377e80fd3bcf76084c4f6c2925b` | — untouched in place | retain |
| `code/python/domain/regge/bianchi.py` | unported | 4051 | `8dc9b6074b0e207c1004dcd22f6882999ca7c3e2` | — untouched in place | retain |
| `code/python/domain/regge/cauchy_sandwich.py` | unported | 32969 | `124207d4e7eda8ab1b19909f807f399e28265eb4` | — untouched in place | retain |
| `code/python/domain/regge/climb.py` | unported | 6748 | `abc6ab6290e2e90a17801aad0bbb4b9534960f0b` | — untouched in place | retain |
| `code/python/domain/regge/conformal_descent.py` | unported | 71606 | `52ad1c7d2fb73e2f327a820cc55a4e6636f830c7` | — untouched in place | retain |
| `code/python/domain/regge/curved_hinge_dirac.py` | unported | 13131 | `6a4f57c1518b6d876bc9ea08e21d1f7837982fa3` | — untouched in place | retain |
| `code/python/domain/regge/deficit_hexwall.py` | unported | 2809 | `7c31b7126f19ec354e64891a07538f3afc21d5f6` | — untouched in place | retain |
| `code/python/domain/regge/dual_cell_word.py` | unported | 5990 | `7aa75a85e849864886bc00eb82a06ee771042209` | — untouched in place | retain |
| `code/python/domain/regge/freudenthal_bianchi.py` | unported | 13243 | `41bbe0c64408f7f142e2871449ceeadbab582314` | — untouched in place | retain |
| `code/python/domain/regge/kasner.py` | unported | 7625 | `5c0d9ccfcec56699cbdb57a8e845e796e90b4c84` | — untouched in place | retain |
| `code/python/domain/regge/kasner_refinement.py` | unported | 12208 | `12953607a773dece0c08b101bb7123df01dd99b0` | — untouched in place | retain |
| `code/python/domain/regge/lorentz_norm.py` | unported | 39661 | `3d37ee3293d1c771933b0f633a6ce256d76132bb` | — untouched in place | retain |
| `code/python/domain/regge/lorentzian_regge.py` | unported | 73013 | `b2a28609f6ad9131bdfb86d8ce24e60787908c0b` | — untouched in place | retain |
| `code/python/domain/regge/metric_returns.py` | unported | 7007 | `030e77b1bdaa4a61597c52647ed382cde5d4fcbc` | — untouched in place | retain |
| `code/python/domain/regge/monte_carlo.py` | unported | 15168 | `4ff791ed55c4be45b01e22cef6a29d4defc84ad1` | — untouched in place | retain |
| `code/python/domain/regge/path_kernel_lift.py` | unported | 9780 | `bb087897bb7413b5ef7c7ed3146611ce10f83f0f` | — untouched in place | retain |
| `code/python/domain/regge/ponzano_regge.py` | unported | 20924 | `71a78bcd728bc69e12e9f7f558e5ed7db99164b5` | — untouched in place | retain |
| `code/python/domain/regge/ponzano_regge_6j.py` | unported | 7584 | `b0964978a48ce075fa9ac3ac83a882fb5c7e581f` | — untouched in place | retain |
| `code/python/domain/regge/regge_residual.py` | unported | 6107 | `38957e4b0031f29dd63ca3187ab578bf30d27e55` | — untouched in place | retain |
| `code/python/domain/regge/regge_update_checker.py` | unported | 12600 | `3e5bebb6eb4dafdfbafb4635e0e69d910d6c1b00` | — untouched in place | retain |
| `code/python/domain/regge/s4b_branch_certificate.py` | unported | 30560 | `e2017c58c3b2bb045eee8f88f05c396329d9f136` | — untouched in place | retain |
| `code/python/domain/regge/walk.py` | unported | 11661 | `e27041eb194b9ba93eb1362f821c2f0d5f538a37` | — untouched in place | retain |
| `code/python/domain/result.py` | unported | 2370 | `113047cc0cf6faa898fcbaea9593001aa534bd2b` | — untouched in place | retain |
| `code/python/domain/solvers/__init__.py` | unported | 3424 | `199c0661983c0be76b17fbb2bc972250ef03a5b6` | — untouched in place | retain |
| `code/python/domain/solvers/evidence.py` | unported | 6933 | `55c0dd3a750f2e613976ca41bb3cbda7cb77cbf9` | — untouched in place | retain |
| `code/python/domain/solvers/exact_lp.py` | unported | 16404 | `dc67a79555b6ea28b419cffda1207f138848ee24` | — untouched in place | retain |
| `code/python/domain/solvers/finite_obstruction.py` | unported | 11133 | `f1f354e259bbe445369ed1b7c1a922bc52339b42` | — untouched in place | retain |
| `code/python/domain/solvers/gram_audit.py` | unported | 12146 | `8d6f2a1091a0c10c9e023f2d50efc113df1ba28d` | — untouched in place | retain |
| `code/python/domain/solvers/hodge_primal_dual.py` | unported | 7097 | `9aa398be268ea6430a32c02ede58ff915c821b56` | — untouched in place | retain |
| `code/python/domain/solvers/network_simplex/__init__.py` | unported | 842 | `d6e89afe18712947e8e48ced19c2b0fd638ff439` | — untouched in place | retain |
| `code/python/domain/solvers/network_simplex/basis.py` | unported | 2119 | `30ef22a92546b2f60a70cb51bb9bd733d039db1b` | — untouched in place | retain |
| `code/python/domain/solvers/network_simplex/boundary.py` | unported | 4974 | `7e1f577101d7bc99eabaf36c1036bbef67ca30cb` | — untouched in place | retain |
| `code/python/domain/solvers/network_simplex/error.py` | unported | 3508 | `4e12d8b4bb1dedbe6337a10b02b1f6109adad091` | — untouched in place | retain |
| `code/python/domain/solvers/network_simplex/graph.py` | unported | 975 | `a7d4ee64c9a22b9346b7638b947190c23e6fabb6` | — untouched in place | retain |
| `code/python/domain/solvers/network_simplex/solution.py` | unported | 793 | `62e7de53f84b0a2e98cf65bfa670323a13c5073a` | — untouched in place | retain |
| `code/python/domain/solvers/network_simplex/solver.py` | unported | 8174 | `c18e77a3eb3660f839814fc309baccf8a916e26a` | — untouched in place | retain |
| `code/python/domain/solvers/nonlinear_certificate.py` | unported | 13037 | `067b4e90bd8eabbe0e18828fda25338b77833da3` | — untouched in place | retain |
| `code/python/domain/solvers/q_obstruction.py` | unported | 26925 | `0c14b3ab0ff13c3a2f249ad268c177c4cdded702` | — untouched in place | retain |
| `code/python/entrypoints/__init__.py` | unported | 745 | `7219645973bef36f8fd4bf80f18d0e246b9ab5f1` | — untouched in place | retain |
| `code/python/entrypoints/claim_vs_reality.py` | unported | 2306 | `341bcc70e8188f31aa5a7c3396d9c1c1e115fda8` | — untouched in place | retain |
| `code/python/entrypoints/claim_vs_reality_plots.py` | unported | 10697 | `b6105c857a4c11e90fc2e86951523ba70d77af2f` | — untouched in place | retain |
| `code/python/entrypoints/run_notebook.py` | unported | 4401 | `d39efe4aeafe821a05ac4dd3edd139763fb8150f` | — untouched in place | retain |
| `code/python/gauge_selection_rge.py` | unported | 27846 | `bee9464d6d28f1afb859a92ba4f2bbd5f3c96cf6` | — untouched in place | retain |
| `code/python/infrastructure/__init__.py` | unported | 479 | `022dc6fff7d535950a9a89b68ca651a55a6c8dc3` | — untouched in place | retain |
| `code/python/infrastructure/legacy_quarantine/__init__.py` | unported | 1819 | `39d582f69528a0860726f398a1dd957aedb4a839` | — untouched in place | retain |
| `code/python/infrastructure/legacy_quarantine/gauge_higgs_susy_derivation.py` | unported | 7200 | `dec47a683b9a58d43a85988d1e45dde36a9bbf87` | — untouched in place | retain |
| `code/python/infrastructure/legacy_quarantine/gauge_higgs_susy_solver.py` | unported | 3056 | `26806a0fb80121f46974d59d6576834f5be941fb` | — untouched in place | retain |
| `code/python/infrastructure/legacy_quarantine/regge_susy_saturation_solver.py` | unported | 6602 | `48aaf63716b848e97df66571ad66a7e920f05d27` | — untouched in place | retain |
| `code/python/infrastructure/legacy_quarantine/solver.py` | unported | 7642 | `599fc2f41871d75ed19c64f20099333ecd3ba788` | — untouched in place | retain |
| `code/python/infrastructure/rust_bridge/__init__.py` | unported | 1508 | `342b7b32ae0fd6d9b81da19f5587dcfe0158d2c1` | — untouched in place | retain |
| `code/python/infrastructure/rust_bridge/physics_crates_bridge.py` | unported | 21492 | `b4f0921c413bce4c567f4906543072d6afaaa0ad` | — untouched in place | retain |
| `code/python/infrastructure/rust_bridge/regge_4d_receipt.py` | unported | 20044 | `f60b8062de5cc86c2d481016e2587e3d3b83d194` | — untouched in place | retain |
| `code/python/infrastructure/trace_recorder.py` | unported | 5701 | `48109705d989882cb70adea9df6340d28a9ea827` | — untouched in place | retain |
| `code/python/l1_defect_combinatorics.py` | unported | 30689 | `b0fd8c9c2389d45dd2e4c351b5d8114f24d7ad69` | — untouched in place | retain |
| `code/python/quantum_presheaf.py` | unported | 47814 | `4dc3875dcc4ff6e8f16b625d397b394f66700946` | — untouched in place | retain |
| `code/python/spectral_rg_stability.py` | unported | 29145 | `73f7d0c0ca5279b5b728cb0aa9d08478811302e3` | — untouched in place | retain |
| `code/python/test_speculative_physics.py` | unported | 25648 | `980b0cbf401c2dd37faf44af7b33b19a7c2836bd` | — untouched in place | retain |
| `code/python/transport_holonomy_tiling.py` | unported | 20596 | `702109a75628e9fb0322568bb6001422ecee9825` | — untouched in place | retain |
| `constraint_closure_and_the_l1structure_of_physical_law.md` | integrated | 64211 | `6853525fe00e5cd6e8a96ca1fc1febac6719e348` | `docs/historical/constraint_closure_and_the_l1structure_of_physical_law.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |
| `constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md` | docs | 42373 | `9c8080cdea8a35603c8d3f00df45bd8f38da5391` | `docs/historical/constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md` archival copy; migrated in ledger §4 | delete original later (Jeremy) |
| `constraint_closure_l1_toy_model_claim_ledger.md` | docs | 6266 | `714af275c900e1583a5cba9084c3a510345a45b0` | `docs/historical/constraint_closure_l1_toy_model_claim_ledger.md` archival copy; migrated in ledger §4 | delete original later (Jeremy) |
| `docs/null_cone_bundle.md` | docs | 4957 | `523e6b7d91eeb39b239bcb24f98d0b2794d925d1` | already in `docs/`; untouched | retain |
| `docs/null_cone_letter_and_reconstruction.md` | docs | 25490 | `7440bb81ac8c8a164d27bea38f48cc2d566e4d67` | already in `docs/`; untouched | retain |
| `docs/null_cone_reading.md` | docs | 53779 | `9db0235460a1a3f11be57e4b714552218de9c7f3` | already in `docs/`; untouched | retain |
| `gr_py_refactor.md` | docs | 82735 | `e709fcb2f087ea67945478031f47171dd08446fd` | `docs/historical/gr_py_refactor.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |
| `lean4/GR002.lean` | unported | 1793 | `285655b68e58466a883b4453ed2c52747b50a753` | — untouched in place | retain |
| `lean4/GR002/AxiomAudit.lean` | unported | 43526 | `59a5b7a8e9aa280e7ea9d5bde1714a8f70d228bd` | — untouched in place | retain |
| `lean4/GR002/ConformalScaleDescent.lean` | unported | 62829 | `ba9d4cef1812aee49395f266df3fe319e596dc2c` | — untouched in place | retain |
| `lean4/GR002/ExactRat.lean` | unported | 52664 | `e84ffefc59da9d38b32883f7039714ca0505586a` | — untouched in place | retain |
| `lean4/GR002/GramSchurCompleteness.lean` | unported | 27655 | `f7e55ae0fbdf56cb784cc136eb5da0557abeb096` | — untouched in place | retain |
| `lean4/GR002/HodgeComplexGeneral.lean` | unported | 6949 | `cc48700cdad33fc345dec5f54d44132d555c666a` | — untouched in place | retain |
| `lean4/GR002/HodgeDiracSUSY.lean` | unported | 1915 | `586d440c740b85bc8877bbf0f82f1ed9c93b7fb2` | — untouched in place | retain |
| `lean4/GR002/HodgeSplitC3.lean` | unported | 6939 | `00de5931cfdb3b215ec95c503e16442b4f2f6c59` | — untouched in place | retain |
| `lean4/GR002/HorizonReportFibre.lean` | unported | 14418 | `4b742b3b82c290e3101a4f2778a1c6eb71f87b21` | — untouched in place | retain |
| `lean4/GR002/IntrinsicLorentzianRegge.lean` | unported | 146654 | `d05472b89bd9377ca4a12fed9866422bb98adfba` | — untouched in place | retain |
| `lean4/GR002/LinearEnergy.lean` | unported | 6197 | `4fff609898dddcee042c87dcb6d4612283fee90d` | — untouched in place | retain |
| `lean4/GR002/LorentzNormObstruction.lean` | unported | 14573 | `8e83f06a6a5970cbee4f185f910b085e57669622` | — untouched in place | retain |
| `lean4/GR002/LossCocycle.lean` | unported | 4306 | `274275afb0fb688d19639931f47a828df10b12de` | — untouched in place | retain |
| `lean4/GR002/NonlinearL1Bound.lean` | unported | 8385 | `16c2df47bfa21dd03a3b8e1c89ad78b73d8f7b2a` | — untouched in place | retain |
| `lean4/GR002/ObserverCovariantPairing.lean` | unported | 24679 | `117ad94ed21d1eb16e23ed655cc300761e70b9c4` | — untouched in place | retain |
| `lean4/GR002/ObserverRefinementAndLGGR.lean` | unported | 51996 | `049ed713ae7f04e93de9262f627f57a0d06ad0b0` | — untouched in place | retain |
| `lean4/GR002/PatchGluingHorizon.lean` | unported | 67506 | `074a0bff8b8bfce7695dff895000fb59e3d8a4ae` | — untouched in place | retain |
| `lean4/GR002/PhaseClosureCounterexample.lean` | unported | 6733 | `96155f0a70acffbd22adec26813fbab7b551aa76` | — untouched in place | retain |
| `lean4/GR002/PonzanoRegge6j.lean` | unported | 21625 | `0a2044fd2dfd6aef10b74f1f527737a416ccaa05` | — untouched in place | retain |
| `lean4/GR002/QuotientL1Duality.lean` | unported | 14763 | `6ff068d14989934540f88219b8ec5351cb05127f` | — untouched in place | retain |
| `lean4/GR002/RaveraDfmCartanRegge.lean` | unported | 19646 | `58b8047626c14ed8c97a8ef2206e602c047930a0` | — untouched in place | retain |
| `lean4/GR002/ReggeDeficit.lean` | unported | 4042 | `c07a9bd12270233a7d2cfcdd56f5c421f3f4000e` | — untouched in place | retain |
| `lean4/GR002/ReggeFiniteAction.lean` | unported | 3283 | `58cd3a42d7b6505e69f43214619fd5da6a6face8` | — untouched in place | retain |
| `lean4/GR002/RestrictionContractivity.lean` | unported | 14219 | `7ddc1144331e2f797bcbd4edaa40227f9e1df12d` | — untouched in place | retain |
| `lean4/GR002/SimplicialComplex.lean` | unported | 19877 | `94ea9dcc75da60ed702683bb4dcc09ecd862ddbe` | — untouched in place | retain |
| `lean4/GR002/StrongLPDuality.lean` | unported | 79766 | `5fabd5b23a1d6a1a82f99bf89082b08a7045c4e0` | — untouched in place | retain |
| `lean4/GR002/TopDimensionVanishing.lean` | unported | 1448 | `461743576f3d1fbc0a869849764437e90dfd6069` | — untouched in place | retain |
| `lean4/GR002/WittenSpectralPairing.lean` | unported | 4351 | `e28d89abcc5694c51dd7f7d61cacfdcde65f9e90` | — untouched in place | retain |
| `lean4/HodgeDiracSUSY.lean` | unported | 28 | `4560ca6b23d9392424e741e3743a2855d8d60879` | — (pre-existing forwarding shim into `GR002.*`) | delete later only after importer/lakefile rewiring to `GR002.*` (Jeremy); not done here |
| `lean4/HodgeSplitC3.lean` | unported | 26 | `a77f5423a5a6c9fd33c0ae28c2236a51b3f06090` | — (pre-existing forwarding shim into `GR002.*`) | delete later only after importer/lakefile rewiring to `GR002.*` (Jeremy); not done here |
| `lean4/LICENSE` | unported | 11357 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` | — untouched in place | retain |
| `lean4/LinearEnergy.lean` | unported | 26 | `1add5b42721e2e78ae8adf2144e562b9a0d4e91a` | — (pre-existing forwarding shim into `GR002.*`) | delete later only after importer/lakefile rewiring to `GR002.*` (Jeremy); not done here |
| `lean4/Monograph.lean` | unported | 318 | `11caf7bc1dbc52f61efebf116d417283385aa88a` | — untouched in place | retain |
| `lean4/Monograph/BoundaryGluing.lean` | unported | 1687 | `c1e11ff029a53ca6ddeea2843db613bfa8af6725` | — untouched in place | retain |
| `lean4/PonzanoRegge6j.lean` | unported | 28 | `db470a4db8dad04aa19ae43854241e32cb2d73bf` | — (pre-existing forwarding shim into `GR002.*`) | delete later only after importer/lakefile rewiring to `GR002.*` (Jeremy); not done here |
| `lean4/Reasoning/WalkHolonomy.lean` | unported | 8620 | `7da8e92d692df7656d32e21369a71132c30f1cc5` | — untouched in place | retain |
| `lean4/ReggeDeficit.lean` | unported | 26 | `74b219125fe14bf4f8f9533d6634e47f96720a17` | — (pre-existing forwarding shim into `GR002.*`) | delete later only after importer/lakefile rewiring to `GR002.*` (Jeremy); not done here |
| `lean4/TopDimensionVanishing.lean` | unported | 35 | `677adf3ff9c70ccb4879e473f039acd559356cd3` | — (pre-existing forwarding shim into `GR002.*`) | delete later only after importer/lakefile rewiring to `GR002.*` (Jeremy); not done here |
| `lean4/WitnessedDifference/AdditiveTensorCompletion.lean` | unported | 31858 | `aff0ecf0ecdac9115dac8f759bfd33435c47826d` | — untouched in place | retain |
| `lean4/WitnessedDifference/BoxReggeAction.lean` | unported | 15979 | `87cadf6311eb4117674a0bf59a45e6869178b879` | — untouched in place | retain |
| `lean4/WitnessedDifference/CayleyMengerSchlafli.lean` | unported | 165238 | `8ecc79eea55bf09eb2e8bfac83905596718a59a5` | — untouched in place | retain |
| `lean4/WitnessedDifference/ClockComparison.lean` | unported | 13584 | `aec9631384dd44b9be18a00748debf31bc43babd` | — untouched in place | retain |
| `lean4/WitnessedDifference/Core.lean` | unported | 5423 | `7fd6ba0d858215c2f7f38b55ed806536c847c74c` | — untouched in place | retain |
| `lean4/WitnessedDifference/DaggerObserverPairing.lean` | unported | 11045 | `2f08e043dbaab610696c98132fd5cbe044781e0f` | — untouched in place | retain |
| `lean4/WitnessedDifference/Difference.lean` | unported | 1430 | `77abe36c41379727f0d0c5f77b1e79f6a6530d0f` | — untouched in place | retain |
| `lean4/WitnessedDifference/FamilyClosureNaturality.lean` | unported | 22044 | `be78d5d84db263fd85ce3c0af1cdba1e0fed9ec0` | — untouched in place | retain |
| `lean4/WitnessedDifference/FiniteGravityObstructions.lean` | unported | 25407 | `82dad62a8e6b5084b5389888512f4a249263bbc3` | — untouched in place | retain |
| `lean4/WitnessedDifference/FiniteHermitianization.lean` | unported | 43054 | `d9f36e46f32d076fcf42f4da3eb1c4a2ebd7ba0e` | — untouched in place | retain |
| `lean4/WitnessedDifference/GraphTallyCohomology.lean` | unported | 41981 | `f904b3cc5825488698fc0ae35b83d2ac337a0dbc` | — untouched in place | retain |
| `lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean` | unported | 62575 | `b74b92efa3f58530da97466a2c8024458ebfccd3` | — untouched in place | retain |
| `lean4/WitnessedDifference/NonabelianCurvatureShadow.lean` | unported | 34208 | `f4cdcd86476f2d0af816a537d9c9894eba4cabf8` | — untouched in place | retain |
| `lean4/WitnessedDifference/Observer.lean` | unported | 4845 | `953f3c57ef3418cb5d042d463a6a99243c0b21f4` | — untouched in place | retain |
| `lean4/WitnessedDifference/RulerTransport.lean` | unported | 4702 | `1fbf356ae9d7d2d896e6ca69cc1abb7603c7e1d2` | — untouched in place | retain |
| `lean4/WitnessedDifference/Succession.lean` | unported | 8315 | `df19901677ad8a09a222401ced844ab87bb0bfb1` | — untouched in place | retain |
| `lean4/lake-manifest.json` | unported | 137 | `5e107281410732f3504f7259ce643a8eae5b84be` | — untouched in place | retain |
| `lean4/lakefile.toml` | integrated | 1449 | `c03d9b2a57a3a1ba23ccd124267c851125def447` | `lean4/lakefile.toml` (staged, GR090 registration only) | retain |
| `lean4/lean-toolchain` | unported | 25 | `025e59548e48cf71f2744154e2890beefe30a258` | — untouched in place | retain |
| `llm.txt` | unported | 29914 | `e60a9b611e1aa973da91307f0f9bdf736aeeb0ba` | — | delete or regenerate later (Jeremy) |
| `panep_math_phys_review.md` | docs | 69340 | `94b6e232d021ff6bd057a8f704dc266a0cae18eb` | `docs/historical/panep_math_phys_review.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |
| `paper.md` | integrated | 55864 | `9a3e5635eb98c3576e88027215c4c0363001e6da` | `paper.md` (staged, extended) | retain |
| `paper_claim_ledger.md` | integrated | 77873 | `dcda0b18405082e8aee2f6d40a6f923aee0cc816` | `paper_claim_ledger.md` (staged, extended) | retain |
| `progressive_prompt_sequences.md` | docs | 48095 | `bf5e16d870a3859464735720ef9a0d5e3d6784e7` | `docs/historical/progressive_prompt_sequences.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |
| `regge_wall_alpha_conjecture.md` | integrated | 14632 | `01a5ac214f63d780885cbe10743c08151862d322` | `docs/historical/regge_wall_alpha_conjecture.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |
| `salvage_assessment_20260802.md` | docs | 9821 | `5931e65d24dac898b2680b94b6edb253ba20670f` | `docs/historical/salvage_assessment_20260802.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |
| `scaling_limits_on_l1_causal_lattice.md` | integrated | 21246 | `9df4c0c301ba7bac7978f44d2c904da4983c304b` | `docs/historical/scaling_limits_on_l1_causal_lattice.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |
| `spectral_sequences_growth_filtration.md` | integrated | 15689 | `96d5695dfdee5fce93d465d05511bbfd33d34d7e` | `docs/historical/spectral_sequences_growth_filtration.md` archival copy + paper §12.3 | delete original later (Jeremy; check inbound links) |

## Fences

- Unported Python/Lean estates keep their existing epistemic status;
  per-module exactness (float vs `Fraction`), the duplicate-owner
  census (root vs domain `quantum_presheaf.py`; three LP/dual-certificate
  owners; `GR002.ExactRat` vs `WitnessedDifference.FiniteHermitianization`
  rational owners), and aggregate lake builds are separate work, not
  settled by this crosswalk.
- The 090 float code/tests are unported, not replaced: Slice B
  mechanizes finite exact mechanisms only. Reported 090 test counts
  were not rerun here.
- Licenses are per-tree (PO-035 CC-BY-4.0 text / Apache-2.0 code,
  with its `pyproject.toml` declaring only Apache-2.0; `lean4/`
  Apache-2.0; big-bang CC-BY-4.0) and travel with archival copies.
- Scope fences (PR1529 repair): R01–R04 remain
  `REQUIRES_CORRECTION`; GR emergence, Lorentz emergence, continuum
  limit, and dynamical halting remain OPEN. Odd-antisymmetric Dirac
  parity is Lean dimensions 1 and 3 only (Python seeded instances
  1/3/5); the diamond result is Lean recurrence arithmetic for the
  defined `diamondCount` plus Python enumeration for `n ≤ 8`, not a
  Lean enumeration-cardinality theorem; tensor sign is the specific
  two-step coefficient `1+s`, not general nilpotency; nonabelian
  gauge conjugation is a finite seeded Python permutation instance,
  not a universal theorem. The historical quotient expression
  `d^1δ mod im(d^0)` is ill-typed (paper §12.4.1: `C^1/im(d^0)`,
  `d^1δ ∈ C^2`, `ker/im` of the induced map) and survives only in
  archival copies, marked as requiring correction. Exact triangle
  optimum: `min_α Σ_e|δ_e-(d^0α)_e| = |δ_0+δ_1+δ_2|` (cost `3` at
  `δ=(1,1,1)`); the `≥1` witness bound is not sharp. Certificate
  checking validates supplied data; it discovers no witness, repair,
  or optimum.
- Canonical ownership / compatibility: GR090 is a finite-instance
  layer beside existing owners in this estate, not a new framework
  and not a replacement. General cochain/cohomology:
  `lean4/GR002/SimplicialComplex.lean` (`delta_sq`, `class_eq_iff`);
  quotient/dual certificates: `lean4/GR002/QuotientL1Duality.lean`
  (`weak_lp_duality`, `weighted_weak_lp_duality`, …) and
  `lean4/GR002/StrongLPDuality.lean`
  (`weighted_l1_strong_duality_exists`, …); nonabelian gauge:
  `lean4/WitnessedDifference/NonabelianCurvatureShadow.lean`
  (`gaugeTransform`, `walkBij_gauge_covariant`,
  `walkBij_closed_loop_conjugacy`, `flat_iff_closed_loops_id`);
  Python: `code/python/domain/cochain/{holonomy,dual_certificate,nonabelian_dfm}.py`
  (mixed float/exact; per-module exactness census still owed).
  `lean4/GR090/` imports only its own modules and is imported by
  none of the above; `code/python/gr090_mechanisms.py` imports only
  the standard library. No shim/alias/forwarding layer is created
  and nothing is moved; future consolidation rewires importers to
  the canonical owner and deletes the duplicate instance.
  Aleph-side equivalents were identified only at module-owner level
  from a local owner map (certified-holonomy, cochain-boundary,
  finite-obstruction, gauge modules) without a local declaration
  mirror to verify against, and no DDA mirror was available locally
  in this repair: **no Aleph/DDA equivalence, import, or
  compatibility is asserted** — that declaration-level census is an
  open fence, not a settled negative.
