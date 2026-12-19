# GR090 proposed deletion manifest — for Jeremy's approval (nothing deleted)

**AuthorityEffect: None. Genesis: None.** Companion to
`docs/gr090_source_crosswalk.md` (225 fetched source rows, base
`atlas/papers/006_quantum_mechanics_and_gravity/000_general_relativity/`,
observed main `f05817c5271fe97bb1194ed270530eccadcab4c8`) and ledger
§13. This manifest proposes; it deletes nothing, stages no deletion,
and creates no shim. Every deletion below needs Jeremy's explicit
word, category by category. PO-035 R01–R04 remain
`REQUIRES_CORRECTION`; no Lorentz/Einstein/Regge-identification/
halting/functorial claim is made or discharged by any disposition here
(paper §12.1–12.2, ledger §§10–11).

## Validation receipt (this slice, recomputed locally)

- Crosswalk rows parsed: **225**; unique source paths 225, unique
  blob SHA-1s 225, no duplicates. Classes: integrated 12, docs 16,
  unported 197. Every row carries original path, class, byte count,
  blob SHA-1, retained destination/note, and deletion disposition.
- Archival copies present locally: **22/22 byte-identical** to their
  crosswalk rows (byte count and git blob SHA-1 recomputed; SHA-256
  of each copy listed in categories A/B below). The only other file
  under `docs/historical/` is its own `README.md` index.
- **Fence — absent bytes:** the other **203** source rows have no
  source-identical bytes in this work copy (`paper.md` /
  `paper_claim_ledger.md` are present only as the extended staged
  versions, which differ from the source rows by design). Their
  byte counts and blob SHA-1s are crosswalk-supplied values, **not**
  recomputed here; re-verify against the repo tree at deletion time.
- Unique contribution / replacement coverage, by construction:
  integrated rows' retained content lives in paper §12 / ledger
  §§10–13 at the statuses recorded there (summary coverage, not a
  byte replacement); docs rows are historical/process provenance
  (paper §12.3, `docs/gr090_historical_process_disposition.md`);
  unported rows have **no replacement coverage** — they are unique
  evidence retained in place, which is exactly why they are not
  deletion-eligible. Byte-level replacement coverage exists only
  where an archival copy is verified above (22 files).

## PO-035 custody fence (stale SHA256SUMS)

The archived `docs/historical/090_po035/SHA256SUMS` does **not**
verify the archived tree and is not a deposit-custody receipt:
of its 18 listed paths, 3 match the archive (`LICENSE`,
`claim_ledger.yaml`, `release_identity.json`), 3 mismatch
(`README.md`, `claim_ledger.md`,
`zero_container_relational_spacetime_and_witness_holonomy.md`), and
12 are absent from the archive — the 11 unported PO-035 code/test/
script/config rows in category E plus a `.gitignore` that has no
crosswalk row (not fetched; its source existence is unverified
here). `SHA256SUMS` itself is unlisted, as usual. Retain it as
historical provenance; do not regenerate it silently and do not
delete originals or claim release custody on its basis.
Regeneration/reconciliation is a separate Jeremy decision.


## Relocated archival manifest (new, separate) and deletion status

`docs/gr090_relocated_archival_sha256sums.txt` is a **new, separate**
SHA-256 manifest for the relocated archival package: every file
currently under `docs/historical/` (including `090_po035/` and the
archive's own `README.md` index), paths relative to
`docs/historical/`. Verify from `docs/historical/` with
`sha256sum -c ../gr090_relocated_archival_sha256sums.txt`. It
certifies **current staged bytes only** — not PO-035 deposit
custody, not the root originals, and not deletion safety. The
original `docs/historical/090_po035/SHA256SUMS` is preserved
byte-identical and remains stale against the archive: **3 valid /
3 mismatch / 12 absent** (custody fence above); the new manifest
does not regenerate, repair, or supersede it. The **22/22
byte-identical** claim has exactly this scope: the 22 archival
copies (categories A15 + B7) match their crosswalk rows' byte
counts and git blob SHA-1s; `docs/historical/README.md` is the one
additional staged file and is not an archival copy. All **197
unported** source files are retained in place. **Deletion status:
RED — nothing deleted, nothing staged for deletion, nothing
authorized by this manifest.** Eligibility is unchanged:
**A15 + B7 + C6 + D1** (with E11 + F185 retain), each category
still requiring its stated precondition (inbound-link check,
folder-only custody decision, importer rewiring, regeneration
decision) and Jeremy's explicit word; execution is Jeremy's alone.

## Category A — copied historical: original deletable after inbound-link check (15)

Byte-identical archival copy verified (SHA-256 below); retained
content additionally summarized in paper §12.3 / ledger §4 where
integrated. Deleting the original loses no bytes and no unique
evidence, provided no live inbound link depends on the root path.
Check inbound links first; no forwarding shim replaces any of these.

| Original (delete candidate) | Class | Bytes | Blob SHA-1 | Retained archival copy | SHA-256 of copy |
|---|---|---:|---|---|---|

| `GR_REVIEW_2026-11-26.md` | docs | 34024 | `eafca13a57692a04bfac85627b08989be5162bf4` | `docs/historical/GR_REVIEW_2026-11-26.md` | `ceabdf945cb90316820f22f081c95cfa1f48d502051191a59d6869d0c4baa9f5` |
| `REGGE_WALK.md` | integrated | 24312 | `aad852748191ce6ec5fe7748db551fc02fac011b` | `docs/historical/REGGE_WALK.md` | `5b059d89d219b244833fdc93df2423a521efa0d0c52f8802413cc5e066789a46` |
| `SOURCE_TRIAGE_2026-11-28.md` | docs | 26254 | `7050f2ce5c3b6be7ed5bcb6c0d770b5e4e1f0707` | `docs/historical/SOURCE_TRIAGE_2026-11-28.md` | `909cdd583480b80e8057434a70f4c7728f9bf0362e17c82f2d670c2b3cb86bdc` |
| `big_bang_and_the_gtoc_universe.md` | integrated | 45352 | `f71aa16d6b6493f499fd33c1a95382a2911f0598` | `docs/historical/big_bang_and_the_gtoc_universe.md` | `076b48948e2379a917b01fb8c2039963833ae0e0866fb66ff5d679b33c785fd5` |
| `big_bang_and_the_gtoc_universe_claim_ledger.md` | docs | 13383 | `a085596e651d548a2e6f8d114cfb59a3e3e8a498` | `docs/historical/big_bang_and_the_gtoc_universe_claim_ledger.md` | `72e1b8933a6c3a19a957340f10b94d9251b50961a7b3be732d4c719250b50ab3` |
| `constraint_closure_and_the_l1structure_of_physical_law.md` | integrated | 64211 | `6853525fe00e5cd6e8a96ca1fc1febac6719e348` | `docs/historical/constraint_closure_and_the_l1structure_of_physical_law.md` | `7247a5b4dd1b0b1f40d67253997a8ec79e5a7e02a0d94ebfbd6de765ea3b3dad` |
| `constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md` | docs | 42373 | `9c8080cdea8a35603c8d3f00df45bd8f38da5391` | `docs/historical/constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md` | `ed0a4ae5d42544380ea0bdc33c1ce7e3208b4f6fdf453b920b6070bccc073fa9` |
| `constraint_closure_l1_toy_model_claim_ledger.md` | docs | 6266 | `714af275c900e1583a5cba9084c3a510345a45b0` | `docs/historical/constraint_closure_l1_toy_model_claim_ledger.md` | `9b84993fd9d4ac8a38f060faa23f27bfd26b12564eb4415287b7f5fb1ef8b8be` |
| `gr_py_refactor.md` | docs | 82735 | `e709fcb2f087ea67945478031f47171dd08446fd` | `docs/historical/gr_py_refactor.md` | `6b46fbed75035427a926eb0e0ccf77c1be9784b754586026d677a5aac64f1fc0` |
| `panep_math_phys_review.md` | docs | 69340 | `94b6e232d021ff6bd057a8f704dc266a0cae18eb` | `docs/historical/panep_math_phys_review.md` | `bd8ccd33295edc1adbad13b7fb597f5ec8bd342502ffee85088fc00e6a69c47d` |
| `progressive_prompt_sequences.md` | docs | 48095 | `bf5e16d870a3859464735720ef9a0d5e3d6784e7` | `docs/historical/progressive_prompt_sequences.md` | `497c1a366c3715748e1a7192757667285f917ff2719cfd7dd77589d439c189f5` |
| `regge_wall_alpha_conjecture.md` | integrated | 14632 | `01a5ac214f63d780885cbe10743c08151862d322` | `docs/historical/regge_wall_alpha_conjecture.md` | `8e8f7b8b3fa2c8300cba6db45763e79f9d909485490b1b53e8a885eed43896c8` |
| `salvage_assessment_20260802.md` | docs | 9821 | `5931e65d24dac898b2680b94b6edb253ba20670f` | `docs/historical/salvage_assessment_20260802.md` | `203b8055813b882221d1daca3aa97fdb47f46167d95af91d09141d53e9f6121d` |
| `scaling_limits_on_l1_causal_lattice.md` | integrated | 21246 | `9df4c0c301ba7bac7978f44d2c904da4983c304b` | `docs/historical/scaling_limits_on_l1_causal_lattice.md` | `38ca0ee2540c12ac230e5bd16541d0cc68f116580be4253e40ee1337e93ada31` |
| `spectral_sequences_growth_filtration.md` | integrated | 15689 | `96d5695dfdee5fce93d465d05511bbfd33d34d7e` | `docs/historical/spectral_sequences_growth_filtration.md` | `21d93d895ef4c83f781b819e52ab2568d69caaec05a55e51873ee45b0487a1ba` |

## Category B — PO-035 copied, but folder-only: do not delete individually (7)

Byte-identical archival copies verified, and R01–R04 are integrated
at `REQUIRES_CORRECTION` (paper §12.2, ledger §10) — but these files
are the license/provenance/manuscript of a package whose code
(category E) is unported and unreplaced. Delete only with the whole
`090_zero_container_relational_spacetime_and_witness_holonomy/`
folder, after a separate decision on that code and on deposit
custody (stale `SHA256SUMS` above). In particular do not delete
`LICENSE`/`README.md` while the code remains.

| Original (folder-only) | Class | Bytes | Blob SHA-1 | Retained archival copy | SHA-256 of copy |
|---|---|---:|---|---|---|

| `090_zero_container_relational_spacetime_and_witness_holonomy/LICENSE` | docs | 729 | `c0b880d341f2ad7df6deef5026ad2ab42f047535` | `docs/historical/090_po035/LICENSE` | `86179b1aeeb7a6c99e9f7fd62730d83fa33269b42d862944decd3181301dee8c` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/README.md` | docs | 3583 | `425c437604865fb6442baf14d6d67529bea5664f` | `docs/historical/090_po035/README.md` | `f91579d8a30c375f324156485d8547cfa891c24a9d1c97f4d22eb64f8a596ae3` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/SHA256SUMS` | docs | 1729 | `042c2e1845ae426a491be2be514961f7b1160a15` | `docs/historical/090_po035/SHA256SUMS` | `14bc79d96f15219638c9395541f14ad0d3976a81228f6da6d3eb3dd903f06331` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/claim_ledger.md` | integrated | 4537 | `85415be04554e409a71cf002fecf01a773ee114e` | `docs/historical/090_po035/claim_ledger.md` | `c798ea228b2f9f30b134a484a966bbe0e4523cfe25b16db3500caea14be20b3a` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/claim_ledger.yaml` | integrated | 12042 | `b5d328b00821bf7e8f72708700989938d0d2d6f0` | `docs/historical/090_po035/claim_ledger.yaml` | `8cce965516868f2bccb71af05ea38bf9c0e983b7672797d61b3faa16a99f2af2` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/release_identity.json` | docs | 259 | `105c680746704057f6d635a49fc32b3dabef7c39` | `docs/historical/090_po035/release_identity.json` | `9d056472a46004fabfb071521c54db81fbad80d82db7068bb8bfe798088c4f31` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/zero_container_relational_spacetime_and_witness_holonomy.md` | integrated | 26509 | `3001db3bb17d3e939b6853db9934a5eb08edc073` | `docs/historical/090_po035/zero_container_relational_spacetime_and_witness_holonomy.md` | `bda9448a7d07371dd32e7615bfbc548fd8521d6ad8af9ec4eb0fa5428813fd4c` |

## Category C — pre-existing Lean forwarding shims: rewire first, then delete (6)

Unique contribution: none beyond forwarding to the canonical
`GR002.*` owner; replacement coverage is that owner, but only after
importers (including lakefile defaultTargets/libs and any external
importers) are rewired. Not done here; deleting before rewiring
breaks imports. Bytes absent locally — hashes crosswalk-supplied.

| Original (rewire-then-delete) | Bytes | Blob SHA-1 |
|---|---:|---|

| `lean4/HodgeDiracSUSY.lean` | 28 | `4560ca6b23d9392424e741e3743a2855d8d60879` |
| `lean4/HodgeSplitC3.lean` | 26 | `a77f5423a5a6c9fd33c0ae28c2236a51b3f06090` |
| `lean4/LinearEnergy.lean` | 26 | `1add5b42721e2e78ae8adf2144e562b9a0d4e91a` |
| `lean4/PonzanoRegge6j.lean` | 28 | `db470a4db8dad04aa19ae43854241e32cb2d73bf` |
| `lean4/ReggeDeficit.lean` | 26 | `74b219125fe14bf4f8f9533d6634e47f96720a17` |
| `lean4/TopDimensionVanishing.lean` | 35 | `677adf3ff9c70ccb4879e473f039acd559356cd3` |

## Category D — derived index: delete or regenerate (1)

| Original | Bytes | Blob SHA-1 | Note |
|---|---:|---|---|
| `llm.txt` | 29914 | `e60a9b611e1aa973da91307f0f9bdf736aeeb0ba` | Derived machine index, unported; regenerate from integrated paper/ledger or delete; never hand-maintain as authority. Bytes absent locally. |

## Category E — PO-035 unported unique evidence: retain (11)

Float code/tests/scripts/config with no replacement coverage; the
exact finite mechanisms (paper §12.4, ledger §11) are beside them,
not replacements, and do not discharge R01–R04. Retain until a
separate code/custody decision; these are the 11 absent-from-archive
rows named in the custody fence. Bytes absent locally.

| Original (retain) | Bytes | Blob SHA-1 |
|---|---:|---|

| `090_zero_container_relational_spacetime_and_witness_holonomy/code/continuum_lorentz_causality.py` | 45091 | `51b46d5c61a8b13d7149ca723fdf144de7468b85` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/code/regge_relational_obstruction.py` | 45251 | `f60a408243aa86ab1098d96854cafb076f42824e` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_adversarial_continuum_causality.py` | 19216 | `9e0e1cebe3674d7d114af4ca5afded03d8427dd8` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_adversarial_regge_relational_obstruction.py` | 29933 | `6532e106d85191039909c37dd6ec236a52041586` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_continuum_lorentz_causality.py` | 23765 | `e33a2584796872ca30f72dd3ab1d45d381480c02` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/code/tests/test_regge_relational_obstruction.py` | 18934 | `e3112f2137fb21f3f513a63b7159ea1f053fff53` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/pyproject.toml` | 845 | `1997e2765c20f4db0e79a6e4abf565bc8dbe82a9` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/scripts/build_release_zip.py` | 4192 | `88a3bfae4bdb3057a474851c6ee67b4559c9bed4` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/scripts/regen_sha256sums.py` | 2394 | `70d4a1725f9d345abaf35732f02992c48e115c44` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/scripts/release_custody.py` | 4318 | `575d9408a22f56c896eedf40cb72247e76667854` |
| `090_zero_container_relational_spacetime_and_witness_holonomy/verify_deposit.py` | 2961 | `59153980edcd4503caf89a40c89594cf0bb78136` |

## Category F — retain in place: unique / canonical / not replaced (185)

No deletion proposed. Includes the canonical `paper.md` and
`paper_claim_ledger.md` (integrated, extended), `lean4/lakefile.toml`
(GR090 registration only), `docs/null_cone_*.md` (already in `docs/`),
base `README.md`/`.gitignore`, and the unported Python/Lean estates
whose per-module exactness and duplicate-owner census remain
separate work. Exact per-file rows are the crosswalk's; counts by
tree: `(root)` 4, `code/python/` 127, `docs/` 3, `lean4/` 51 (total 185).

## Totals

225 = A 15 (copied historical, link-check then delete) + B 7
(PO-035 copied, folder-only) + C 6 (shims, rewire first) + D 1
(derived index) + E 11 (PO-035 unique, retain) + F 185
(retain in place). Proposed deletions requiring approval, in safety
order: A, then D, then C after rewiring, then B+E only as a whole
folder after the code/custody decision. Nothing in this manifest
authorizes any of them.

