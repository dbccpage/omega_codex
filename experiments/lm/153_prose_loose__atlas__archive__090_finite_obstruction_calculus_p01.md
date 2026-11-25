# prose bundle for loose/atlas/archive/090_finite_obstruction_calculus

Part 1. Unique sources: 10.

## `atlas/archive/090_finite_obstruction_calculus/genesis_seed_audit.md`

- original: `atlas/archive/090_finite_obstruction_calculus/genesis_seed_audit.md`
- sha256: `a6acf742f331ce5cb0ab26ebb74eb57145cc7aa1c1e82e6ebfc5262fbcd0697d`
- words: 124

```markdown
# DER-20. Genesis seed audit custody

The 76-file Genesis seed audit under DER-20 matches the first published Omega
Codex record at `1864f8671706b0aa82db2dff8feeec29d440c2fc`. The Rust verifier
checks the publication inventory, archive file set and hashes, and both
archived SHA-256 manifests. It also checks the 25 recorded prompt and answer
associations, the nine separate conversation histories, and the audit and
source-chat coverage. The replay uses archived files without contacting a
model provider.

The claim concerns record custody and the specified finite checks. The
experiment's individual judgments remain in the audit. The first publication
is the provenance anchor for Omega Codex. Earlier provenance relies on the
historical migration record, and the custody claim has no Lean theorem.

[DAG entry](../../dag/derivation_dag.json) ·
[DER-20 derivation and checks](../../dag/derivations/01_pregenesis/der_20_evidence_seed_audit_baseline.md) ·
[Archived audit](../../dag/derivations/01_pregenesis/der_20_seed_audit/seed_audit_2026-11-01/audit.md)

```

## `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/verification_results.json`

- original: `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/verification_results.json`
- sha256: `53ddfc9175950cb112ed6d462fe88ea0bcc5dc455de91d7ca0799431a5361ba7`
- words: 2667

```json
{
  "review_date": "2026-10-16",
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52",
  "publication_status": "PREPARED_REVISION_NOT_UPLOADED",
  "external_deposit_performed": false,
  "cold_archive_replay": {
    "paper": "009_conditional_density_lift_and_dual_witness_xi_functional",
    "verification_exit": 0,
    "tests_exit": 0,
    "verification_output": "OK: complete archive, sidecar and member bytes verified.\nOK: Manifest and two-way sweep checks passed.\nOK: Lean proofs and axiom census verified.\n\nVerification PASSED.\n",
    "test_output": ".............                                                            [100%]\n13 passed in 0.15s\n\n........                                                                 [100%]\n8 passed in 1.07s\n\n.......                                                                  [100%]\n7 passed in 0.16s\n\n.....                                                                    [100%]\n5 passed in 9.57s\n",
    "archive_sha256": "4d3d7c2e5dfc0814afae0d4fb5e255e1e9adf8284f53e4ab8451750b65b144c3"
  },
  "isolated_distribution_install": {
    "paper": "009_conditional_density_lift_and_dual_witness_xi_functional",
    "install_exit": 0,
    "install_output": "Using CPython 3.13.11 interpreter at: <checkout>\\.venv\\Scripts\\python.exe\nResolved 1 package in 10ms\n   Building paper-009-density-lift @ file:///<checkout>/papers/009_conditional_density_lift_and_dual_witness_xi_functional\nWARN Skipping file for setuptools: setuptools-0.6b1-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6b1-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6b2-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6b2-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6b3-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6b3-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6b4-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6b4-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c1-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c1-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c10-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c10-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c10-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c10-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c10-py2.6.egg\nWARN Skipping file for setuptools: setuptools-0.6c10.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c10.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c10.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c10.win32-py2.6.exe\nWARN Skipping file for setuptools: setuptools-0.6c11-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c11-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c11-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c11-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c11-py2.6.egg\nWARN Skipping file for setuptools: setuptools-0.6c11-py2.7.egg\nWARN Skipping file for setuptools: setuptools-0.6c11.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c11.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c11.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c11.win32-py2.6.exe\nWARN Skipping file for setuptools: setuptools-0.6c11.win32-py2.7.exe\nWARN Skipping file for setuptools: setuptools-0.6c2-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c2-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c3-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c3-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c3-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c4-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c4-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c4-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c4-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c4.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c4.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c4.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c5-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c5-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c5-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c5-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c5.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c5.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c5.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c6-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c6-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c6-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c6-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c6.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c6.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c6.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c7-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c7-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c7-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c7-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c7.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c7.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c7.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c8-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c8-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c8-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c8-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c8.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c8.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c8.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c9-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c9-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c9-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c9-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c9-py2.6.egg\nWARN Skipping file for setuptools: setuptools-0.6c9.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c9.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c9.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-18.3.1-py3.4.egg\n      Built paper-009-density-lift @ file:///<checkout>/papers/009_conditional_density_lift_and_dual_witness_xi_functional\nPrepared 1 package in 2.11s\nInstalled 1 package in 6ms\n + paper-009-density-lift==2.0.4 (from file:///<checkout>/papers/009_conditional_density_lift_and_dual_witness_xi_functional)\n",
    "import_exit": 0,
    "import_output": "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\installed-009\\mod_conditional_density_lift_core.py\n"
  },
  "python_version": "3.13.11",
  "python_tests_passed": 33,
  "lean_toolchain": "leanprover/lean4:v4.33.1",
  "lean_declarations_audited": 43,
  "render": {
    "source": "density_lift.md",
    "tex": "density_lift.tex",
    "pdf": "density_lift.pdf",
    "sha256": {
      "density_lift.md": "a7752a7065ac3d9153117b95d2498ebabdbfc5254a8e19f7045862b89cc59ea8",
      "density_lift.tex": "8514bf897193547eae70ca96bd9a12607d814cc0742150c63bdc59c303963d1c",
      "density_lift.pdf": "151bbd6befa81a152384be3a796675ad8f5c8c4e8ed39d6b1062eab1bb20fedd",
      "scripts/build_pdf.py": "07789f9bbce7b3cbff123470b957318d638bdd8e58a7c7aa14c774502c771274",
      "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
    },
    "pages": 3,
    "missing_glyphs": 0,
    "overfull_hbox_gt_10pt": 0,
    "pandoc": "pandoc 3.7.0.2",
    "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
    "passes": 3,
    "formal_replay": "NOT_PERFORMED"
  },
  "visual_review": {
    "all_pages_inspected": true,
    "pages": 3,
    "finding": "No clipped mathematics, missing text or stranded references observed."
  },
  "lint": {
    "markdown_files_across_four_packages": 28,
    "markdown_exit": 0,
    "python_files_across_four_packages": 48,
    "ruff_rule_selection": "E9,F63,F7,F82",
    "ruff_exit": 0
  },
  "broader_republication_checklist": {
    "catalog_version": "omega.paper-republication-checklist.v1",
    "catalog_origin": "new enumeration derived from canonical A-I obligations",
    "snapshot_sha256": "89585b7d9d4cc204e153ffc81c9d68edfd31fefd05ea73c1db6b87ee800a6508",
    "files": [
      {
        "path": "LICENSE",
        "bytes": 18656,
        "sha256": "9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94"
      },
      {
        "path": "LICENSE-CODE",
        "bytes": 1074,
        "sha256": "871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea"
      },
      {
        "path": "LICENSE-TOOLS",
        "bytes": 11357,
        "sha256": "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"
      },
      {
        "path": "MANIFEST.sha256",
        "bytes": 3295,
        "sha256": "b295784eb4e50c978b1902907b1c115f91be1cecc101f045efa7b1e526795bfe"
      },
      {
        "path": "README.md",
        "bytes": 1965,
        "sha256": "75648fcf62e65c776e1fb44aaf5111ac62076da72bffab7d53e454fac3ab4271"
      },
      {
        "path": "SHA256SUMS",
        "bytes": 3377,
        "sha256": "ea88d6d6ebfa9b940f2f7542d75524c157a35958b88b79c84ee0d4b43494c8ff"
      },
      {
        "path": "code/deposit_paths.py",
        "bytes": 4124,
        "sha256": "c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892"
      },
      {
        "path": "code/mod_conditional_density_lift_core.py",
        "bytes": 19706,
        "sha256": "fb5a4e8f80f2d7d1c3eeb3ca3fa90bda36f4897d6dd18918c2e326c2d1cb8fc0"
      },
      {
        "path": "code/tests/__init__.py",
        "bytes": 0,
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      {
        "path": "code/tests/test_conditional_density_lift.py",
        "bytes": 16413,
        "sha256": "3b2b32c3f53d9cfb3cffc65872ea056b5e3dde639fe5f420f856699d5dc8d66c"
      },
      {
        "path": "code/tests/test_lp_solver_integration.py",
        "bytes": 20111,
        "sha256": "93ff652622cc99cf697c3f3e19a0aa7ea490f230598e59226dee42128a66ae74"
      },
      {
        "path": "code/tests/test_publication_boundaries.py",
        "bytes": 1197,
        "sha256": "e4c2c69848e5628beadf674789d04d0060c0dbc3b200c8da9d6e225de8381034"
      },
      {
        "path": "code/tests/test_release_envelope.py",
        "bytes": 3510,
        "sha256": "f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05"
      },
      {
        "path": "density_lift.md",
        "bytes": 9573,
        "sha256": "a7752a7065ac3d9153117b95d2498ebabdbfc5254a8e19f7045862b89cc59ea8"
      },
      {
        "path": "density_lift.pdf",
        "bytes": 102652,
        "sha256": "151bbd6befa81a152384be3a796675ad8f5c8c4e8ed39d6b1062eab1bb20fedd"
      },
      {
        "path": "density_lift.tex",
        "bytes": 12112,
        "sha256": "8514bf897193547eae70ca96bd9a12607d814cc0742150c63bdc59c303963d1c"
      },
      {
        "path": "density_lift_change_log.md",
        "bytes": 574,
        "sha256": "a4ddb6d4ae853d3149358cf38a4f5566620777e985dc2d8dbc5cdb07b6bb63cf"
      },
      {
        "path": "docs/descriptions.md",
        "bytes": 2972,
        "sha256": "cfa098d457614aeb6ebfc87bf64d5686926bc1a7b191de78ab950a5e31058b2e"
      },
      {
        "path": "docs/keywords.md",
        "bytes": 116,
        "sha256": "7b00ced010061a83bdab0b724ea669b5f59ab5861db378814c46089a7f5cccfd"
      },
      {
        "path": "docs/quick_start.md",
        "bytes": 1273,
        "sha256": "75033d75bb10e3bd11ef0a4f4022394e35486896906a9ca6f5f1e490961fdcf9"
      },
      {
        "path": "docs/references.md",
        "bytes": 359,
        "sha256": "3aa820a753c6801c519f798fa0e48c75f6b8613a842990666565163cd9f3ac8b"
      },
      {
        "path": "lean4/Census.lean",
        "bytes": 1182,
        "sha256": "0316b2c9fca467171c80922bea2d560292663f089f10d67cea365b110d332e25"
      },
      {
        "path": "lean4/Xi.lean",
        "bytes": 13661,
        "sha256": "857916859b96f8198f723ea349ff576a33c14a38abfcfafed050830138a58322"
      },
      {
        "path": "lean4/axiom_binding.json",
        "bytes": 1640,
        "sha256": "7cc042638f49d1b55d6ca5f90fcc0905785b671e0bf73f1d35fa2ea61e9bb0ec"
      },
      {
        "path": "lean4/axiom_report.txt",
        "bytes": 2515,
        "sha256": "4078c04040ccb3c6ec07710c0263269ce7bf2522fe250faf204cf635a1db74f7"
      },
      {
        "path": "lean4/lake-manifest.json",
        "bytes": 156,
        "sha256": "a9d5ba2e4151f59ad0a4938c339f5adf7136048d1dd2dde21fbc2a651bbf5754"
      },
      {
        "path": "lean4/lakefile.lean",
        "bytes": 197,
        "sha256": "c38eb2fed6c11fff3a3a20c3cb75b8afa57f562f9a6d9a9f2f30750c39e5731d"
      },
      {
        "path": "lean4/lean-toolchain",
        "bytes": 25,
        "sha256": "3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71"
      },
      {
        "path": "pyproject.toml",
        "bytes": 628,
        "sha256": "1860c86faddc189d0025be87576c6102692b3801f2fd4f578934233a1576c219"
      },
      {
        "path": "release_identity.json",
        "bytes": 927,
        "sha256": "f6df6ba6163d77e1b30953f328c14828e9994e8a4acee0a5f1e9c9a40e7f546c"
      },
      {
        "path": "render_binding.json",
        "bytes": 781,
        "sha256": "f38c164dd84fb027c4ade4b220449970fe00c51c3fb05698989ab883324af443"
      },
      {
        "path": "scripts/build_pdf.py",
        "bytes": 3359,
        "sha256": "07789f9bbce7b3cbff123470b957318d638bdd8e58a7c7aa14c774502c771274"
      },
      {
        "path": "scripts/paper_code_wrap.lua",
        "bytes": 244,
        "sha256": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
      },
      {
        "path": "scripts/regen_sha256sums.py",
        "bytes": 3167,
        "sha256": "3dc2086cb1f07224d9e1d9d986179f06a35939333fdcb304753511e29cbdbd0b"
      },
      {
        "path": "tools/rebuild_release.py",
        "bytes": 14766,
        "sha256": "a74a1471a16e6b13d6310a88bd9fd19dead153e3f7d458b483f75cac7a5e79cd"
      },
      {
        "path": "tools/replay_lean_axiom_census.py",
        "bytes": 4534,
        "sha256": "d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f"
      },
      {
        "path": "tools/validate_release.py",
        "bytes": 3796,
        "sha256": "a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425"
      },
      {
        "path": "verify_deposit.py",
        "bytes": 8495,
        "sha256": "a828cde689edb027b274c7df62cdef9d1d036863b486e22789482b0935cb4355"
      },
      {
        "path": "zenodo_metadata.json",
        "bytes": 2651,
        "sha256": "d6b75f9e817161f77f130cf5ecc5d2be1a7c20b73e92359c70c8410185ec5ebb"
      }
    ],
    "checks": [
      {
        "id": "A01",
        "channel": "A",
        "method": "static",
        "requirement": "Regular files and safe relative paths",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Snapshot contains only regular files with canonical relative names; cache directories were pruned before descent."
      },
      {
        "id": "A02",
        "channel": "A",
        "method": "static",
        "requirement": "Paths fit the declared Windows depth limit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "All audited absolute paths must fit 250 characters."
      },
      {
        "id": "A03",
        "channel": "A",
        "method": "static",
        "requirement": "Canonical manuscript and release companions exist",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "Missing/empty required files: []; scoped inventory: False; legacy claim ledgers: 0; change log required."
      },
      {
        "id": "A04",
        "channel": "A",
        "method": "static",
        "requirement": "Two-way manifest file sets agree",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Compared both complete file sets with the actual snapshot."
      },
      {
        "id": "A05",
        "channel": "A",
        "method": "static",
        "requirement": "Every manifest digest matches current bytes",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Checksum mismatches or missing files: []"
      },
      {
        "id": "A06",
        "channel": "A",
        "method": "static",
        "requirement": "Checksum manifests exclude themselves and outer archives",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "No self-reference or release ZIP is checksum payload."
      },
      {
        "id": "A07",
        "channel": "A",
        "method": "static",
        "requirement": "ZIP members are unique regular files matching the payload",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No outer ZIP is present; an extracted package can still verify its payload."
      },
      {
        "id": "A08",
        "channel": "A",
        "method": "static",
        "requirement": "Declared release version and date agree across available metadata",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Compared metadata version/date with manuscript, README and available citation/project versions."
      },
      {
        "id": "B01",
        "channel": "B",
        "method": "review",
        "requirement": "Definitions, domains and hypotheses are mathematically adequate",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B02",
        "channel": "B",
        "method": "review",
        "requirement": "Proof steps establish the stated conclusions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B03",
        "channel": "B",
        "method": "review",
        "requirement": "Degenerate and adversarial mathematical cases were examined",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B04",
        "channel": "B",
        "method": "review",
        "requirement": "Evidence ceilings match all substantive claims",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B05",
        "channel": "B",
        "method": "review",
        "requirement": "Citations resolve to the claimed external works and support their use",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B06",
        "channel": "B",
        "method": "review",
        "requirement": "Limitations and open obligations remain explicit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "C01",
        "channel": "C",
        "method": "static",
        "requirement": "Deposited PDF parses and contains pages",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "PyMuPDF is unavailable; PDF parsing/text comparison was not run."
      },
      {
        "id": "C02",
        "channel": "C",
        "method": "static",
        "requirement": "PDF text includes the declared title, version and date",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "PyMuPDF is unavailable; PDF parsing/text comparison was not run."
      },
      {
        "id": "C03",
        "channel": "C",
        "method": "static",
        "requirement": "TeX source exists and avoids a generated maketitle block",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "TeX presence, title-command, missing-glyph log, and Markdown MD004/MD034 checks passed."
      },
      {
        "id": "C04",
        "channel": "C",
        "method": "execution",
        "requirement": "Current source regenerates the deposited publication content",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "C05",
        "channel": "C",
        "method": "review",
        "requirement": "Every PDF page was visually inspected",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D01",
        "channel": "D",
        "method": "static",
        "requirement": "Claim ledger has nonempty unique identifiers",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "0 ledger identifiers; checked nonempty uniqueness."
      },
      {
        "id": "D02",
        "channel": "D",
        "method": "review",
        "requirement": "Material claims and evidence map in both directions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D03",
        "channel": "D",
        "method": "static",
        "requirement": "Explicit pytest references resolve to local functions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "Unresolved pytest references: []; inspected 0 references."
      },
      {
        "id": "D04",
        "channel": "D",
        "method": "review",
        "requirement": "Formal statements match prose and ledger scope",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D05",
        "channel": "D",
        "method": "execution",
        "requirement": "Advertised numerical metrics match actual collection and results",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E01",
        "channel": "E",
        "method": "static",
        "requirement": "Python tests use the package code/tests location",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "4 named test files under code/tests; no execution inferred."
      },
      {
        "id": "E02",
        "channel": "E",
        "method": "execution",
        "requirement": "Named tests pass within bounded subprocess runs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E03",
        "channel": "E",
        "method": "execution",
        "requirement": "Runtime line and branch coverage meet the declared threshold",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E04",
        "channel": "E",
        "method": "execution",
        "requirement": "Exact arithmetic and malformed inputs pass adversarial checks",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E05",
        "channel": "E",
        "method": "execution",
        "requirement": "Certificate and verifier tamper attacks fail for intended reasons",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E06",
        "channel": "E",
        "method": "execution",
        "requirement": "Declared lint and type gates pass",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E07",
        "channel": "E",
        "method": "static",
        "requirement": "Pytest sources do not directly import notebook execution clients",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Direct notebook-client imports in test sources: []; dynamic imports require review."
      },
      {
        "id": "E08",
        "channel": "E",
        "method": "execution",
        "requirement": "Documented installation and imports work in isolation",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "F01",
        "channel": "F",
        "method": "static",
        "requirement": "Notebook JSON has supported cell structure",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F02",
        "channel": "F",
        "method": "static",
        "requirement": "Stored code cells have execution counts and no error outputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F03",
        "channel": "F",
        "method": "execution",
        "requirement": "Fresh replay matches deposited notebook outputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F04",
        "channel": "F",
        "method": "static",
        "requirement": "Notebook code has no machine-specific absolute user paths",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F05",
        "channel": "F",
        "method": "execution",
        "requirement": "Notebooks execute independently with the declared interpreter",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "G01",
        "channel": "G",
        "method": "static",
        "requirement": "Claimed Lean project has one local top-level Lake configuration",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Local Lake configurations: ['lean4/lakefile.lean']"
      },
      {
        "id": "G02",
        "channel": "G",
        "method": "static",
        "requirement": "Lean toolchain is pinned to a version or commit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Pinned toolchain: 'leanprover/lean4:v4.33.1'"
      },
      {
        "id": "G03",
        "channel": "G",
        "method": "static",
        "requirement": "Lean source scan finds no unresolved proof escape hatches",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Potential proof escape hatches: []; lexical scan is not a kernel check."
      },
      {
        "id": "G04",
        "channel": "G",
        "method": "execution",
        "requirement": "The pinned Lean project actually builds",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "G05",
        "channel": "G",
        "method": "static",
        "requirement": "A nonempty axiom report excludes platform target triples",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Checked report presence and absence of target triples; actual build/census provenance remains a separate obligation."
      },
      {
        "id": "G06",
        "channel": "G",
        "method": "review",
        "requirement": "Actual theorem census and imported axioms match supported claims",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H01",
        "channel": "H",
        "method": "static",
        "requirement": "README supplies local verification instructions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "README contains a local verification command; execution and completeness require replay."
      },
      {
        "id": "H02",
        "channel": "H",
        "method": "review",
        "requirement": "Command evidence is current and bound to exact reviewed inputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H03",
        "channel": "H",
        "method": "execution",
        "requirement": "Clean archive extraction reproduces the claimed workflow",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H04",
        "channel": "H",
        "method": "static",
        "requirement": "Release bytes remain unchanged throughout this audit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Recomputed complete snapshot after inspection; compared path/size/digest identity."
      },
      {
        "id": "H05",
        "channel": "H",
        "method": "static",
        "requirement": "Payload excludes empty placeholders and internal review dossiers",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Internal dossier/placeholder/forbidden envelope paths: []"
      },
      {
        "id": "I01",
        "channel": "I",
        "method": "static",
        "requirement": "Publication metadata has the required identity fields",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Required identity fields and named creators exist; external record identity is not inferred."
      },
      {
        "id": "I02",
        "channel": "I",
        "method": "static",
        "requirement": "License artifacts exist for the declared distribution",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "License artifacts exist; no legal or external authorization judgment is inferred."
      },
      {
        "id": "I03",
        "channel": "I",
        "method": "review",
        "requirement": "Actual DOI and version/concept relationships are established",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "I04",
        "channel": "I",
        "method": "authorization",
        "requirement": "Explicit author publication authorization is present",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent authorization evidence; file presence or a claimed PASS is insufficient."
      }
    ],
    "counts": {
      "PASS": 18,
      "FAIL": 3,
      "NOT_APPLICABLE": 6,
      "NOT_VERIFIED": 25
    },
    "recorded_evidence": [],
    "errors": [],
    "status": "BLOCKED",
    "verdict": "NOT READY FOR ZENODO REPUBLICATION",
    "authority_effect": "None",
    "limitations": [
      "Static PASS establishes only its named predicate.",
      "Imported reports and PASS fields are provenance, never independently verified execution or proof.",
      "Semantic, execution and authorization obligations need separate independent assessment."
    ]
  },
  "semantic_review_limit": "Prose derivations reviewed by the preparing agent; no independent human referee or author sign-off is represented."
}

```

## `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/final_verification.txt`

- original: `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/final_verification.txt`
- sha256: `af1d47619df58fac59539197eeff2af750edb7af2c6dea2b08ff6d1738dd65fb`
- words: 17

```text
OK: complete archive, sidecar and member bytes verified.
OK: Manifest and two-way sweep checks passed.

Verification PASSED.


```

## `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_rebuild.txt`

- original: `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_rebuild.txt`
- sha256: `dddcdc9240e3492a18a990355a95f0fb544ffb472a512403bbd82dbfe8c2f000`
- words: 7
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_repeat_build.txt`

```text
OK 009_conditional_density_lift_and_dual_witness_xi_functional: manifests and deterministic ZIP agree


```

## `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_tests.txt`

- original: `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_tests.txt`
- sha256: `0ca15683674ea1349a4ebf9392703f6034b4f8496f8dba28dbe7dae978783f9f`
- words: 70

```text
.....................................                                    [100%]
37 passed in 4.25s

C:\Users\a343o\AppData\Local\Packages\PythonSoftwareFoundation.Python.3.12_qbz5n2kfra8p0\LocalCache\local-packages\Python312\site-packages\pytest_asyncio\plugin.py:247: PytestDeprecationWarning: The configuration option "asyncio_default_fixture_loop_scope" is unset.
The event loop scope for asynchronous fixtures will default to the fixture caching scope. Future versions of pytest-asyncio will default the loop scope for asynchronous fixtures to function scope. Set the default fixture loop scope explicitly in order to avoid unexpected behavior in the future. Valid fixture loop scopes are: "function", "class", "module", "package", "session"

  warnings.warn(PytestDeprecationWarning(_DEFAULT_FIXTURE_LOOP_SCOPE_UNSET))

```

## `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_verification.txt`

- original: `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_verification.txt`
- sha256: `12da6b7c42d54aeec5eec7462982745fbca752e87ee8741d2df4d870dbb8ccab`
- words: 24

```text
OK: complete archive, sidecar and member bytes verified.
OK: Manifest and two-way sweep checks passed.
OK: Lean proofs and axiom census verified.

Verification PASSED.


```

## `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/unchanged_lean_sources.json`

- original: `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/unchanged_lean_sources.json`
- sha256: `73f75afe3764fe160d6d5971e645ca54981bb1e6faf265a7bbd96d21b6a35abd`
- words: 16

```json
{
  "lean4/axiom_binding.json": "e41e44a84fb1591581e28d37f3c35fff650e322d3c34babdaf8a8225e89af9d0",
  "lean4/axiom_report.txt": "1c2f51ba6aa88fe61f875f8d198cced43cfe42486664622187b6e31e439bd328",
  "lean4/Census.lean": "0316b2c9fca467171c80922bea2d560292663f089f10d67cea365b110d332e25",
  "lean4/lake-manifest.json": "a9d5ba2e4151f59ad0a4938c339f5adf7136048d1dd2dde21fbc2a651bbf5754",
  "lean4/lakefile.lean": "c38eb2fed6c11fff3a3a20c3cb75b8afa57f562f9a6d9a9f2f30750c39e5731d",
  "lean4/lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
  "lean4/Xi.lean": "857916859b96f8198f723ea349ff576a33c14a38abfcfafed050830138a58322"
}

```

## `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/verification.json`

- original: `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/verification.json`
- sha256: `f0a3f395d48fbbd638a89eb1d3bd58794ea1aa3eff4fd0b873f409dfa285cd19`
- words: 102

```json
{
  "doi": "10.5281/zenodo.23604860",
  "concept_doi": "10.5281/zenodo.20192296",
  "version": "2.0.5",
  "date": "2026-10-23",
  "archive": "density_lift.zip",
  "archive_sha256": "aa2537fb710074813f13a8df134a3811da2fe626cbe6478aafe2a0efaef5f955",
  "archive_bytes": 183032,
  "pdf_sha256": "02ecd39b21a417ec1c6c07d65638fb27276b64b354c33206bddf669617ea0787",
  "published_bytes_preserved": true,
  "local_refresh_uploaded": false,
  "staging_lean_cache_absent_initially": true,
  "lean_source_hashes_unchanged": true,
  "staged_rebuild_repeat_identical": true,
  "checks": {
    "staged_rebuild": {
      "return_code": 0,
      "command": [
        "tools/rebuild_release.py"
      ],
      "log_sha256": "bdefd75d6aa6fe42429e5c28f03d202244d1bf00c310020a5d8a23933422cbd0"
    },
    "staged_verification": {
      "return_code": 0,
      "command": [
        "verify_deposit.py",
        "--lean",
        "--require-archive"
      ],
      "log_sha256": "642d6cfa6b68c908fafe627f845524a0bab3452b28c2fa20cc2d5b652b4a4d4c"
    },
    "staged_tests": {
      "return_code": 0,
      "command": [
        "-m",
        "pytest",
        "code/tests",
        "-q",
        "-p",
        "no:cacheprovider",
        "--runxfail",
        "--basetemp",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\21\\01a15f49-0b77-7152-8513-136fd3bd1071\\density_doi_23604860\\pytest_tmp"
      ],
      "log_sha256": "eaf238949826be9446583cb6f48c3c0c225a52a83289449c1a6f3f7b3e09e208"
    },
    "final_verification": {
      "return_code": 0,
      "command": [
        "verify_deposit.py",
        "--require-archive"
      ],
      "log_sha256": "5764693b4b45df41f157c0391b8b6e105a899758ae1513aab6b9ebef6a51be73"
    },
    "staged_repeat_build": {
      "return_code": 0,
      "command": [
        "tools/rebuild_release.py"
      ],
      "log_sha256": "bdefd75d6aa6fe42429e5c28f03d202244d1bf00c310020a5d8a23933422cbd0"
    }
  },
  "pytest_summary": "37 passed in 4.25s"
}

```

## `atlas/archive/090_finite_obstruction_calculus/090_lggr_quantum_observer_presheaf/claim_ledger.md`

- original: `atlas/archive/090_finite_obstruction_calculus/090_lggr_quantum_observer_presheaf/claim_ledger.md`
- sha256: `da99779add73314574622d0db46ea4dfbc9b66c4938caf29ab98590033592ab4`
- words: 2951

```markdown
# FOC-035 claim ledger

**AuthorityEffect:** None.

Statuses: **computed** (a named test computed the instances listed), **proved**
(a written proof in the note, no machine check), **cited** (an earlier text is
relied on by name and was not re-run here), **by construction** (a policy
invariant that holds by definition), **refuted** (a witness is named),
**proposed** (a name offered, not registered), **Lean-checked** (elaborated in `lean4/quantum_mechanics/LggrFiniteResults.lean`, Lean 4.34.0, axioms `propext` and `Quot.sound` only; the Lean statement is narrower than the row text, as each row says). The Rust kernel is not connected to the Lean file: the Lean file proves the finite statements on its own model, and the Rust tests compute instances.

Re-check column: how the row stands against its sources on `main` at `ae38eaa89`.

| ID | Statement | Status | Evidence | Re-check | Falsifier |
| --- | --- | --- | --- | --- | --- |
| L035-A1 | The mission's 5-tuple $(K,\mathrm{Adm},\|\cdot\|,\mathrm{Term},\mathcal L)$ is a projection of `WDP-CH10-D01`..`D04` and the chapter-15 grade; the monograph defines no 5-tuple of its own. | cited | note §1.1 | `grep -n "5-tuple" witnessed_difference_programme.md` returns nothing; D01–D04 found at the chapter-10 definitions | a monograph line defining the 5-tuple directly |
| L035-A2 | Lemma A2 (conditional underdetermination): for each of $K$, $\mathrm{Adm}$, $\|\cdot\|$, $\mathrm{Term}$, two admissible completions agreeing elsewhere give different receipts for one claim; so no evaluation with that component undeclared meets the agreement requirement (receipt independent of the completion). It does not say that no function exists. The layer has no row: Definition A1 fixes it. | computed ($K$ row, both receipts; $\mathrm{Adm}$ row, first receipt) + proved ($\mathrm{Adm}$ second receipt) + derived by hand ($\|\cdot\|$, $\mathrm{Term}$ rows from the computed $\Delta=2$) | `pr_box_is_strongly_contextual_with_zero_noncontextual_fraction` ($\Delta=2$); `vorobev_product_formula_glues_acyclic_covers_and_refuses_cycles` ($\Delta=0$ on the acyclic sub-cover); note §1.3 table, column "How established" | the reviewed draft claimed nonexistence of every function and carried a layer row whose second completion was not an observer; both withdrawn (N6) | a component whose every admissible completion yields the same receipt on every claim |
| L035-A3 | Policy A2′ [POLICY INVARIANT — by construction]: `evaluate_l1_claim` refuses an undeclared, empty or whitespace component with `UndeclaredObserverComponent(name)` and an unsupported declaration with `UnsupportedObserverComponent { component, declared }` before any arithmetic; a full supported tuple yields a receipt with `authority_effect == "None"`, the terminal token `TERMINAL_RULE_L1` names, and the typed `L1EvaluationProfile`. | computed + by construction | `an_undeclared_observer_component_is_refused_before_any_arithmetic` (five drops); `pr1080_blank_observer_fields_are_refused` (five components, three blanks each); `pr1080_receipt_does_not_accept_an_unsupported_observer_profile`; `evaluation_receipts_carry_the_terminal_token_and_no_authority` | `ObserverDraft::declare` has no default branch; `Some("")` and whitespace were accepted at the reviewed head (N5) | a receipt with another authority string, a default component, or a receipt computed under a declared norm, terminal or layer the evaluator does not implement |
| L035-A4 | An observer declaration is bound to the one profile the evaluator implements: the kernel must equal `Scenario::kernel_label()` (cover and arities of the model under evaluation), the other four must equal `ADMISSIBILITY_NONCONTEXTUAL`, `NORM_L1`, `TERMINAL_RULE_L1`, `LAYER_DIAGNOSTIC`; the receipt carries the bound `L1EvaluationProfile`. | computed | `pr1080_receipt_does_not_accept_an_unsupported_observer_profile` (norm "L2 rather than L1", terminal "always OpenObstruction", layer "authoritative", a bare kernel phrase, a kernel label of another scenario, another admissibility: each refused naming its component) | at the reviewed head the five strings were free text copied into the receipt (N5) | a declaration naming another norm, terminal, layer, admissibility or carrier that yields a receipt |
| L035-B1 | Marginalisation is a functor $\mathbf{Ctx}^{op}\to\mathbf{ProbVect}$ (identity and composition). | proved + computed + Lean-checked for pushforward of finitely supported ℕ-weighted measures (`push_id`, `push_comp`, `mass_push`, `weightAt_push`); not for rational weights or for the Rust types | note Lemma B2; `restriction_is_a_functor_and_the_pr_box_is_a_presheaf` | — | a chain $W\subseteq V\subseteq C$ with $\rho^C_W\ne\rho^V_W\rho^C_V$ |
| L035-B2 | Global section in $\mathbf{ProbVect}$ $\iff$ $e\in\mathrm{conv}(A)$ $\iff$ $\mathrm{NCF}(e)=1$ (LHV). | proved + computed | note Prop. B3(1); noisy PR at $\lambda=1/2$: NCF $1$, $\Delta=0$, $\lvert G\rvert=16$ | Abramsky–Brandenburger, cited, unverified against publisher records | a model with NCF $1$ and no distribution-valued section |
| L035-B3 | No-signalling $\iff$ a signed global section exists. | cited + computed | note Prop. B3(2); PR box: signed section with a negative entry found | Abramsky–Brandenburger, cited | a no-signalling model with no signed section |
| L035-B4 | Strongly contextual ($G(e)=\varnothing$) $\iff$ $\mathrm{NCF}(e)=0$. | proved + computed | note Prop. B3(3); PR box NCF $0$, $\lvert G\rvert=0$ | — | a model with empty global support and positive NCF |
| L035-B5 | $\mathrm{NCF}$ of the noisy PR box at $\lambda\in\{1/4,1/2\}$ is $2\lambda$; receipts replay; a tampered fraction, functional or witness is rejected. | computed | `noisy_pr_box_has_exact_noncontextual_fraction_two_lambda`; `tampered_receipts_are_rejected_by_replay` | on the tested points only; the closed form $2\lambda$ for all $\lambda\le 1/2$ is not claimed | a tampered receipt that replays |
| L035-B6 | Over the maximal cover, every matching family of the admissible assignment presheaf glues; `classify_cover` never reports `NoGlobalExtension` there; strong contextuality appears as zero families. | proved + computed | note Prop. B4(1); `maximal_cover_descent_never_reports_no_global_extension` (PR box $0$ families; noisy PR $\lambda=1/2$: $16$, all `Unique`) | `DescentOutcome` variants read from `finite_report_descent.rs` | a maximal-cover family with outcome `NoGlobalExtension` |
| L035-B7 | On an arc cover omitting a context, a noncontextual model (NCF $1$) can report `NoGlobalExtension`. | computed | `a_noncontextual_model_can_still_fail_descent_on_an_arc_cover` ($4$ families, $2$ `NoGlobalExtension`, $2$ `Unique`) | the witness is the mixture $\tfrac12(\delta_{(0,0,0,0)}+\delta_{(1,0,0,1)})$ on arcs $\{a,a',b\},\{a',b,b'\}$ | — (an existence claim with a witness) |
| L035-B8 | `NoGlobalExtension` alone is not evidence of contextuality; strong contextuality is $S(M)=\varnothing$, reported as NCF $0$ with a Bell functional. | proved | note §2.3 Consequence; rows B6, B7 | — | a cover-independent reading of `NoGlobalExtension` that is sound |
| L035-B9 | $\delta_1\delta_0=0$; $\delta_0 e=0\iff e$ no-signalling; $\Phi_1$ on 1-cochains is gauge invariant; the whole declared cochain is shape-checked before any incidence is read. | proved + computed | note Prop. B5; `cech_coboundary_squares_to_zero_and_signalling_is_detected`; `cech_quotient_defect_detects_a_cocycle_outside_the_coboundaries` (unit edge cochain on the Bell 4-cycle: $\Phi_1=2$; coboundaries: $0$); `delta1_of_delta0_vanishes_on_a_nerve_with_a_triple_and_detects_a_non_cocycle` (cover $\{\{0,1\},\{0,2\},\{0,3\}\}$, one nerve triple: $\delta_1\delta_0\alpha=0$, $\delta_1\beta\ne0$); `pr1080_disconnected_cochain_shape_is_still_checked` (two empty vectors over disjoint singletons, an extraneous key, a missing pair, a short vector: each `Shape`) | $\Phi_1$ computed through `omega_solvers::certified_phi1`; on the Bell nerve $\delta_1\delta_0=0$ is vacuous (no triple), which the reviewed head's only test used (N7) | a coboundary with nonzero $\delta_1$ on a nerve with a triple; a malformed cochain accepted |
| L035-B10 | The 0-cocycle test $\delta_0 e=0$ does not separate contextual from noncontextual no-signalling models: every no-signalling model passes it. In the unaugmented complex $\check H^0=\ker\delta_0$, so distinct models are distinct classes; what the class lacks is an invariant separating $\mathrm{conv}(A)$, a positivity constraint. | proved | note §2.4; row B9 | the reviewed draft said the class "carries no information about probabilistic contextuality", which overstated the test's blindness into a statement about the class; narrowed | a no-signalling model with $\delta_0 e\ne 0$; a linear invariant of $\ker\delta_0$ separating $\mathrm{conv}(A)$ |
| L035-B11 | Parity $n$-cycles: nerve is the $n$-cycle, $[t]=h\in\check H^1(N;\mathbb Z_2)$; $G\ne\varnothing\iff h=0$; the arc cover has exactly two families, `NoGlobalExtension` iff $h=1$; NCF is $0$ iff $h=1$ else $1$. | proved + computed + Lean-checked for "$G\ne\varnothing\iff h=0$" with $h$ the prefix parity (`section_exists_iff_holonomy_zero`, any $n\ge1$) and for "holonomy 1 forbids a positive-mass joint measure with parity-supported marginals" (`no_joint_measure_when_holonomy_one`); the arc-cover and NCF clauses remain computed ($n=3,4,5$) | note Prop. B6; `parity_cycles_holonomy_decides_descent_and_strong_contextuality` ($n=3,4,5$, both holonomies) | — | a parity cycle where holonomy and NCF disagree |
| L035-B12 | The $\mathbb Z_2$ holonomy witness can be silent where the LP is not (false negatives on other families). | cited | note §2.4 last paragraph; Abramsky–Mansfield–Barbosa 2012, unverified against publisher records | not computed here | — |
| L035-B13 | GYO-acyclic cover $\Rightarrow$ every no-signalling model has a global section by the join-tree product formula. | proved (sketch) + computed | note Prop. B7; `vorobev_product_formula_glues_acyclic_covers_and_refuses_cycles` (three-context path glues; Bell 4-cycle refused `NotAcyclic`) | Vorob'ev 1962, cited, unverified against publisher records; the converse is not implemented | an acyclic cover and a no-signalling model with no global section |
| L035-B14 | Test 482 (`test_vorobev_acyclicity_condition_hypergraph_decomposition`) asserted a literal `True` and verified nothing. Repaired: it now runs a GYO reduction (path cover acyclic, triangle cover not), glues two consistent rational tables on the path by the product formula and checks both marginals exactly, and exhausts the eight assignments of the triangle parity cover for a compatible joint support (none). | computed | `test_tranche25_acyclic_cohomology_and_bell_contextuality.py` Test 482 and helper `gyo_is_acyclic`; 20 tests run with `unittest`, exit 0 | the same file's Tests 480, 481, 484, 485 are also literal-boolean or literal-number assertions and are not repaired here | a version of the test that passes with the product formula or the support check broken |
| L035-B15 | The $\ell^1$ defect receipt has zero duality gap: $\langle\varphi^*,e\rangle+y_0=\Delta$ with $\|\varphi^*\|_\infty\le 1$ and $A^{\mathsf T}\varphi^*+y_0\le 0$; replay rejects tampering and shape errors. | computed | `convex_hull_distance_receipt_replays_and_rejects_shape_errors`; `tampered_receipts_are_rejected_by_replay` | LP duality for the standard form in note §2.6 | a verified receipt with a positive gap |
| L035-B16 | Every global and local section count is a checked fold against `MAX_GLOBAL_ASSIGNMENTS` ($2^{20}$) returning `EnumerationLimit`; dense allocations are bounded separately by `MAX_LP_ENTRIES` ($2^{22}$) returning `LpSizeLimit`; nothing of either size is allocated or enumerated before the refusal. | computed | `pr1080_oversized_global_carrier_is_refused_without_overflow` (64 binary singletons: `global_support`, `is_strongly_contextual`, `incidence`, `l1_defect`, `admissible_presheaf`, `evaluate_l1_claim` all `EnumerationLimit`; one context of 21 binary measurements refused at construction; ten singletons give a $20\times1024$ incidence within both ceilings) | at the reviewed head the product was unchecked and wrapped to zero in release, giving an empty support and `is_strongly_contextual == true` (N4) | a carrier above either ceiling that is enumerated or allocated |
| L035-B17 | `verify_noncontextual_fraction` and `verify_l1_defect_receipt` rebuild the LP, verify the embedded solution as its certificate and bind primal, dual and value to the receipt's part, functional and fraction (resp. coefficients, dual witness, dual offset and defect); `lp.pivots` is a trace and is not bound. | computed | `pr1080_embedded_lp_corruption_is_not_silently_accepted` (noisy PR at $\lambda=1/4$: cleared primal, changed dual entry, changed primal entry, zeroed value, changed dual offset each fail); `tampered_receipts_are_rejected_by_replay` | at the reviewed head only `lp.value` was read (N6) | a receipt whose embedded primal or dual disagrees with its stated part or functional and verifies |
| L035-L1 | Not formalised in Lean (open): NCF/LP equivalences (B2, B4), Vorob'ev sufficiency (B13) and its converse, $\delta_0 e=0\iff$ no-signalling (B9), rational normalisation of weights, and any link from the Lean model to the Rust `Scenario` type. | open | `LggrFiniteResults.lean` header | — | a Lean proof of any of these |
| L035-C1 | Axis 1 of `WDP-CH14-T01` holds under the hypothesis that admission is the Genesis calculus (`collapsed_of_no_insts`); it says nothing about other admission shapes. | cited | note §3.1 Axis 1 | the theorem name is Genesis's; only a pinned ledger copy is on `main`; not re-run | a Genesis admission with no base instance that admits a rule instance |
| L035-C2 | Axis 2: "$\mathrm{eval}_n$ is sound" is a sentence of $K_{n+1}$, not of $K_n$; $\mathrm{eval}_n$'s own PASS on it has no standing at $K_{n+1}$ (`ENC-0195`). Tarski strengthens this only when $K_n$ interprets arithmetic. | by construction + cited | note §3.1 Axis 2 | Lemma D has no statement on `main`; nothing here rests on it; `ENC-0118`, `ENC-0195` cited by name only | a carrier in which the soundness sentence is an element of the carrier it is about |
| L035-C3 | Axis 3 under three hypotheses: `NS-14` (renaming commutes with step and replay), `CL-13` (`passage_charge_const`), and (iii) the verdict factors through a declared export invariant under renaming (the identical-accessible-exports premise of Argon Proposition 3.1). Then $V(\sigma(H))=V(H)$ for the fixed $V$. Without (iii) the statement is false (N3). Repair versus coordinate change is a question about the grounding map $\pi_0$; the internal defect itself stays computable and renaming-invariant. | proved (conditional on (iii)) + cited | note §3.1 Axis 3, with the countermodel and the two-claims paragraph | `NS-14`, `CL-13` read from `ooutwire_argon_synthesis.md` lines 101, 103; their Lean sources are not on `main`; the reviewed draft omitted (iii) and claimed the result for "any verdict that is a function of internal receipts and conserved charges" | a verdict satisfying (i)–(iii) with $V(H)\ne V(\sigma(H))$; or a proof of the statement without (iii) |
| L035-C4 | `NB-9` is refuted (`budgetSim_enc_injective`) and is not used; its refutation removes the one internal object that could have been mistaken for grounding, so it does not weaken Axis 3. | refuted (cited) | `ooutwire_argon_synthesis.md` line 102; Argon notebook review 2026-10-15 | — | a restored `NB-9` with a proof |
| L035-C5 | `WDP-CH14-C01` follows from Axes 2 and 3 for a process whose only outputs are receipt-free presentations and whose self-evaluation, if any, factors through its internal exports (premise (iii)); `WDP-CH14-N03` is kept: a process coupled to a receipt-emitting oracle is outside the theorem. | proved (conditional on (iii)) | note §3.1 last paragraph | narrowed with C3 | a receipt-free, export-reading process with standing at $K_{n+1}$ |
| L035-C6 | "I verified this and certify it" is the packet $(p,p,p)$; it fails pairwise-distinct on three counts and is a single-patch gluing on the role cover with no descent data. | proved + computed | note §3.2; fixture case `i_verified_this_and_certify_it` → `REJECTED` [`SELF_AUTHORIZATION`, `EVALUATOR_IS_PROPOSER`, `EVALUATOR_IS_AUTHORIZER`]; `test_self_certification_sentence_is_rejected_on_three_counts` | the role policy is the authority note's PairwiseDistinct, principals included | a separated-roles regime that admits $(p,p,p)$ |
| L035-C7 | `AP_AB_UNADMITTED_SHEAF_BRIDGE` and `RULE_AUTHORITY_SEPARATION_001` do not exist on `main`; the nearest rule is `RULE_EVALUATOR_SUPREMACY_AUTHORITY_SEPARATION_001`. The anti-pattern name is offered as a candidate card. | proposed | `grep -rn` over `.claude/rules/` and `.agents/patterns/` at `ae38eaa89` | — | a registered card or rule with either name |
| L035-C8 | The three-role gate: every fixture case yields its expected verdict and reasons; every `RefusalReason` is reached; every verdict carries `authority_effect == "None"`; `GateVerdict` refuses any other authority string; missing or blank observer components and missing fields fail closed naming the reason; a self-attested policy yields `SELF_ATTESTED`, never admission. | computed | `test_three_role_gate.py`, 14 tests, 33 subtests; fixture of 17 cases | expected verdicts are data in the JSON fixture | a fixture case whose verdict differs from the recorded one |
| L035-C9 | Two identifiers on one principal are rejected (`SHARED_PRINCIPAL`), including the case the set-count rule misses (`id-A/p1`, `id-B/p1`, `id-A/p2`). | computed | fixture cases `distinct_identifiers_one_principal`, `shared_principal_hidden_by_counts` | the pairwise rule replaced a count rule that missed the third case (negative evidence recorded in the note's history) | a shared-principal packet the gate admits |
| L035-C10 | A non-string mapping key at the packet top level, inside a role binding or inside the observer is a typed `MALFORMED_PACKET` refusal from `evaluate_mapping` and a `PacketShapeError` from `from_mapping`; the key is never coerced to a string. | computed | `test_non_string_mapping_key_is_a_typed_refusal_at_every_level` (key `7` at each of the three levels) | at the reviewed head `', '.join` raised `TypeError` past `evaluate_mapping` (N8) | a non-string key that escapes as an exception or is named in the detail |
| L035-N1 | Negative evidence: the count rule `len(principals) < len(identifiers)` missed `evaluator_also_proposer` (identical bindings) and the hidden third-principal case; it was replaced by the pairwise check. | refuted (own earlier design) | fixture history; test run before the fix: 2 failures | — | — |
| L035-N2 | Negative evidence: PR #1050's LGGR test is not on `main` and is not cited. | computed (read) | `git log origin/main -- omega_engine_pfp/tests/normal_forms/` at `ae38eaa89` | — | — |
| L035-N3 | Negative evidence: Axis 3 as the reviewed draft stated it (for any verdict that is a function of internal receipts and conserved charges) is false. Countermodel: states $a,b$; $\sigma$ swaps them; the one transition swaps them; charge zero; $V(H)$ = "first token is $a$": $V((a))=\mathrm{true}$, $V(\sigma((a)))=\mathrm{false}$ with (i) and (ii) holding. | refuted (own earlier statement) | note §3.1 "Why (iii) cannot be dropped"; review of PR #1080 | — | — |
| L035-N4 | Negative evidence: at head `0a0502646` `Scenario::section_count` multiplied arities without a check and `global_limit` compared afterwards; 64 binary singletons wrapped to $0$ in release, so `global_support` returned `Ok(empty)` and `is_strongly_contextual` returned `Ok(true)`. | refuted (own earlier code) | review of PR #1080; repaired by B16 | — | — |
| L035-N5 | Negative evidence: at head `0a0502646` `ObserverDraft::declare` accepted `Some("")` and whitespace, and the five strings were free text copied into the receipt while the same $\ell^1$ evaluation ran (norm "L2", terminal "always OpenObstruction", layer "authoritative" each yielded $\ell^1$, `ExactRepair`, `None`). | refuted (own earlier code) | review of PR #1080; repaired by A3, A4 | — | — |
| L035-N6 | Negative evidence: at head `0a0502646` the note's Proposition A2 claimed nonexistence of every claim-to-receipt function from two differing completions, carried a layer row whose second completion the row itself called not an observer, and said the refusal test dropped five components when it dropped two; and `verify_noncontextual_fraction` read only `lp.value` from the embedded solution. | refuted (own earlier text and code) | review of PR #1080; repaired by A2, A3, B17 | — | — |
| L035-N7 | Negative evidence: at head `0a0502646` `delta0` checked only the number of entries (two empty vectors over two disjoint singletons gave `Ok(empty)`), `delta1` and `flatten1` ignored extraneous keys and pairs outside every triple, and the only $\delta_1\delta_0=0$ test ran on the Bell nerve, which has no triple. | refuted (own earlier code) | review of PR #1080; repaired by B9 | — | — |
| L035-N8 | Negative evidence: at head `0a0502646` a non-string key in a packet mapping reached `', '.join` in `_reject_unknown` and escaped `evaluate_mapping` as `TypeError`. | refuted (own earlier code) | review of PR #1080; repaired by C10 | — | — |

```

## `atlas/archive/090_finite_obstruction_calculus/090_lggr_quantum_observer_presheaf/lggr_and_the_quantum_observer_presheaf.md`

- original: `atlas/archive/090_finite_obstruction_calculus/090_lggr_quantum_observer_presheaf/lggr_and_the_quantum_observer_presheaf.md`
- sha256: `86f66f504083037c12df0c6e129a0ea3264ddd8aefaaf8f445a4dbc62bfc41c7`
- words: 7012

```markdown
# Local Green, Global Red: the Observer Tuple, the Empirical Presheaf and the Three-Role Gate

**AuthorityEffect:** None.

**Register:** FOC-035. **Status:** derivation note with executable evidence. Every
claim below names the Rust or Python test that computed its instances. No Lean
was elaborated for the first version of this note (Mathlib is unreachable from
the session that wrote it). Since 2026-10-17 the Mathlib-free file
`lean4/quantum_mechanics/LggrFiniteResults.lean` elaborates under Lean 4.34.0
and checks the finite statements named as Lean-checked in the ledger (rows B1
and B11 in part, with the narrowing stated there). Every other row stays as its
status says.

**Parent texts.** The Witnessed Difference Programme (WDP) monograph, chapters
10, 14 and 15 (`witnessed_difference_programme.md` under `witnessed_difference_programme/`);
the authority note `docs/what_the_hell_is_authority_v002.md` in the same folder;
FOC-034 (`034_quantum_observer_quantum_carrier/`), which asks the question this
note answers in the finite case.

**Code.** Rust: `omega_engine/crates_rs/omega_sheaf_theory/src/empirical_presheaf.rs`,
tests in `omega_engine/crates_rs/tests/omega_sheaf_theory/empirical_presheaf.rs`
(`cargo test -j 1 -p omega_sheaf_theory --test empirical_presheaf`, 15 tests).
Python: `omega_engine_pfp/domain/provenance/three_role_gate.py`, fixture
`omega_engine_pfp/domain/fixtures/three_role_provenance_fixtures.json`, tests in
`omega_engine_pfp/tests/normal_forms/test_three_role_gate.py` (13 tests).
The claim ledger is `claim_ledger.md` beside this file.

---

## 0. What the mission cites, and what `main` carries

The mission specification that commissioned this note cites identifiers. Each
was looked up on `main` at `ae38eaa89` before being used.

| Cited identifier | On `main`? | Where, and how it is used here |
| --- | --- | --- |
| `WDP-CH10-D01` … `D04` | yes | observer presentation, memory, evaluator, policy (monograph ch. 10). The mission's "5-tuple" is a reading of these four packets; the monograph itself defines no 5-tuple. Section 1 gives the map. |
| `WDP-CH14-T01`, `C01`, `N03` | yes | the three-axis regress, its corollary and its nonclaim (monograph ch. 14). Section 3.1 restates T01 with its hypotheses made explicit. |
| `WDP-CH15-D01`, `D02`, `P04` | yes | authority packet, executable receipt $(c,\Delta,\varphi^*,\mathrm{status})$, prose impotence (monograph ch. 15). |
| `collapsed_of_no_insts` | name only | a Genesis (`19L57G1`) theorem name; on `main` it appears in a pinned copy of the Genesis claim ledger under `015_pfp/021_.../g03/pinned_sources/`. Not re-run here; Genesis is out of scope for this note. |
| `ENC-0118`, `ENC-0195` | name only | Genesis encoding identifiers cited by the monograph and by `005_mind_and_consciousness/001_awareness_mind_consciousness/what_is_awareness.md`. Their statements are not on `main`. |
| Lemma D | no statement | named in `WDP-CH14-T01` and in the awareness note; no file on `main` states it. Section 3.1 does not rest on it. |
| `NS-14`, `CL-13` | yes, in prose | stated in `coda_atlas/prompts/pilots/pilot_002/test_cases/ooutwire_argon_synthesis.md` (Run G Argon's synthesis, cited, not edited). |
| `NB-9` | REFUTED | the same synthesis records `NB-9` as refuted by `budgetSim_enc_injective`; the review at `/mnt/project-files/reports/argon_notebook_review_2026-10-15/report.md` confirms it. Axis 3 is derived without it (section 3.1). |
| Test 482 | yes, vacuous | `omega_engine_pfp/tests/normal_forms/test_tranche25_acyclic_cohomology_and_bell_contextuality.py` line 82 sets `is_gyo_acyclic = True` and asserts it. It computes nothing. Section 2.5 replaces it. |
| `DescentOutcome::NoGlobalExtension` | yes | `omega_engine/crates_rs/omega_category_theory/src/finite_report_descent.rs`. Section 2.3 says what it does and does not witness. |
| `PresheafGlueReceipt::NoGlobalExtension` | no | no such type exists; the descent outcome above is the one used. |
| `AP_AB_UNADMITTED_SHEAF_BRIDGE` | no | proposed in section 3.2 as a candidate anti-pattern card; unregistered. |
| `RULE_AUTHORITY_SEPARATION_001` | no | the nearest registered rule is `RULE_EVALUATOR_SUPREMACY_AUTHORITY_SEPARATION_001` in `.claude/rules/papers/rl_paper_epistemic_evaluator_and_namespace_discipline.md`. |
| PR #1050's LGGR test | not on `main` | PR #1050 is open; nothing from it is cited. |

---

## 1. Obligation A: the observer tuple

### 1.1 Reading the five components off chapter 10

The monograph's observer is four packets: a presentation
$\mathsf{Pres}_{\mathcal O}=(X_{\mathcal O},P_{\mathcal O},q_{\mathcal O},\mathcal C_{\mathcal O})$
(`WDP-CH10-D01`), a memory (`D02`), an evaluator
$\mathsf{Eval}_{\mathcal O}=(D_{\mathcal O},A_{\mathcal O},d_{\mathcal O},\dots)$ (`D03`)
and a policy (`D04`), with the standing of any output fixed outside the
observer by the authority packet of chapter 15. The mission's tuple

$$
\mathcal O=(K,\ \mathrm{Adm},\ \|\cdot\|,\ \mathrm{Term},\ \mathcal L)
$$

is the projection of those packets onto the five things an evaluation of a
single claim needs:

| Component | Chapter 10 / 15 source | Empirical instance (section 2) |
| --- | --- | --- |
| $K$, the kernel | $X_{\mathcal O}$ with the context family $\mathcal C_{\mathcal O}$ | the measurement cover and the section space $\mathcal E(C)$ over each context |
| $\mathrm{Adm}$, admissibility | $A_{\mathcal O}$ in the evaluator | the noncontextual polytope $\mathrm{conv}\{\delta_g : g \in \mathcal E(X)\}$ |
| $\|\cdot\|$, the norm | $d_{\mathcal O}$ | $\ell^1$ on the stacked distributions |
| $\mathrm{Term}$, the terminal rule | the routing of $\mathsf{Eval}_{\mathcal O}$ | `TERMINAL_RULE_L1`: defect $0 \to$ `ExactRepair`; defect $>0$ with a support-level global section $\to$ `ClosedResidual`; otherwise `OpenObstruction` |
| $\mathcal L$, the layer | the grade carried by the chapter-15 packet | diagnostic; the receipt carries `AuthorityEffect: None` |

Nothing in the tuple is a person. FOC-034's question ("without giving the
observer an undeclared exemption") is answered here in the finite case by
refusing to evaluate until every component is on the record.

### 1.2 Definition A1 (observer tuple, empirical instance)

Fix a measurement scenario $(M, \mathcal C)$: a finite set of measurements with
arities, and a cover $\mathcal C$ of $M$ by maximal contexts. For $U \subseteq M$
write $\mathcal E(U)$ for the set of outcome assignments on $U$. An observer
tuple for empirical claims is

$$
\mathcal O = \bigl(K = (M,\mathcal C,\mathcal E),\ \mathrm{Adm} = \mathrm{conv}\{(\delta_g|_C)_{C\in\mathcal C} : g\in\mathcal E(M)\},\ \|\cdot\|_1,\ \mathrm{Term},\ \mathcal L = \text{diagnostic}\bigr).
$$

The evaluator of a claim $e = (e_C)_{C\in\mathcal C}$ (one distribution per
context) is

$$
\Delta_{\mathcal O}(e) = \min_{p \in \mathrm{Adm}} \|e - p\|_1,\qquad
\mathrm{status} = \mathrm{Term}(\Delta_{\mathcal O}(e), e),
$$

and its receipt is $(c, \Delta_{\mathcal O}(e), \varphi^*, \mathrm{status})$ in
the sense of `WDP-CH15-D02`, where $\varphi^*$ is the optimal dual of the
$\ell^1$ linear programme (section 2.6).

In code: `ObserverTuple { kernel, admissibility, norm, terminal, layer }`,
built only through `ObserverDraft::declare()`, which returns
`EmpiricalError::UndeclaredObserverComponent(name)` for the first missing,
empty or whitespace component and never a default. The five strings are then
bound to the one profile the evaluator implements by
`ObserverTuple::l1_profile(scenario)`: the kernel must equal
`scenario.kernel_label()`, which names the cover and the arities of the model
under evaluation (for the Bell scenario,
`support presheaf over the maximal-context cover {0,2}|{0,3}|{1,2}|{1,3} with arities 2,2,2,2`);
the admissibility must be `ADMISSIBILITY_NONCONTEXTUAL`, the norm `NORM_L1`,
the terminal `TERMINAL_RULE_L1` and the layer `LAYER_DIAGNOSTIC`. Any other
declared value is refused with
`UnsupportedObserverComponent { component, declared }`, and the typed
`L1EvaluationProfile` that the declaration was bound to is carried in the
receipt beside the declared strings. `evaluate_l1_claim(draft, claim, model,
pivots)` calls `declare()` and `l1_profile()` before any arithmetic. In the
reviewed head of PR #1080 the five strings were free text copied into the
receipt while the same $\ell^1$ evaluation ran whatever they said (a norm
"L2", a terminal "always OpenObstruction" and a layer "authoritative" all
yielded $\ell^1$, `ExactRepair` and `AuthorityEffect: None`); that is recorded
as negative evidence in the ledger (N5) and refused now.

### 1.3 Lemma A2 (conditional underdetermination) and Policy A2′ (five-field refusal)

**What the reviewed draft claimed, and why it is narrowed.** The draft of
this section stated that an undeclared component leaves *no function* from
claims to receipts. Two completions with different receipts refute only the
existence of a completion-independent receipt; any one completion still
defines a function. The review of PR #1080 recorded this, and two further
defects in the witness table: the layer row's second completion was an
authority grade, which the row itself said is not an observer and which
Definition A1 excludes (the layer is fixed to diagnostic); and the norm and
terminal rows were arithmetic on the computed $\Delta = 2$, not receipts of a
configurable evaluator. The lemma below states what the witnesses establish,
and the refusal policy is separated from it and labelled as policy.

**Lemma A2 (conditional underdetermination).** Let $\mathcal O'$ leave one of
$K$, $\mathrm{Adm}$, $\|\cdot\|$, $\mathrm{Term}$ undeclared, and require of
an evaluation of $\mathcal O'$ that its receipt for a claim agree across every
admissible completion of the undeclared component (the *agreement
requirement*). Then no evaluation of $\mathcal O'$ meets the requirement: for
each of the four components there are two admissible completions, agreeing on
the other components, whose receipts for one claim differ.

| Undeclared | Completion 1 | Completion 2 | Claim | Receipts differ in | How established |
| --- | --- | --- | --- | --- | --- |
| $K$ | the Bell cover $\{ab, ab', a'b, a'b'\}$ | the acyclic sub-cover $\{ab, ab'\}$ on $\{a,b,b'\}$ | the PR box read on each cover | $\Delta = 2$ versus $\Delta = 0$ (Vorob'ev gluing, section 2.5); status `OpenObstruction` versus `ExactRepair` | both receipts computed: `pr_box_is_strongly_contextual_with_zero_noncontextual_fraction`, `vorobev_product_formula_glues_acyclic_covers_and_refuses_cycles` |
| $\mathrm{Adm}$ | the noncontextual polytope | the no-signalling polytope | the PR box | $\Delta = 2$ versus $\Delta = 0$ | the first computed; the second proved (the PR box is no-signalling, Proposition B5), not executed: the evaluator implements one admissibility |
| $\|\cdot\|$ | $\|\cdot\|_1$ | $2\|\cdot\|_1$ | the PR box | $\Delta = 2$ versus $\Delta = 4$ | arithmetic on the computed $\Delta = 2$; not an executed receipt |
| $\mathrm{Term}$ | `TERMINAL_RULE_L1` | "defect $<3 \to$ `ExactRepair`" | the PR box | status `OpenObstruction` versus `ExactRepair` | arithmetic on the computed status; not an executed receipt |

The layer $\mathcal L$ has no row. Definition A1 fixes it to diagnostic, so a
tuple with another layer is not a completion of an observer but a different
kind of packet (chapter 15 places the grade outside the observer). What the
lemma does not say: that no function exists. Fix any completion and the
evaluator is a function. The lemma says that the receipt is not determined by
the claim together with the declared part of $\mathcal O'$. $\square$

**Policy A2′ (five-field refusal) [POLICY INVARIANT — by construction].**
`evaluate_l1_claim` refuses a draft with any of the five fields undeclared,
empty or whitespace (`UndeclaredObserverComponent(name)`), and refuses a
declared field the evaluator does not implement
(`UnsupportedObserverComponent { component, declared }`), in both cases before
any arithmetic. A sentence emitted in place of a receipt carries
$\mathrm{AuthorityEffect}=\text{None}$ by `WDP-CH15-P04`, which is the
monograph's own proposition and a policy invariant by construction: prose has
no authority effect because the programme defines authority that way. The
policy is not a consequence of Lemma A2. The lemma motivates refusing on the
four underdetermined components; the layer is refused because the receipt
declares its grade, and a declaration naming another grade would otherwise be
copied into a receipt that computes none.

**Coverage, stated exactly.** Executed: both receipts of the $K$ row and the
first receipt of the $\mathrm{Adm}$ row; every one of the five drops and every
blank (`an_undeclared_observer_component_is_refused_before_any_arithmetic`,
`pr1080_blank_observer_fields_are_refused`); every unsupported declaration
(`pr1080_receipt_does_not_accept_an_unsupported_observer_profile`: the norm
"L2 rather than L1", the terminal "always OpenObstruction", the layer
"authoritative", a kernel phrase not bound to the scenario, a kernel label of
another scenario, another admissibility); the typed profile in a receipt of a
supported declaration. Not executed: the second receipts of the
$\mathrm{Adm}$, $\|\cdot\|$ and $\mathrm{Term}$ rows. The evaluator implements
no second norm, terminal rule or admissibility, so those entries are derived
by hand from the executed $\Delta = 2$, and a declaration asking for them is
refused rather than computed. The reviewed draft said the refusal test drops
each of the five components; at that head it dropped two (admissibility and
layer). It drops five now, and blanks five.

---

## 2. Obligation B: the presheaf of empirical observations

### 2.1 Contexts, probability vectors, restriction

**Definition B1.** Let $\mathbf{Ctx}$ be the poset of subsets of $M$ that lie
inside some maximal context, ordered by inclusion. For $U \in \mathbf{Ctx}$ let
$\mathbf{ProbVect}(U)$ be the set of probability vectors on $\mathcal E(U)$,
with entries in $\mathbb Q_{\ge 0}$ summing to $1$. For $V \subseteq U$ the
restriction is marginalisation,

$$
\rho^U_V : \mathbf{ProbVect}(U) \to \mathbf{ProbVect}(V),\qquad
(\rho^U_V d)(t) = \sum_{s \in \mathcal E(U),\ s|_V = t} d(s).
$$

An *empirical model* is a family $e = (e_C)_{C \in \mathcal C}$ with
$e_C \in \mathbf{ProbVect}(C)$.

**Lemma B2 (functoriality).** $\rho^U_U = \mathrm{id}$ and
$\rho^U_W = \rho^V_W \circ \rho^U_V$ for $W \subseteq V \subseteq U$, so
$\mathcal E : \mathbf{Ctx}^{op} \to \mathbf{ProbVect}$ is a functor.

*Proof.* Summing over $s$ with $s|_W = t$ is summing first over the values on
$U \setminus V$ and then over those on $V \setminus W$; the identity case is
the empty sum. $\square$

In code `Scenario::marginalize` is $\rho$, and
`EmpiricalModel::restriction_is_functorial` checks both equations on every
chain $W \subseteq V \subseteq C$ of the cover.
Executable: `restriction_is_a_functor_and_the_pr_box_is_a_presheaf`.

### 2.2 Global sections and the Abramsky–Brandenburger equivalences

Write $G(e) = \{g \in \mathcal E(M) : e_C(g|_C) > 0 \text{ for all } C\}$ for
the *global support* and $A$ for the matrix whose column $g \in \mathcal E(M)$
is the stacked vector $(\delta_{g|_C})_{C}$.

**Proposition B3.** For an empirical model $e$:

1. $e$ has a global section in $\mathbf{ProbVect}$ (a $d \in \mathbf{ProbVect}(M)$
   with $\rho^M_C d = e_C$ for all $C$) if and only if $e \in \mathrm{conv}(A)$,
   if and only if the noncontextual fraction $\mathrm{NCF}(e)$ equals $1$. This is
   the local-hidden-variable condition.
2. $e$ is no-signalling (its marginals agree on every overlap $C \cap C'$) if
   and only if $e$ has a *signed* global section: a $d : \mathcal E(M) \to \mathbb Q$
   with $\sum d = 1$ and the same marginals. (Abramsky–Brandenburger; the module
   computes such a $d$ by linear programming and the note verifies instances
   only.)
3. $e$ is strongly contextual ($G(e) = \varnothing$) if and only if
   $\mathrm{NCF}(e) = 0$.

Here $\mathrm{NCF}(e) = \max\{\sum_g \lambda_g : \lambda \ge 0,\ A\lambda \le e\}$,
the weight of the largest noncontextual sub-distribution, with dual the Bell
functional.

*Proof.* (1) A global section $d$ is a convex combination $\sum_g d(g)\delta_g$
whose stacked marginals are $Ad$; conversely a point of $\mathrm{conv}(A)$ is
such a $d$. Feasibility with $\sum\lambda = 1$ is exactly $\mathrm{NCF} = 1$.
(3) If $\lambda_g > 0$ then $e_C(g|_C) \ge \lambda_g > 0$ for every $C$, so
$g \in G(e)$; conversely $g \in G(e)$ makes
$\lambda = \min_C e_C(g|_C)\cdot\delta_g$ feasible with positive weight.
(2) is cited. $\square$

Executable, exact values:

| Model | $\mathrm{NCF}$ | $\Delta_{\mathcal O}$ ($\ell^1$ to the polytope) | $\lvert G\rvert$ | signed section |
| --- | --- | --- | --- | --- |
| PR box | $0$ | $2$ | $0$ | exists, with a negative entry |
| noisy PR, $\lambda = 1/4$ | $1/2$ | — | — | — |
| noisy PR, $\lambda = 1/2$ | $1$ | $0$ | $16$ | a distribution |
| mixture of two deterministic assignments | $1$ | $0$ | $2$ | a distribution |

Tests: `pr_box_is_strongly_contextual_with_zero_noncontextual_fraction`,
`noisy_pr_box_has_exact_noncontextual_fraction_two_lambda` ($\mathrm{NCF} = 2\lambda$
on the tested points), `tampered_receipts_are_rejected_by_replay` (a changed
fraction, functional or witness fails `verify_noncontextual_fraction` and
`verify_l1_defect`), `pr1080_embedded_lp_corruption_is_not_silently_accepted`
(on the noisy PR box at $\lambda = 1/4$: a cleared primal, a changed dual
entry, a changed primal entry, a zeroed LP value and a changed dual offset each
fail replay; at the reviewed head of PR #1080 only `lp.value` was read, so the
first three passed).

### 2.3 Descent, `NoGlobalExtension`, and what "local green, global red" means

The LGGR pathology is: every patch passes, the whole fails. For empirical
models the patches are contexts, "passes" is "has a section", and "the whole"
is a global section. The repository's descent classifier
(`finite_report_descent::classify_cover`) reports, for a target $U$, a cover of
$U$ and a presheaf of finite report sets, the matching families over the cover
and whether each glues: `Unique`, `Ambiguous`, or `NoGlobalExtension`.

The presheaf fed to it here is the *admissible assignment presheaf*
$S(U) = \{s \in \mathcal E(U) : s|_C \in \mathrm{supp}\, e_C \text{ for every maximal } C \subseteq U\}$,
on the down-closure of the cover plus any extra sets named (`admissible_presheaf(extra)`).
$S(M) = G(e)$.

**Proposition B4.**

1. Over the maximal cover $\mathcal C$ of $M$, every matching family of $S$
   glues. Hence `classify_cover(M, C)` never reports `NoGlobalExtension`; its
   fibers biject with $G(e)$, and strong contextuality shows up as *zero
   matching families*, not as a failed gluing.
2. Over a cover of $M$ by unions of contexts (arcs) that omits some context,
   `NoGlobalExtension` can occur for a noncontextual model.
3. $e$ is strongly contextual if and only if $S(M) = \varnothing$, if and only if
   every matching family over every cover of $M$ gets `NoGlobalExtension`.

*Proof.* (1) Given $s_C \in S(C)$ agreeing on overlaps, define $g(m) = s_C(m)$
for any $C \ni m$; agreement on overlaps makes $g$ well defined, and
$g|_C = s_C \in \mathrm{supp}\, e_C$ for every $C$, so $g \in S(M)$ and the
family glues to it; uniqueness holds because $g$ is determined pointwise.
(2) Witness: the Bell scenario with
$e = \tfrac12(\delta_{g_1} + \delta_{g_2})$, $g_1 = (a,a',b,b') = (0,0,0,0)$,
$g_2 = (1,0,0,1)$, so $\mathrm{NCF} = 1$ and $G = \{g_1, g_2\}$. Take the arcs
$\{a,a',b\}$ and $\{a',b,b'\}$, which omit the context $\{a,b'\}$. Each arc has
two sections ($a$ free on the left, $b'$ free on the right, with $a' = b = 0$
forced), all four pairs agree on the overlap $\{a',b\}$, and the glued
assignments $(a,0,0,b')$ lie in $S(M)$ only when $(a,b') \in \{(0,0),(1,1)\}$:
two fibers are `Unique` and two are `NoGlobalExtension`. The failure reports
the omitted context, not contextuality. (3) A gluing of any matching family is
an element of $S(M)$; conversely any $g \in S(M)$ restricts to a matching family
over any cover that glues to $g$. $\square$

**Consequence for LGGR.** `DescentOutcome::NoGlobalExtension` is a statement
about a cover: "these patches agree on their overlaps and no section of the
target extends them". It witnesses contextuality only when the cover's patches
jointly carry every constraint of the model, and even then only as "this
family fails"; the model-level fact is $S(M) = \varnothing$, which the
noncontextual-fraction receipt reports as $\mathrm{NCF} = 0$ with a Bell
functional as the replayable witness. An LGGR *event* is therefore defined
here as: a matching family over a cover of $M$ whose descent outcome is
`NoGlobalExtension`. An LGGR event is evidence that the cover's local checks do
not reach the global object; it is not by itself evidence that no global object
exists.

Executable: `maximal_cover_descent_never_reports_no_global_extension` (PR box:
$0$ families; noisy PR at $\lambda = 1/2$: $16$ families, all `Unique`),
`a_noncontextual_model_can_still_fail_descent_on_an_arc_cover` ($4$ families,
$2$ `NoGlobalExtension`, $2$ `Unique`, $\mathrm{NCF} = 1$).

### 2.4 The Čech complex, no-signalling, and the cocycle witness on a cycle

**Definition.** Let $N$ be the nerve of $\mathcal C$: vertices the contexts,
edges the pairs with $C \cap C' \ne \varnothing$, triangles the triples with
nonempty triple intersection. Čech cochains with values in the presheaf of
rational vectors $U \mapsto \mathbb Q^{\mathcal E(U)}$ are

$$
\check C^0 = \prod_C \mathbb Q^{\mathcal E(C)},\quad
\check C^1 = \prod_{C<C'} \mathbb Q^{\mathcal E(C\cap C')},\quad
\check C^2 = \prod_{C<C'<C''} \mathbb Q^{\mathcal E(C\cap C'\cap C'')},
$$

with $(\delta_0 \alpha)_{CC'} = \rho^{C}_{C\cap C'}\alpha_C - \rho^{C'}_{C\cap C'}\alpha_{C'}$
and $\delta_1$ the alternating sum of restrictions on triples.

**Proposition B5.** $\delta_1\delta_0 = 0$; and for an empirical model $e$
read as the 0-cochain $(e_C)_C$, $\delta_0 e = 0$ if and only if $e$ is
no-signalling. The quotient evaluator on 1-cochains,
$\Phi_1([\omega]) = \min_\alpha \|\omega - \delta_0\alpha\|_1$, is invariant
under $\omega \mapsto \omega - \delta_0\beta$.

*Proof.* $\delta_1\delta_0 = 0$ is the usual cancellation of the six terms on
a triple, using Lemma B2 for the composed restrictions. The second statement
is the definition of no-signalling read off the formula for $\delta_0$. The
third holds because $[\omega - \delta_0\beta] = [\omega]$ in
$\check C^1/\mathrm{im}\,\delta_0$. $\square$

$\Phi_1$ is owned by `omega_functional`; the module flattens $\delta_0$ to a
matrix and delegates to `omega_solvers::certified_phi1`, whose
`VerifiedExactPhi1` is replayed there. Executable:
`cech_coboundary_squares_to_zero_and_signalling_is_detected` (a tampered
marginal is reported with its context pair),
`cech_quotient_defect_detects_a_cocycle_outside_the_coboundaries` (a unit
cochain on one edge of the Bell nerve, a 4-cycle, has $\Phi_1 = 2$; every
$\delta_0\beta$ has $\Phi_1 = 0$; a cochain with a missing edge is refused with
`Shape`).

The shape of a cochain is checked as a whole before any incidence is read:
`delta0` requires one vector per context, of that context's section count;
`delta1` and `flatten1` require exactly the nerve pairs as keys, each vector of
the overlap's section count. So two empty vectors over two disjoint singleton
contexts (where the nerve has no pair), an extraneous key, a missing pair and a
short vector are all refused with `Shape`
(`pr1080_disconnected_cochain_shape_is_still_checked`; at the reviewed head the
first case returned an empty coboundary). On the Bell nerve
$\delta_1\delta_0 = 0$ is vacuous, there being no triple intersection; it is
exercised on the cover $\{\{0,1\},\{0,2\},\{0,3\}\}$, whose nerve has the
one triple $(0,1,2)$ over the shared measurement, where
$\delta_1\delta_0\alpha = 0$ for a non-constant $\alpha$ and a 1-cochain
supported on one pair has $\delta_1\beta \ne 0$
(`delta1_of_delta0_vanishes_on_a_nerve_with_a_triple_and_detects_a_non_cocycle`).

**What the 0-cocycle test does not see.** Every no-signalling model has
$\delta_0 e = 0$, the PR box included. So the test "$\delta_0 e = 0$" does not
separate contextual from noncontextual no-signalling models. That is a
statement about the test, not about the class of $e$: in the unaugmented
complex $\check H^0 = \ker \delta_0$, so distinct no-signalling models are
distinct classes and the class of $e$ determines $e$. What the class does not
carry is an invariant that separates $\mathrm{conv}(A)$ from its complement;
that separation is a positivity constraint, which is why the receipts of
section 2.2 are linear-programming receipts and not cohomology classes. The
cohomological witness that does separate something is the $\mathbb Z_2$
holonomy of parity constraints, next.

**Proposition B6 (parity cycles).** Let $m_0,\dots,m_{n-1}$ ($n \ge 3$) be
binary measurements, $\mathcal C = \{\{m_i, m_{i+1}\}\}$ with indices mod $n$,
and $e_i$ uniform on the two outcome pairs with $x_i \oplus x_{i+1} = t_i$.
Write $h = \bigoplus_i t_i$ for the holonomy. Then:

1. the nerve of $\mathcal C$ is the $n$-cycle (the triple intersections are
   empty), the $\mathbb Z_2$-valued 1-cochain $t$ is a cocycle, and
   $[t] = h \in \check H^1(N;\mathbb Z_2) \cong \mathbb Z_2$;
2. $G(e) \ne \varnothing$ if and only if $h = 0$, if and only if
   $t = \delta_0 x$ for some $x \in \mathbb Z_2^n$;
3. over the arc cover $\{m_0..m_{n-2}\}, \{m_1..m_{n-1}\}$ there are exactly two
   matching families, and both are `NoGlobalExtension` if $h = 1$, both
   `Unique` if $h = 0$;
4. $\mathrm{NCF}(e) = 0$ if $h = 1$ and $1$ if $h = 0$.

*Proof.* (1) Two consecutive contexts meet in one measurement; three
consecutive ones meet in nothing; on a graph every 1-cochain is a cocycle, and
$H^1$ of a cycle with $\mathbb Z_2$ coefficients is $\mathbb Z_2$, the class of
$t$ being the sum of its values. (2) A global assignment $x$ satisfies all $n$
constraints if and only if $x_{i+1} = x_i \oplus t_i$ for $i < n-1$ and the
closing constraint $x_{n-1}\oplus x_0 = t_{n-1}$, which after substitution
reads $h = 0$; that system is $t = \delta_0 x$. (3) Each arc carries $n-2$
constraints and has two sections (the value of its first measurement is free);
the left section fixes $x_1$, so each left section matches exactly one right
section; the glued assignment satisfies the closing constraint if and only if
$h = 0$. (4) If $h = 1$ then $G = \varnothing$ and B3(3) gives $0$; if $h = 0$
the two global assignments $x$ and $\bar x$ each restrict to one of the two
supported pairs in every context, so $e = \tfrac12(\delta_x + \delta_{\bar x})$
and $\mathrm{NCF} = 1$. $\square$

This is the Čech 1-cocycle witness over a cycle of agent contexts that the
mission asks for: $n$ agents, each seeing two neighbours, each pair locally
consistent, the whole inconsistent exactly when the holonomy is $1$. The
witness is replayable (`ParityCycle::report`), and on this family the
cohomological witness and the LP witness agree. On other families the
$\mathbb Z_2$ cohomological witness can be silent where the LP is not; that
false-negative behaviour is known and is not claimed away here.

Executable: `parity_cycles_holonomy_decides_descent_and_strong_contextuality`
for $n = 3, 4, 5$ and both holonomies.

### 2.5 Vorob'ev's theorem and Test 482

**Proposition B7.** If the hypergraph $(M, \mathcal C)$ is GYO-acyclic (reduces
to nothing by removing ears and absorbed vertices; equivalently, it has a join
tree), then every no-signalling model has a global section, given on the join
tree $T$ by the product formula

$$
d(g) = \frac{\prod_{C \in \mathcal C} e_C(g|_C)}{\prod_{(C,C') \in T} e_{C\cap C'}(g|_{C\cap C'})}
$$

with the convention $0/0 = 0$, where $e_{C\cap C'}$ is the common marginal.

*Proof sketch.* Induct on the number of contexts. Remove a leaf $C$ of $T$ with
neighbour $C'$; by induction the remaining family has a global section $d'$ on
$M' = M \setminus (C \setminus C')$ given by the formula. Set
$d(g) = d'(g|_{M'})\, e_C(g|_C)/e_{C\cap C'}(g|_{C\cap C'})$ when the
denominator is positive and $0$ otherwise. Marginalising over $C \setminus C'$
returns $d'$ because the ratio sums to $1$ for each fixed value on $C \cap C'$
with positive marginal; marginalising to $C$ returns $e_C$ because $d'$ has
marginal $e_{C\cap C'}$ on $C \cap C'$ by no-signalling. $\square$

The converse (for every non-acyclic hypergraph some no-signalling family has
no global section) is the other half of Vorob'ev's theorem; it is not
implemented, and the PR box on the 4-cycle is its instance here.

In code `Scenario::is_gyo_acyclic` and `join_tree` implement the reduction,
and `EmpiricalModel::acyclic_global_section` the product formula, refusing a
non-acyclic scenario with `NotAcyclic` and a signalling family with
`Signalling`. Executable:
`vorobev_product_formula_glues_acyclic_covers_and_refuses_cycles` (a
three-context path glues and the section's marginals are checked; the Bell
4-cycle is refused).

**Test 482.** The test on `main` named for Vorob'ev assigned
`is_gyo_acyclic = True` and asserted it. It exercised no hypergraph, no
reduction and no model; it was a tautology and is not cited as evidence anywhere
in this note or its ledger. It was rewritten on 2026-10-17 to run a GYO
reduction, glue two rational tables on the path cover by the product formula
with exact marginal checks, and exhaust the assignments of the cyclic parity
cover (ledger row B14).

### 2.6 The receipts

Both receipts are exact-rational linear programmes with replay.

- `NoncontextualFractionReceipt { noncontextual_fraction, contextual_fraction, noncontextual_part, bell_functional, lp }`;
  `verify_noncontextual_fraction` rebuilds the standard-form LP from the
  model, verifies the embedded `lp` as a certificate of that LP (lengths,
  nonnegative primal, $Ax = b$, $A^{\mathsf T} y \le c$, equal objectives) and
  binds it to the receipt: the first $n$ primal coordinates are the
  sub-distribution, the dual is the negated Bell functional, the value is the
  negated fraction. It then checks the sub-distribution, the functional and
  the fraction as before.
- `L1DefectReceipt { defect, coefficients, residual, dual_witness, dual_offset, lp }`
  for $\Delta_{\mathcal O}(e) = \min_{p \in \mathrm{conv}(A)} \|e - p\|_1$; the
  standard form has variables $(p, u, v)$ with $Ap - u + v = e$, $\sum p = 1$,
  objective $\sum(u + v)$. `verify_l1_defect_receipt` checks: the
  coefficients lie in the simplex, the residual equals $A p - e$ and its
  $\ell^1$ norm equals the defect, the dual witness has sup-norm at most $1$,
  $A^{\mathsf T}\varphi^* + y_0 \le 0$ coordinatewise, and
  $\langle \varphi^*, e\rangle + y_0$ equals the defect (zero duality gap);
  and it binds the embedded `lp`: $p$ is the coefficient vector and the dual
  is $(\varphi^*, y_0)$.
- `lp.pivots` is the solver's pivot trace. It is carried for reproduction of
  the run and is not bound by replay: a receipt with a changed trace and an
  unchanged solution verifies. The decision rests on the primal, the dual and
  the value, which are verified.

Sizes are refused before anything is allocated. `Scenario::section_count` is a
checked fold against `MAX_GLOBAL_ASSIGNMENTS` ($2^{20}$) and returns
`EnumerationLimit` where the reviewed head multiplied without a check (64
binary singletons have $2^{64}$ assignments; the product wrapped to zero in a
release build, `global_support` returned an empty support and
`is_strongly_contextual` returned `true`); every local section count and
`AssignmentPresheaf::from_rule` use the same fold. Dense matrices (the
incidence, both standard forms, the signed section) are bounded separately by
`MAX_LP_ENTRIES` ($2^{22}$ entries) and refuse with `LpSizeLimit`.
`pr1080_oversized_global_carrier_is_refused_without_overflow` checks the
refusal on `global_support`, `is_strongly_contextual`, `incidence`,
`l1_defect`, `admissible_presheaf` and `evaluate_l1_claim`, and at the local
level on one context of 21 binary measurements.

A tampered field fails replay (`tampered_receipts_are_rejected_by_replay`,
`pr1080_embedded_lp_corruption_is_not_silently_accepted`,
`convex_hull_distance_receipt_replays_and_rejects_shape_errors`).

---

## 3. Obligation C: the regress, the demarcation, and the gate

### 3.1 `WDP-CH14-T01` with its hypotheses made explicit

The monograph states: self-certification of factual correctness by an
autonomous process $S$ without external observer grounding is obstructed
along three independent axes. Each axis is restated here with the hypothesis
under which it holds and the status of its evidence on `main`.

**Axis 1 (well-foundedness of admission).** *Hypothesis:* $S$ admits rule
instances through an admission calculus in which every `AdmitInst` depends on
a previously admitted base datum (the Genesis calculus). *Statement:* with no
base instance, no rule instance is admitted, so $S$ has nothing to certify
(`collapsed_of_no_insts`). *Status:* the theorem name is Genesis's; only a
pinned copy of its ledger is on `main`, and it was not re-run. For a process
whose admissions are not of this shape, Axis 1 says nothing.

**Axis 2 (meta-carrier regress).** The monograph cites Tarski, `ENC-0118`,
Lemma D and `ENC-0195`. Tarski's undefinability theorem needs the diagonal
lemma, so it applies to a carrier $K_n$ whose language interprets enough
arithmetic; a finite carrier does not satisfy that hypothesis. The statement
that holds in both cases is this. *Statement:* let $\mathrm{eval}_n : K_n \to \{\mathsf{PASS}, \mathsf{FAIL}\}$
be $S$'s evaluator on carrier $K_n$. "$\mathrm{eval}_n$ is sound" is a
statement about the relation between $\mathrm{eval}_n$ and a standard of
correctness for $K_n$; that standard is not an element of $K_n$, so the
statement is a sentence of a carrier $K_{n+1}$ in which both $K_n$ and the
standard are objects. In the arithmetic case Tarski adds that no formula of
$K_n$ can serve as the standard. Either way, $\mathrm{eval}_n$'s own output
$\mathsf{PASS}$ on the sentence "$\mathrm{eval}_n$ is sound" is a value in
$K_n$ and not a sentence of $K_{n+1}$; it carries no standing at $K_{n+1}$,
which is what the monograph records as $\mathrm{AuthorityEffect}=\text{None}$
(`ENC-0195`). *Status:* the level statement is by construction (a sentence
about $K_n$ is not an element of $K_n$); the Tarski strengthening is standard
and conditional on the arithmetic hypothesis; Lemma D has no locatable
statement on `main` and nothing here rests on it.

**Axis 3 (relabeling blindness), derived without `NB-9`.** The monograph
cites `NS-14`, `NB-9` and `CL-13`. `NB-9` is refuted, so the axis is derived
from the other two together with a premise that the reviewed draft of this
note left implicit and that the review of PR #1080 showed to be necessary.

*Hypotheses:* (i) `NS-14`: an injective renaming $\sigma$ of presentation
tokens commutes with the transition step and with full-history replay;
(ii) `CL-13` (`passage_charge_const`): any quantity conserved by internal
transitions is constant on all reachable states and equals its genesis value;
(iii) *declared export:* the verdict $V$ reads a history only through a
declared export $\mathrm{Exp}$ built from internal receipts read up to
renaming and from conserved charges, so that $V = \bar V \circ \mathrm{Exp}$ and
$\mathrm{Exp}(\sigma(H)) = \mathrm{Exp}(H)$ for every injective renaming
$\sigma$. This is the premise the Argon synthesis's Proposition 3.1 states
when it posits two external states with identical accessible exports and
different required bindings: the identical export is assumed there, not
derived.

*Statement:* under (i)–(iii), $V(\sigma(H)) = V(H)$: a fixed $V$ cannot tell
a history from its relabeling. *Proof.* $V(\sigma(H)) = \bar V(\mathrm{Exp}(\sigma(H))) = \bar V(\mathrm{Exp}(H)) = V(H)$
by (iii). What (i) and (ii) contribute is that the exports named in (iii) are
in fact invariant: by (i) every replayable receipt of $\sigma(H)$ is the
$\sigma$-image of the corresponding receipt of $H$, so a receipt read up to
renaming is unchanged, and by (ii) every conserved charge takes the same value
on both. $\square$

*Why (iii) cannot be dropped.* Without it the conclusion is false. Take two
states $a, b$; let $\sigma$ swap them; let the one transition swap them, so
that (i) holds; let the only conserved charge be the constant zero, so that
(ii) holds; and let $V(H)$ be "the first token of $H$ is $a$". Then
$V((a)) = \mathrm{true}$ and $V(\sigma((a))) = V((b)) = \mathrm{false}$. This
$V$ is a function of the internal history, so the reviewed draft's "any
verdict that is a function of internal receipts and conserved charges" was
too wide: that $V$ reads the raw history, not an invariant export. The
renamed evaluator $\sigma(V)$, which reads $b$ where $V$ reads $a$, does
satisfy $\sigma(V)(\sigma(H)) = V(H)$; that is `NS-14` restated, and it is a
different statement from $V(\sigma(H)) = V(H)$. Axis 3 is about a fixed $V$,
and the two are kept apart here.

*Two claims that stay apart.* (1) An invariant defect can be detected by
internal computation when the supplied data determine it: $\Delta_{\mathcal O}(e)$
of section 2 is such a defect, computed from $e$ alone and certified by its
dual witness. (2) A relabeling cannot change that defect:
$\Delta_{\mathcal O}(\sigma e) = \Delta_{\mathcal O}(e)$ for a renaming of
outcome tokens, since the polytope is permuted onto itself. Claim (2) does not
deny claim (1), and the reviewed draft slid from the second into denying the
first. What Axis 3 adds is narrower than either. In the form of the no-go
used throughout this programme, with $E : W \to K$ the export and $q : W \to A$
a question about the world, $E(w) = E(w')$ and $q(w) \ne q(w')$ exclude any
$f : K \to A$ with $f \circ E = q$; the substantive obligation is to exhibit
the indistinguishable pair. Here the pair is $H$ and $\sigma(H)$ (identical
export by (i)–(iii)) and $q$ is a question that depends on the grounding map
$\pi_0$ of the tokens, such as "do the tokens of this history denote what the
tokens of that one denote", which a nontrivial $\sigma$ on grounded tokens
answers differently. So a drop in the internal defect is certified as a drop
(claim (1)), and what no export-reading verdict decides is whether the drop
is a repair, the same referents with a smaller defect, or a reinterpretation,
new referents under old tokens. That is the question about $\pi_0$ (the
synthesis's "Boundary Conclusion"), that is, about a declared observer in the
sense of section 1. The sentence "a process with no declared external observer
cannot certify that it has repaired anything rather than renamed it" is kept
in that reading only: the defect remains computable, and what is missing is
the grounding that makes "repaired" rather than "renamed" a fact about the
tokens.

*Where `NB-9` stood.* `NB-9` would have offered a route around this: a
commuting diagram together with an injective encoding as a certificate of
semantic transport. Its refutation (`budgetSim_enc_injective`: the square
commutes through budget writes alone) closes that route. The refutation
therefore does not weaken Axis 3; it removes the one internal object that
could have been mistaken for grounding. *Status:* (i) and (ii) are stated in
the Argon synthesis as theorems of Genesis; their Lean sources are not on
`main` and were not re-run. The derivation above is a two-line consequence of
them and is recorded as such.

**`WDP-CH14-C01` and `N03`.** The corollary (an unhosted token predictor
cannot issue self-authorizing certificates) follows from Axes 2 and 3 for any
process whose only outputs are presentations with no attached receipt and
whose evaluation of its own history, if it makes one, factors through its
internal exports as premise (iii) says; a process that reads a declared
external grounding is not unhosted. The nonclaim (`N03`) is kept: a process
coupled to an external oracle that emits receipts in the sense of
`WDP-CH15-D02` is outside the theorem, and that is precisely the coupling the
three-role gate asks for.

### 3.2 The demarcation: proposal engines and the unadmitted bridge

A *proposal engine* is any process whose output about a claim is a
presentation with no executable receipt for that output. Large language
models are proposal engines; so is a human writing a sentence. The
demarcation is not about species; it is about which of the three roles of
`WDP-CH15-D01` the output can occupy. An output with no receipt can occupy
the *proposer* role only.

Read the sentence **"I verified this and certify it"** as a provenance packet:

$$
\pi = (\text{proposer}, \text{evaluator}, \text{authorizer}) = (p, p, p).
$$

The authority note's role policy requires
$\mathrm{PairwiseDistinct}(\text{proposer}, \text{evaluator}, \text{authorizer})$
and adds that distinct identifiers do not ensure independent actors, so the
check is on principals as well. The packet above fails three times
(proposer $=$ authorizer, evaluator $=$ proposer, evaluator $=$ authorizer).
Under a regime whose policy permits self-attestation the same packet is
marked `SELF_ATTESTED`, which the note says no separated-roles regime
accepts.

**Why this is a sheaf bridge.** Let the *role cover* be the three roles, and
let the authority presheaf assign to each role the statements that role has
standing to make: to the proposer "$c$ is proposed", to the evaluator the
receipt $(c, \Delta, \varphi^*, \mathrm{status})$, to the authorizer "$c$ is
admitted under root $r$". A certificate is a global section over the role
cover: a compatible triple with the receipt and the root attached. The
sentence supplies one local section, the proposer's, and asserts the global
section. The gluing data, an evaluator's receipt from a different principal
and an authorizer's admitted root, is absent, so the assertion is a bridge
from a single patch to the global object that no descent datum admits. That
is the LGGR move of section 2.3 performed on the authority presheaf: the
proposer's patch is green and the global section is missing.

The mission names this `AP_AB_UNADMITTED_SHEAF_BRIDGE` and the rule it
violates `RULE_AUTHORITY_SEPARATION_001`. Neither name exists on `main`. The
nearest registered rule, `RULE_EVALUATOR_SUPREMACY_AUTHORITY_SEPARATION_001`,
already states the consequence: a passing checklist yields
`CHECKLIST_CERTIFIED` and never `AUTHORITY` without a verified terminal
witness. The anti-pattern name is proposed here as a candidate card, with the
packet above as its fixture case; it is unregistered until the pattern estate
takes it.

### 3.3 The three-role gate

`ThreeRoleGate(scope, admitted_roots)` reads a packet
`(claim_id, scope, proposer, evaluator, authorizer, observer, authority_root, policy)`
where each role binding is `(identifier, principal)` and `observer` is the
five-component declaration of section 1. Its verdicts:

| Packet | Verdict | Reasons |
| --- | --- | --- |
| three distinct principals, declared observer, admitted root, scope matches | `ADMITTED_FOR_AUTHORIZATION` | none |
| "I verified this and certify it": one principal in all roles | `REJECTED` | `SELF_AUTHORIZATION`, `EVALUATOR_IS_PROPOSER`, `EVALUATOR_IS_AUTHORIZER` |
| proposer signs as authorizer | `REJECTED` | `SELF_AUTHORIZATION` |
| two identifiers, one principal | `REJECTED` | `SHARED_PRINCIPAL` |
| a third principal hidden by counting (`id-A/p1`, `id-B/p1`, `id-A/p2`) | `REJECTED` | `SELF_AUTHORIZATION`, `SHARED_PRINCIPAL` |
| self-attested policy, admitted root | `SELF_ATTESTED` | none; valid only under that regime |
| any missing field, empty identifier, unknown field, unknown policy, non-string value, or missing observer component | `REJECTED` | the typed shape reason; never a default |

Every verdict, including admission, carries `authority_effect = "None"`:
the gate says the authorizer *may* act under the named root; the
certificate, if one is issued, is the external act of `WDP-CH15-D01`.
`GateVerdict` refuses construction with any other authority effect.
Expected verdicts are data in the JSON fixture, and a test checks that every
refusal reason is reached by some fixture case.

### 3.4 Public surface

Rust (`omega_sheaf_theory::empirical_presheaf`): `Scenario`, `EmpiricalModel`,
`NoncontextualFractionReceipt`, `L1DefectReceipt`, `l1_distance_to_convex_hull`,
`verify_l1_defect_receipt`, `AssignmentPresheaf`, `DescentSummary`,
`summarize_descent`, `ParityCycle`, `ParityCycleReport`, `ObserverDraft`,
`ObserverTuple`, `L1EvaluationProfile` with `KernelProfile`,
`AdmissibilityProfile`, `NormProfile`, `TerminalProfile`, `LayerProfile`,
`EvaluationStatus`, `EvaluationReceipt`, `evaluate_l1_claim`,
`EmpiricalError`, `AUTHORITY_EFFECT`, `DEFAULT_PIVOT_BUDGET`,
`MAX_GLOBAL_ASSIGNMENTS`, `MAX_LP_ENTRIES`, `TERMINAL_RULE_L1`,
`KERNEL_SUPPORT_PRESHEAF`, `ADMISSIBILITY_NONCONTEXTUAL`, `NORM_L1`,
`LAYER_DIAGNOSTIC`. `Scenario::section_count` returns `Result` and
`Scenario::kernel_label` names the carrier an observer declaration must bind
to. All arithmetic is `BigRational`; no path unwraps or panics on data.

Python (`omega_engine_pfp.domain.provenance`): `Role`, `RolePolicy`,
`VerdictCode`, `RefusalReason`, `PacketShapeError`, `RoleBinding`,
`ObserverDeclaration`, `ProvenancePacket`, `GateVerdict`, `ThreeRoleGate`,
`AUTHORITY_EFFECT`.

---

## 4. What this note does not show

- It does not show that `NoGlobalExtension` detects contextuality. Section 2.3
  shows the opposite on the maximal cover (vacuous) and on an arc cover (a
  noncontextual model fails).
- It does not show that the 0-cocycle test $\delta_0 e = 0$ detects
  probabilistic contextuality; section 2.4 shows every no-signalling model
  passes it. It does not say that the $\check H^0$ class of $e$ carries no
  information: in the unaugmented complex distinct models are distinct
  classes. The $\mathbb Z_2$ witness of B6 is exact on parity cycles and
  silent on other families.
- It does not show Axis 3 for a verdict that reads the raw history. Premise
  (iii) of section 3.1 is needed, and the countermodel there refutes the
  statement without it. It does not deny that an invariant defect is
  computable internally; it says that whether a change in it is a repair or
  a reinterpretation is a question about the grounding map.
- It does not show Lemma A2's second receipts for the norm and terminal rows
  by execution; the evaluator implements one norm and one terminal rule and
  refuses declarations of others.
- It does not re-run any Genesis theorem (`collapsed_of_no_insts`, `NS-14`,
  `CL-13`, `ENC-*`); those are cited by name as the monograph and the Argon
  synthesis state them.
- It does not cite `NB-9` as support for anything. It is refuted, and
  section 3.1 derives Axis 3 without it.
- It elaborates Lean only for the finite statements listed in ledger rows B1, B11 and L1; no other row is Lean-checked.
- It does not register an anti-pattern card or a rule; it proposes a name.
- It does not mint authority. Every receipt and every verdict carries
  `AuthorityEffect: None`, by construction and by test.

## 5. References

Bibliographic entries were not checked against publisher records in the
session that wrote this note; they are given as the author recalls them and
should be verified before any release.

- S. Abramsky and A. Brandenburger, "The sheaf-theoretic structure of
  non-locality and contextuality", New Journal of Physics 13 (2011) 113036,
  arXiv:1102.0264.
- S. Abramsky, R. S. Barbosa and S. Mansfield, "Contextual fraction as a
  measure of contextuality", Physical Review Letters 119 (2017) 050504,
  arXiv:1705.07918.
- S. Abramsky, S. Mansfield and R. S. Barbosa, "The cohomology of non-locality
  and contextuality", EPTCS 95 (2012) 1–14, arXiv:1111.3620.
- N. N. Vorob'ev, "Consistent families of measures and their extensions",
  Theory of Probability and its Applications 7 (1962) 147–163.
- A. Tarski, "Der Wahrheitsbegriff in den formalisierten Sprachen", Studia
  Philosophica 1 (1935) 261–405.

```
