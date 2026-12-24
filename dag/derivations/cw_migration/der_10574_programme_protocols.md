# DER-10574 · Twelve M23 documents and four archive input paths

**Status:** DERIVED / LEAN4_AND_RUST_VERIFIED  
Code: `CW-M23-PROGRAMME`. Research map: `N15`.
Layer: `3_POST_SEAL_SEPARATION_AND_RETENTION`. Host terms: `S0_lean_core_host`.

This note specifies a custody and inventory check across the twelve M23
programme and experiment documents. It distinguishes pinned byte custody
and archive input-path declarations from sentence-level verification of
experimental prose, and leaves `DER-10535` untouched.

## Document manifest

Paths are relative to `dag/derivations/cw_migration/source/documentation/`.
Lengths, first H1 headings, and SHA-256 digests reflect raw repository octets.

| Kind | Path | Bytes | SHA-256 | First H1 |
|---|---|---:|---|---|
| Report | `experiments/economics.md` | 9059 | `e938b1077cf7cff53b12aec581608bc0e8eae012adc1cf8c37d743626b419bf6` | `# Controlled economics results` |
| Report | `experiments/longitudinal.md` | 15105 | `2fb9f9ffa1dbb3dc49d1641cd6f84aa38e64ffdddda770da5fa2147ddca880b5` | `# Can intelligence stick and grow? Longitudinal results` |
| Protocol | `experiments/protocols/economics_protocol.md` | 6598 | `bfdaff614401dc385e686529c59c2af8179a57f9cb7c9bab3b4b2bad1c3f9056` | `# Controlled economics benchmark v3` |
| Protocol | `experiments/protocols/longitudinal_protocol.md` | 8892 | `1688ccea361d24d2aa61e48189f5189f6548d561829de2ae242d29abc313b01f` | `# Longitudinal institutional learning: fixed protocol` |
| Protocol | `experiments/protocols/ranking_protocol.md` | 11255 | `d43a60abc356acac504597999c31ee3462b0922f6c32da8d67defdd3725982a2` | `# Learned observation-proposal ranking protocol — 2026-11-01` |
| Report | `experiments/ranking.md` | 13584 | `4143be13240f21bb9642f564ef6ed2b548e52f6dcce0401a40a2da8126903f11` | `# Learned proposal-ranking experiment` |
| Programme | `programme/README.md` | 8268 | `24f20901452fadee64caf23e76cc12d648587cdf6af15dcb24babb9ed859c6e4` | `# Can intelligence stick and grow?` |
| Programme | `programme/crosswalk_19l57g1.md` | 3484 | `c22bdb67ad8d40455fdc524359ff69ad280f59f5b93ede071b4395b1c4a57488` | `# Crosswalk to the 19L57G1 finite core` |
| Programme | `programme/derivation_unit_taxonomy.md` | 3022 | `eb789e5b0fb661bb46221a3ec684ff106bff766a7469bd2271f909344be9ece7` | `# Derivation-unit taxonomy` |
| Programme | `programme/institution.md` | 28288 | `d9932f001daab51ecd8f6396c056204a0b14cdcacc78cf92ca56942aeb5fa0b8` | `# Executable institutional reasoning` |
| Programme | `programme/perception_divergence.md` | 12184 | `5cc14c12772bb4c0147c616d1c1bd25e3476de38e4ba0007a90d3a4806f58bb0` | `# Institutional vs actor perception divergence` |
| Programme | `programme/sources.md` | 11262 | `f2a2a37947e85c80c2fe1dd8f27c6dcf05e32ecf348cf94a4370fa98f59a26cb` | `# Source custody and prior-art comparison` |

## Archive references

Three modules of `code/rust/cognitive_warfare/` declare four M23 documents as native hashed inputs:

| Source under `code/rust/cognitive_warfare/` | Declaration | M23 paths | Count |
|---|---|---|---:|
| `economics_benchmark/files.rs` | `PROTOCOL` | `experiments/protocols/economics_protocol.md` | 1 |
| `longitudinal/archive.rs` | `NATIVE_SOURCES` | `experiments/protocols/longitudinal_protocol.md`, `programme/README.md` | 2 |
| `ranking_campaign/archive.rs` | `PROTOCOL` | `experiments/protocols/ranking_protocol.md` | 1 |

The four paths are distinct: three protocols and one programme note. The
three reports and the other five notes are outside this archive subset.
The M23 Rust test hashes all twelve. Legacy snapshot names such as
`docs/economics_protocol.md` and `docs/ranking_protocol.md` do not satisfy
native M23 path checks.

## What the checks mean

- **Bytes.** A passing Rust comparison records a length, digest and H1 match
  against the supplied pin. In the Lean catalogue, each row has one byte
  sequence and the twelve lengths are distinct. Among those candidates a
  matching length identifies the row and its bytes. For arbitrary files,
  digest agreement is custody evidence, not a deduction of byte equality.
- **Meaning.** Identical bytes preserve a fixed reading. They do not supply
  evidence that the reading holds in the world: `digest_not_prose_truth`
  uses the pinned bytes themselves with a false claim. The two-reading
  counterexample needs no hash collision. Distinct texts can also each pass
  their own pin while disagreeing on a fixed question.
- **Labels.** The eight first-column entries of `programme/crosswalk_19l57g1.md`
  have distinct positions. This bijection does not equate the objects
  described in the other columns. The six keys in
  `programme/derivation_unit_taxonomy.md` label source groups. For any
  supplied one-label-per-item assignment, summing the six bin counts
  returns the input length: 4 on archive inputs, 8 on the complement, 12 on
  the inventory. No assignment to the documents or catalogue entries is inferred.
- **Spine.** An update at key 10574 leaves the previous value at key 10535
  unchanged. The report-fibre and authorization numerals stay at `DER-10535`.

## Replay from the repository root

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.Source.ProgrammeProtocols --verify-receipt dag/derivations/cw_migration/evidence/lean_receipts/programme_protocols_verification.json
$env:CARGO_INCREMENTAL = "0"; $env:CARGO_PROFILE_DEV_DEBUG = "0"
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test m23_programme_protocols
```

## Claim hygiene

1. **What it supports:** Finite partition counts (`3 + 3 + 6 = 12` docs, `4`
   native archive inputs + `8` remaining docs), crosswalk row-key bijection,
   class conservation, custody-vs-truth separation, and exact raw-byte/SHA-256/H1
   and Rust literal binding verification.
2. **What it does not support:** Verification of prose claims inside the
   twelve documents, equivalence of the two research programmes, or replay of
   experimental benchmark runs.
3. **Narrowest defensible claim:** All twelve Markdown files match their pinned
   byte lengths, SHA-256 digests, first H1 lines, and crosswalk/taxonomy row
   keys, the three archive modules contain the four native M23 path bindings,
   and `CognitiveWarfare.Source.ProgrammeProtocols` formalizes the custody vs
   semantic-truth boundary with receipt in
   `dag/derivations/cw_migration/evidence/lean_receipts/programme_protocols_verification.json`.
4. **Next test needed:** Re-run `validate_derivation_dag.exe` and
   `next_owed.exe --write` after promoting `DER-10574`. Individual prose
   sentences that state quantitative experimental outcomes remain bound to
   their dedicated claim/obligation nodes rather than custody digests.
