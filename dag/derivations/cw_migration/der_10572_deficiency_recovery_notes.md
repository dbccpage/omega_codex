# DER-10572 · Deficiency and recovery notes: file bindings and integer certificates

**Status:** DERIVED / LEAN4_AND_RUST_VERIFIED  
Node: `CW-M21-READMES` · Map: `N15` · Layer: `3_POST_SEAL_SEPARATION_AND_RETENTION`  
Terms: `S0_lean_core_host`; finite index lists; the listed file pins; the stated integer bounds.

## What the two checks measure

The Lean module operates on a finite manifest and integer data. It does not read
the filesystem. The Rust integration test reads each named README as bytes
before decoding it. It checks length, SHA-256, a nonempty level-one heading,
and the three families of inline link destinations. Source links form a
multiset per note: losing the second link from `prior_weighted_deficiency`
is an error even if the first link still names a file.

The Rust test maps the historical target names to the port directories. It
does not resolve the historical paths relative to the present README.
`BoundedLoss.lean` belongs to DER-10576. The linked `WeightedProfileDefect.lean`
does not have a file in the port directory; its rational port stays at OWE-8032.

## Binding table

Each first-column entry denotes `source/<directory>/README.md` relative to
this document. B and W are the Lean files in the Lean table below. Source
keys expand in the Rust source table. Test names in this table omit only `.rs`.
Lengths and digests refer to raw files, without newline conversion.

| Directory | Bytes | SHA-256 | Lean | Source | Test |
|---|---:|---|---|---|---|
| balanced_erasure_recovery | 2947 | ecaf59bb792cbfc68f6a1d9f7f815c03297cf957cb3fc3a199aa201c1077d64b | B | C | task_compression |
| binary_report_deficiency | 5030 | 6b643a83b4bb56b06e7c8075648b6ab838be2944e627a663eb5176f2a0d5bfc8 | B | C | task_compression |
| bounded_loss_variation | 1762 | 0e50c7820ccfa982d53c647d82c2ee243841d0e99a96614cdf6bf0d08963fa4c | B | BL | bounded_loss |
| cross_fiber_dual_bound | 2409 | 840e9c1c914ede230f034bfde03f704d3477faf41b02038f55f90023cc6c8792 | B | C | task_compression |
| deficiency_composition | 2423 | 8d7cdff355f9576ce576c9af922599c15cc211a556c18798b1ca6c759b86a9e7 | B | BL | deficiency_composition |
| deficiency_decision | 3851 | 680648c7650b42e22e507a44f4ba86481b65a1e13ab996c329c225d71b4ee346 | B | D | deficiency_decision |
| deficiency_event_certificates | 3087 | 6ca9495346f300e9d92e191c2952a5d9a95637e1ad62aff502759d93cf64fd35 | B | BL | deficiency |
| deficiency_lp_certificates | 3003 | 15c2bf67018a12810ef83184808111337807717e63adb7e2a3e892c3779bd46d | B | LP | deficiency_lp |
| deficiency_primal_certificate | 2557 | 47767bbc2f2f9eebade5c4871169e920d4d350d3cedb3d7cb0adaf8bfc242587 | B | BL | primal_slacks |
| deficiency_simplex | 2922 | 0cb2cf4480929796b7e0362177673b801a8efac9d3d9c0c56fc80afd2ef44ac0 | B | SX | deficiency_simplex |
| least_favorable_erasure | 2599 | 6258c18d3019e241b398817488011895fc6e8897d9ec7697d5e6cc7addbca855 | B | E | task_compression |
| least_favorable_prior | 3449 | ee88b5f715b085b91f73b03145524a8155c38ccc4be55feffc2e13e507ef1127 | B | LF | least_favorable |
| minimax_erasure_layers | 3345 | f86e215587b9e27a8438b54b33f79d40342b92a0a0366e45213427064b7c6af0 | B | E | task_compression |
| minimax_fiber_recovery | 3473 | 9c98cb50db186bebeda83b49a47b527a5710057d93abebabec69291f4fc503d0 | B | C | task_compression |
| point_fiber_deficiency | 2395 | 5248f6c3887650bb47dd732b126ac8e4e7dd2dd0f7cbf7bb6a1bb959c596d07e | B | C | task_compression |
| priced_recovery_certificate | 3066 | fa8db6f7888f0429de274295b12d4f96e86edbe96dc5310363878ec33495dd1f | B | C | task_compression |
| priced_recovery_columns | 3168 | 269fee288292be07e951a6fa873d988f8a23bd18f500246912b47645f810dd31 | B | C | task_compression |
| prior_erasure_marginals | 3292 | ef7d2be18ab9c5eceb5d830f3a637b94ea7e3a7bc3b0462c6786b36ba4cdfb6d | B | E | task_compression |
| prior_fiber_recovery | 2398 | 441dd58590f79c8f3721718179bab7481ad7b5caad9c9d1e5fe80dc458ddb568 | B | C | task_compression |
| prior_point_fiber_deficiency | 2477 | 73948037d8be6f0bc9afdd189d24dee4ce646bdd345bbd37a3799d9bf4e4016a | B | C | task_compression |
| prior_support_erasure | 2731 | d5da30e40862191826c5b708462484356698e8bd6a0ce3f64c083f8c4f87db76 | B | E | task_compression |
| prior_weighted_deficiency | 3419 | 2eb67e5a94a97e1a920ebcc0e481f653276572595bb8853e2a1ce13f24639405 | B | LP, D | prior_deficiency |
| recovery_directional_perturbation | 3085 | b287e41737f245aaee620ed12f584ec6fae7ab40d11fbf85c746994e0d1dead8 | B | C | task_compression |
| recovery_optimal_segment | 3137 | 5fb792d752d8331292a1eddc51c82b44d402c9f4612226e1be7eea84468c0e6d | B | C | task_compression |
| recovery_optimality_conditions | 3358 | 256ff1acf4099d022d5c253431dd3f25c7a0a3778e1eb84a13b5fc2c00cad1e4 | B | C | task_compression |
| recovery_perturbation_bounds | 3185 | f1a7965116b9b9a41e0e3b6b16f56fd1615e5ae07478692bb56df335ebf6a1b6 | B | C | task_compression |
| recovery_prior_certificate | 2163 | 1f98434d7f32d75de3530da06c2933123939401657ae0d47da956396e6d10df8 | B | C | task_compression |
| report_classification_deficiency | 3962 | 6c267b4c9ee6a8fe0c8cbb42c78f63e825014d5a82045470c181d11222b1540e | B | C | task_compression |
| report_recovery_lower_bound | 2430 | 7b1f55aceeedcbf844476458908a13d81f8a07fd51ff530d65fd8a98d940f74a | B | C | task_compression |
| report_recovery_upper_bound | 2673 | 152690ed6bfa5b1baa9b509e7c0d6bd05484283b1a886e2a3f396b5731375690 | B | C | task_compression |
| stochastic_risk_transfer | 2980 | a4de72a6cff81fff7efe4541ac24f5ed0ad0f048367260c1c733e547f3e6f762 | B | BL | bounded_loss |
| strongest_pair_recovery_bound | 2760 | 75cdb5666b72ca4c8e5e0a053859064a75164322fd8e075ede6bfdd476b3fa17 | B | C | task_compression |
| task_compression_deficiency | 2656 | 529dd941d062a8aab30aefb8726483fb96f6af4e07aa2356b6de4b83d2affcb5 | B | C | task_compression |
| uniform_support_erasure | 3122 | 8134d0d1112b0fdd2df3b4f855c841861d937356898aafa36f31bc8ac7eab3d4 | B | E | task_compression |
| weighted_profile_defect | 2916 | c25abdfd3b4659982df6f6ca185fad9209ccbc3a867a58ccc9e1a40cc75d9d27 | W | LAT | latency_endpoints |

## Lean partition

Inline prefix: `../../../lean4/`. Port directory: `lean4/CognitiveWarfare/Source/`.

| Key | File | Links | Expected port state | Node |
|---|---|---:|---|---|
| B | BoundedLoss.lean | 34 | file present | DER-10576 |
| W | WeightedProfileDefect.lean | 1 | file absent | OWE-8032 |

## Rust source partition

Inline prefix: `../../../code/rust/src/`. Port directory: `code/rust/cognitive_warfare/`.

| Key | File | Links |
|---|---|---:|
| C | deficiency_lp/compression.rs | 19 |
| BL | bounded_loss.rs | 5 |
| E | deficiency_lp/support_erasure.rs | 5 |
| LP | deficiency_lp.rs | 2 |
| D | deficiency_lp/decision.rs | 2 |
| LF | deficiency_lp/least_favorable.rs | 1 |
| SX | deficiency_lp/simplex.rs | 1 |
| LAT | latency_endpoints.rs | 1 |
| Total | 8 distinct files | 36 |

## Rust test partition

Inline prefix: `../../../code/rust/tests/`. Port directory: `code/rust/cognitive_warfare/tests/`.
Count each suite's historical cases once, not once per link.

| File | README links | Cases recorded as passed on 2026-11-17 |
|---|---:|---:|
| task_compression.rs | 24 | 39 |
| latency_endpoints.rs | 1 | 28 |
| bounded_loss.rs | 2 | 7 |
| deficiency_simplex.rs | 1 | 4 |
| deficiency.rs | 1 | 3 |
| deficiency_composition.rs | 1 | 3 |
| deficiency_decision.rs | 1 | 3 |
| deficiency_lp.rs | 1 | 3 |
| least_favorable.rs | 1 | 3 |
| primal_slacks.rs | 1 | 3 |
| prior_deficiency.rs | 1 | 3 |
| Total: 11 distinct files | 35 | 99 |

## Integer certificate argument

- For each signed residual `d`, `2 max(d,0) = d + max(d,-d)`. Summing on a
  balanced row removes the signed sum. A loss in `[0,s]` gives an upper
  bound of `s` times positive mass; the complementary loss gives the lower
  bound. The loss equal to `s` on nonnegative entries and zero elsewhere
  attains the upper bound.
- The least coordinate slack covering both residual signs is `max(d,-d)`.
  Thus the row budget `sum u ≤ 2 eps` projects to `positive mass ≤ eps`.
  For the equality-form LP, let `p,q > 0` be the primal and dual
  denominators. The cross-multiplied gap is
  `q(c·z) - p(b·y) = sum_j z_j (q c_j - (Aᵀy)_j)`.
  Feasibility makes each term nonnegative. Zero gap is equivalent to every
  listed term vanishing; the matching objectives bound every feasible
  competitor even if its denominator differs.
- For kernels with row sums `s,t`, the composed residual is `uB + s v`.
  Nonnegative entries of `B` carry at most `t` times the positive mass of
  `u`. Hence the composed error numerator is at most `t E1 + s E2`.
  At denominator `s t` this adds the two errors in common units.
- With nonnegative integer weights, a positive indicator sum has a listed,
  active mismatch of nonzero weight, and each such occurrence makes the sum
  positive. A zero-weight mismatch alone cannot do so.

## Replay from the repository root

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.Source.DeficiencyRecoveryNotes --verify-receipt dag/derivations/cw_migration/evidence/lean_receipts/deficiency_recovery_notes_verification.json
$env:CARGO_INCREMENTAL = "0"; $env:CARGO_PROFILE_DEV_DEBUG = "0"
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test m21_deficiency_recovery_notes
```

## Claim Hygiene

1. **What it supports.** The Lean artifact specifies finite manifest and
   integer certificate results. The Rust artifact checks the actual README
   bytes, destinations and port layout on the checkout where it runs.
2. **What it does not support.** The 99 historical cases did not read these
   notes. A matching file pin is not a proof of the text in that file.
   Neither check supplies a solver termination result, a matching dual for
   every LP, or the rational profile port at OWE-8032.
3. **Narrowest defensible claim.** On verified replay, the 35 named files
   have the pinned bytes and listed bindings. The integer results hold on
   their stated inputs. DER-10576 retains its own proof record, and the Lean
   verification receipt is stored in
   `dag/derivations/cw_migration/evidence/lean_receipts/deficiency_recovery_notes_verification.json`.
4. **Next test needed.** Re-run `validate_derivation_dag.exe` and
   `next_owed.exe --write` after edits; rational `WeightedProfileDefect`
   porting stays tracked under `OWE-8032`.
