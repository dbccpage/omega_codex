# AST-03 and AST-06 follow-up

**Source base** `omega_codex@daa9cec2eb58801d859bf38ee8b737960dd1c066` (local `origin/main`). The original upstream audit used `40baab7b09c37182eba90b447afddadae48c2daa`. The four Lean sources cited in the source audit below have the same bytes at both pins. **AuthorityEffect** `None`.

## AST-06 source-checking control

The fixed seed `20261115` generates 27 synthetic cases covering ten acceptance patterns. The calibration and held-out splits have disjoint provenance families. The control receives the same submission and trusted execution registry as the warrant policy. It reissues the warrant policy's probe sequence with fresh accounting in the same case and budget. An unprobed decision requires a registered version-one fixture receipt for the current question and scope. The unanimous submitted answer must match the registered output digest. It can decide on a Boolean reply from an independent probe. It refuses an identified disagreement, a constant emission across changing counterfactual targets, or a case that lacks both kinds of evidence. An empty compatible family produces a scope or inconsistency refusal. Grading uses the fixture labels after the decisions.

Warrant and control verdicts agreed on every case. They made five decisions for seven units on calibration and ten decisions for twelve units on held-out evaluation. Each policy spent the same number of units on each individual case. The process probes in that schedule can support attribution for the warrant policy. This control was evaluated on verdicts.

Each cell records predictions in the order **supported, refuted, unresolved, out of scope or inconsistent**.

| Fixture verdict | Cases | Original checklist | Warrant audit | Source control |
| --- | ---: | --- | --- | --- |
| Supported | 3 | 3, 0, 0, 0 | 3, 0, 0, 0 | 3, 0, 0, 0 |
| Refuted | 12 | 11, 1, 0, 0 | 0, 12, 0, 0 | 0, 12, 0, 0 |
| Unresolved | 11 | 9, 0, 2, 0 | 0, 0, 11, 0 | 0, 0, 11, 0 |
| Out of scope or inconsistent | 1 | 1, 0, 0, 0 | 0, 0, 0, 1 | 0, 0, 0, 1 |

The checklist wrongly decided 21 cases with 25 decisions and three probe units. The warrant audit and source control each made 15 correct decisions with 19 probe units. The comparison supports tied verdict performance given the same observations on this fixture. The schedule was selected by the warrant policy. Comparing independently selected schedules, acquisition costs outside the probe model, and process attribution would require different tests.

## AST-03 external capability

[CapabilityAdequacy.lean](../../../../lean4/CognitiveWarfare/CapabilityAdequacy.lean) uses a declared finite list of candidate models, a fixed observation map, and a separately specified capability profile. The observations determine the profile exactly when they separate every pair with different profiles, equivalently when the profile has a decoder on observed values. Two models pass the same fixed calibration test and differ on a separately declared transfer task. Duplicating a readout leaves the observation fibres unchanged. Testing the transfer scope restores separation for those models, while lowering the decision threshold from two to one collapses it. A missing source yields the same public record on the two models and gives a no-decoder result. The accessible source restores separation in this example, and a missing source has a distinct value from a negative answer.

For a finite comparison, record the candidate models, capability tasks and scope, observation fields, thresholds, source-access terms, and treatment of missing outcomes before measuring. Then check each separately declared capability-distinct pair for different complete observations and retain any collision. A finite certificate applies to the supplied list and profile. The proof does not infer the profile or the completeness of the candidate list from public observations.

## Carried evidence and source audit

- The Rust desk uses a private, in-process seal. A paid archive read binds the docket, issuance digest, and returned value before the desk can retain it. A retry checks docket correspondence and, when supplied, the protected issuance pin. The paid read remains usable with zero new credit and no archive row on the retry. Tests cover erasure, changed pin, cross-docket reuse, and external construction. The process owns the desk and supplies the protected root for authenticated runs. Serialized or cross-process transport falls outside these terms.
- [DER-13010](../../../../dag/derivations/12_reasoning/der_13010_nonlying_engine_and_m8_m9.md) now cites the actual descent theorem, checker characterization, and Hadamard counterexample in `lean4/Reasoning/SummarySufficiency.lean`.
- [SourceAudit.lean](lean4/SourceAudit.lean) reproduces logged and unlogged self-blocking in published `editions/0.2/lean4/SuppressionEdition.lean`. The guarded `lean4/CognitiveWarfare/SuppressionCorrection.lean` classifier refuses self-blocking and gives no payload. It agrees with the source-bound `lean4/CognitiveWarfare/Papers009to014.lean` classifier when the two voices differ. Use the guarded module for the distinct-voice terms. The published edition and its cited baseline remain available for exact replay.
- The same audit proves `!colludingReport i w = w` against the published `lean/InstitutionalCorrection.lean`. The false-consensus result compares reports directly with the world bit. Complementing each report recovers the bit.

## Replay

Run from the repository root with Rust dependencies already cached. The final binary prints the per-case schedule and all three complete matrices for each split to standard output.

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p inquiry-boundary --lib --test institutional_dark_age --test papers_009_011 --test blind_source_strong_control
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p inquiry-boundary --doc institutional_dark_age
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p inquiry-boundary --bin replay_ast06
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p inquiry-boundary --bin replay_papers_009_011
```

The focused Rust run passed 44 tests and one compile-fail doctest on Rust 1.99.0. The Papers 009–011 replay reproduced four committed JSON receipts and the axiom reports for 45 declarations on Lean 4.35.0.

Use the repository's pinned Lean 4.33.0 for the follow-up closure. The scratch outputs will be written under `$env:TEMP`.

```powershell
$out = Join-Path $env:TEMP ('omega-ast-' + [guid]::NewGuid())
New-Item -ItemType Directory -Path "$out/Reasoning","$out/CognitiveWarfare" | Out-Null
$env:LEAN_PATH = $out
$paper = 'atlas/archive/004_cognitive_warfare_and_limits_of_knowing/120_institutions_shared_warrant_and_suppression_of_correction'
$jobs = @(
  @('lean4/Reasoning/SummarySufficiency.lean','Reasoning/SummarySufficiency'),
  @('lean4/CognitiveWarfare/Papers009to014.lean','CognitiveWarfare/Papers009to014'),
  @('lean4/CognitiveWarfare/SuppressionCorrection.lean','CognitiveWarfare/SuppressionCorrection'),
  @("$paper/lean/InstitutionalCorrection.lean",'InstitutionalCorrection'),
  @("$paper/editions/0.2/lean4/SuppressionEdition.lean",'SuppressionEdition'),
  @('lean4/CognitiveWarfare/CapabilityAdequacy.lean','CognitiveWarfare/CapabilityAdequacy'),
  @('experiments/institutional_dark_age/lean4/SourceAudit.lean','SourceAudit')
)
foreach ($job in $jobs) {
  lean -o "$out/$($job[1]).olean" $job[0]
  if ($LASTEXITCODE -ne 0) { throw "Lean failed on $($job[0])" }
}
```

The DAG records the Lean criterion as `DER-10605`, the fixed Rust replay as `DER-10606` on `OWE-8040`, and the guarded suppression classifier as `DER-10607`. The first and third nodes have source-bound Lean receipts, and the Rust integration test compares the complete fresh report with the [committed replay receipt](receipts/ast06_strong_comparison.json). The AST-06 receipt covers verdicts under the shared schedule. The source audit remains directly replayable against the published archive.
