# DER-367 · Woland final-candidate verdict refinement

The host recheck completed with exit zero and matching task, checker, command and acceptance-source bindings. The checked manifest and recheck report are fixed. The two endings differ in the final manifest at one artifact path. Host custody supplies the manifest comparison when the observation is granted. [Woland verdict rule](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine_woland/use_cases/teamwork/verdict.py#L126) · [PR #120](https://github.com/dbccpage/omega_codex/pull/120)

| Ending | Grant on | Grant off |
| --- | --- | --- |
| Checked manifest remains final | CHECK_PASSED | OPEN_RESIDUAL with comparison unobserved |
| Final manifest differs | OPEN_RESIDUAL with CHECK_NOT_ON_FINAL_CANDIDATE | OPEN_RESIDUAL with comparison unobserved |

The proof applies DER-153's collision result to the two endings. It also shows that any sound decoder of the recheck report withholds a pass on both endings. The granted decoder computes the target verdict in both states. The withheld observation leaves both states open in this model. The model's unobserved reason describes the grant boundary. The live host rule supplies the manifest comparison and returns a check verdict under host custody. AuthorityEffect: None.

The Lean receipt records all four theorem names and empty axiom sets, and binds the source and its local imports. The Rust receipt binds the four passing cases to the merged test source and Cargo inputs. [Lean receipt](evidence/lean_receipts/woland_final_candidate_verification.json) · [Rust receipt](evidence/rust_verification.json)

Run the Lean verifier and Rust fixture from the repository root.

    cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.WolandFinalCandidate --verify-receipt
    cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_woland_final_candidate
