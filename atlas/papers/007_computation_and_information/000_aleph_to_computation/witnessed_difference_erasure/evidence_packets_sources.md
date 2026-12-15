# Evidence, packets, and sources

This file holds the former `evidence/`, `packets/`, and `sources/` trees of witnessed-difference erasure. Each section is one original file. `bytes` is the exact payload length between the fences.

## `evidence/auth_incompleteness_audit.json`

<a id="evidence-auth-incompleteness-audit-json"></a>

- sha256: `ec088c82e3f1a727984d71191b70e4ca4b77d62662d3c97780b21c9f678b18b4`
- bytes: 21079

````````
{
  "external_source_root": "C:\\.ana\\authorization_an_incompleteness_theory",
  "search_roots": [
    "atlas/archive/quantum_like_files/fsp/authorization_incompleteness",
    "dag/derivations/integration/recovered_sources/2026-11-06-authorization-incompleteness"
  ],
  "base_revision": "88071094e379586a2707d34142caa96729ffabad",
  "total_external_files": 42,
  "lean_files_total": 11,
  "lean_files_lf_sha256_identical": 10,
  "counts": {
    "IDENTICAL_LF_SHA256": 25,
    "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE": 13,
    "ABSENT_NON_THEOREM_SUPPORT": 4
  },
  "absent_files": [
    "_support/authorization_incompleteness_dtm1_token_code_red_team_dialogue_raw.md",
    "_support/authorization_incompleteness_g5c_terminalization_red_team_dialogue_raw.md",
    "_support/authorization_incompleteness_theory_update_packet.md",
    "authorization_incompleteness_theory_change_log.md"
  ],
  "restored_file": {
    "path": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/reconstructed/lean-toolchain",
    "sha256_raw": "2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273",
    "lf_only": true
  },
  "rust_crate_repair": {
    "package": "tfqm_auth_incompleteness",
    "command": "cargo test --offline --manifest-path code/rust/Cargo.toml -p tfqm_auth_incompleteness",
    "verified_tests": {
      "carrier_candidates": "8 passed, 0 failed",
      "replay_packet": "24 passed, 0 failed",
      "total": "32 passed, 0 failed"
    },
    "repaired_files": [
      "code/rust/src/auth_incompleteness/replay_packet.rs",
      "code/rust/src/auth_incompleteness/carrier_candidates.rs",
      "code/rust/src/auth_incompleteness/lib.rs",
      "code/rust/src/auth_incompleteness/tests/replay_packet.rs",
      "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/reconstructed/lean-toolchain"
    ],
    "explicit_formal_replay": {
      "command": "code/rust/target/debug/auth_incompleteness_replay.exe --formal-replay",
      "elan_version": "elan 4.1.2 (58e8d545e 2025-05-26)",
      "toolchain": "leanprover/lean4:v4.35.0",
      "verification_status": "verified",
      "formal_replay": "pass",
      "terminal": "open",
      "receipt_path": "experiments/computation/witnessed_difference_erasure/evidence/auth_incompleteness_formal_replay.json"
    }
  },
  "files": [
    {
      "source_rel": "_support/authorization_incompleteness_dtm1_token_code_red_team_dialogue_raw.md",
      "source_lf_sha256": "f782b2296e2f77f448ed286cd02b567bfe41fa4fdd3a70f95fd8a3a51c199e93",
      "archive_rel": null,
      "archive_lf_sha256": null,
      "status": "ABSENT_NON_THEOREM_SUPPORT"
    },
    {
      "source_rel": "_support/authorization_incompleteness_dtm1_token_code_update_packet.md",
      "source_lf_sha256": "5dd975953189a26abf8092fe25a946934a6eb3ff98f5d438807c9e1ab0e8f59f",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_dtm1_token_code_update_packet.md",
      "archive_lf_sha256": "796b99650531f96d129b3db8a96e4984aabd03d9d9386e7ad5b86461d06ca7df",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "_support/authorization_incompleteness_dtm2_input_execution_red_team_dialogue_raw.md",
      "source_lf_sha256": "ef4a0d7e4a70b7a5c77f78da1af4ce5660a0514f28e3595ebbbcfecc04915fe0",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_dtm2_input_execution_red_team_dialogue_raw.md",
      "archive_lf_sha256": "da69034cb8815cbc03629a322755b1ff7f35825f586ff3fefedc663082db0236",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "_support/authorization_incompleteness_dtm2_input_execution_update_packet.md",
      "source_lf_sha256": "023c31d22e46026b1ca71dd31c5aeb6a6e90ff683946949f63957ee122da542a",
      "archive_rel": "dag/derivations/integration/recovered_sources/2026-11-06-authorization-incompleteness/_support/authorization_incompleteness_dtm2_input_execution_update_packet.md",
      "archive_lf_sha256": "023c31d22e46026b1ca71dd31c5aeb6a6e90ff683946949f63957ee122da542a",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "_support/authorization_incompleteness_g5c_terminalization_red_team_dialogue_raw.md",
      "source_lf_sha256": "200d29a19a3454975ed06cfb414688c00278d61889b7c1912843f1e346ebc105",
      "archive_rel": null,
      "archive_lf_sha256": null,
      "status": "ABSENT_NON_THEOREM_SUPPORT"
    },
    {
      "source_rel": "_support/authorization_incompleteness_g5c_terminalization_update_packet.md",
      "source_lf_sha256": "9ebf818da5f0377e127cae1311e24b857338c3043cacb0f173b9be62f81b4013",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_g5c_terminalization_update_packet.md",
      "archive_lf_sha256": "9ae39a4781904d22596c7b649509fd34ac1ebee4709748180105049753445b2e",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "_support/authorization_incompleteness_theory_red_team_dialogue_raw.md",
      "source_lf_sha256": "994e9761f41c38d37fdcc6ee842e583c3f00fff4f9be38ca3aed8d70e0fb1254",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_theory_red_team_dialogue_raw.md",
      "archive_lf_sha256": "d82040ae365722831a28a1b09e8571c6bccdfc925edf8faeb7343d8a7fb3ae04",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "_support/authorization_incompleteness_theory_update_packet.md",
      "source_lf_sha256": "52aaa6a3c24ad94cb64b8fc0bf2465d5ade85f9d651a859be896f60d30b363ac",
      "archive_rel": null,
      "archive_lf_sha256": null,
      "status": "ABSENT_NON_THEOREM_SUPPORT"
    },
    {
      "source_rel": "authorization_incompleteness_theory.md",
      "source_lf_sha256": "f9c7d66b7ba173b0924df9b542fa44c1bc8997ae00fe55f2c00da4e659b01f19",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_theory.md",
      "archive_lf_sha256": "71cd507642cce8ef451189097acd333162642eeb85345ffa304bff305a620697",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "authorization_incompleteness_theory_change_log.md",
      "source_lf_sha256": "bd8874dad151dbb328045fbb16770114aa9f19cf29523e78c75998fded827901",
      "archive_rel": null,
      "archive_lf_sha256": null,
      "status": "ABSENT_NON_THEOREM_SUPPORT"
    },
    {
      "source_rel": "authorization_incompleteness_theory_claim_ledger.md",
      "source_lf_sha256": "2f6a9075292ebe3226d3689b3fc73b11958e62a33182a38c033ea810c2b62b5e",
      "archive_rel": "dag/derivations/integration/recovered_sources/2026-11-06-authorization-incompleteness/authorization_incompleteness_theory_claim_ledger.md",
      "archive_lf_sha256": "2f6a9075292ebe3226d3689b3fc73b11958e62a33182a38c033ea810c2b62b5e",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "code/integration_tests/test_transition_packet_integration.ps1",
      "source_lf_sha256": "a9f55e60791238ccb1319b825e1c68340ce7fdc2ab31bfb6b6fc6db603c80305",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/integration_tests/test_transition_packet_integration.ps1",
      "archive_lf_sha256": "a9f55e60791238ccb1319b825e1c68340ce7fdc2ab31bfb6b6fc6db603c80305",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "code/replay_packet/packet_manifest.json",
      "source_lf_sha256": "c4447fd3a86c4763c51b67f759d3ee9af58772b672f2ee6b5685396fab721b08",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/packet_manifest.json",
      "archive_lf_sha256": "c4447fd3a86c4763c51b67f759d3ee9af58772b672f2ee6b5685396fab721b08",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "code/replay_packet/README.md",
      "source_lf_sha256": "8d0a6c600aaed23a66faf010b0f19b7ec40147f2497a6b407eac9d4279795652",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/README.md",
      "archive_lf_sha256": "8d0a6c600aaed23a66faf010b0f19b7ec40147f2497a6b407eac9d4279795652",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "code/replay_packet/replay_packet.psm1",
      "source_lf_sha256": "7b55c23f76d76da4b43b3a20618f5d927becbe8057ac78f557eaef3845076edc",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/replay_packet.psm1",
      "archive_lf_sha256": "7b55c23f76d76da4b43b3a20618f5d927becbe8057ac78f557eaef3845076edc",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "code/replay_packet/terminal_policy.json",
      "source_lf_sha256": "7850093f96b6a451b73c67391398805c027a41cf2a810fc010f0a8779ab01da4",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/terminal_policy.json",
      "archive_lf_sha256": "7850093f96b6a451b73c67391398805c027a41cf2a810fc010f0a8779ab01da4",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "code/replay_packet/transition_contract.json",
      "source_lf_sha256": "697d2c9ef63397954d202ded4288213da1c758aa0bd4bc10049263e141698dc5",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/transition_contract.json",
      "archive_lf_sha256": "697d2c9ef63397954d202ded4288213da1c758aa0bd4bc10049263e141698dc5",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "code/replay_packet/transition_proposal.json",
      "source_lf_sha256": "84811c74c47c94141ad11f5114d45e9e1e9504fe46314f53649d0d375df777d9",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/transition_proposal.json",
      "archive_lf_sha256": "84811c74c47c94141ad11f5114d45e9e1e9504fe46314f53649d0d375df777d9",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "code/replay_packet/verify_transition_packet.ps1",
      "source_lf_sha256": "8281bb577bba3947a0577860e7592bb966133f64953c7839c23001c81ad654fd",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/verify_transition_packet.ps1",
      "archive_lf_sha256": "8281bb577bba3947a0577860e7592bb966133f64953c7839c23001c81ad654fd",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "code/tests/test_computability_carrier_candidates.ps1",
      "source_lf_sha256": "bb8f3ab228c887a0dcea97eecbfdb27231b72b252c8f06c52b6ca618a6b230e7",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/tests/test_computability_carrier_candidates.ps1",
      "archive_lf_sha256": "ee9547bee4d92530d08003bb461efc3e9be0eb8efc3a9eba59b5359d6976c4ed",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "code/tests/test_replay_packet.ps1",
      "source_lf_sha256": "47178b94b33d690d7bfbc1ae3141e90e1a63ed70c00091ac319bd7abe596284a",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/tests/test_replay_packet.ps1",
      "archive_lf_sha256": "47178b94b33d690d7bfbc1ae3141e90e1a63ed70c00091ac319bd7abe596284a",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "computability_carrier_candidates.json",
      "source_lf_sha256": "8f951b3afd30a62ffe0a6e667b8a171ee513e821cb75bc3aaa0552eca0c39f29",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/computability_carrier_candidates.json",
      "archive_lf_sha256": "4af4d2ba26a0ea47b0f184523a2d7238d4e91d317cb526968e5ebe9bcbb1d102",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "computability_lift_admission.md",
      "source_lf_sha256": "1a34793af0f8a0e8f91dfefa491d433f02ec63b7162f7bc240077249bdc59605",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/computability_lift_admission.md",
      "archive_lf_sha256": "ca0576eab3751c4afcc3cb9ecf28d5010409cb014674317902a9b8cbb194b7fe",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "controlled_turing_derivation_series.md",
      "source_lf_sha256": "722bc4ff6561fb8392b8f70050da9913594179afea9b95142febc368f1750002",
      "archive_rel": "dag/derivations/integration/recovered_sources/2026-11-06-authorization-incompleteness/controlled_turing_derivation_series.md",
      "archive_lf_sha256": "722bc4ff6561fb8392b8f70050da9913594179afea9b95142febc368f1750002",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "evidence/source_map.md",
      "source_lf_sha256": "b96c1f003673bce51b056c56b8aff6cccc344cf3e598c150c38dab6ea7da6a37",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/evidence/source_map.md",
      "archive_lf_sha256": "f82aebb9469169ce4a311097af78886ec14dd23253c0f25855a00d04e75fa976",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "formal/authorization_incompleteness_core.lean",
      "source_lf_sha256": "80776d087b1800e0c917fd0cc9dfd6068126f49f38bf7376a6e956b5d0ad2991",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/authorization_incompleteness_core.lean",
      "archive_lf_sha256": "80776d087b1800e0c917fd0cc9dfd6068126f49f38bf7376a6e956b5d0ad2991",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "formal/direct_turing_machine_models.lean",
      "source_lf_sha256": "0fb0e2bd0688bd926904235e3e666504b82ab45d4a72f7d53e3ddfcec46402c9",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/direct_turing_machine_models.lean",
      "archive_lf_sha256": "0fb0e2bd0688bd926904235e3e666504b82ab45d4a72f7d53e3ddfcec46402c9",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "formal/direct_turing_machine_token_code_models.lean",
      "source_lf_sha256": "6d3aecf402c15951b53eccf49e1609180346bac425496f3cd85264e6ba527153",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/direct_turing_machine_token_code_models.lean",
      "archive_lf_sha256": "6d3aecf402c15951b53eccf49e1609180346bac425496f3cd85264e6ba527153",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "formal/global_computability_lift_models.lean",
      "source_lf_sha256": "c3a3d2a9ba5fb5a78f1a36ebdb3e3e754510956143097a8af4831df74fddb18d",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/global_computability_lift_models.lean",
      "archive_lf_sha256": "c3a3d2a9ba5fb5a78f1a36ebdb3e3e754510956143097a8af4831df74fddb18d",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "formal/logical_externality_models.lean",
      "source_lf_sha256": "4955e53d4dfedb619b9da91eefcc510975a7ecbeffad2d9dc804dd3ce496f35a",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/logical_externality_models.lean",
      "archive_lf_sha256": "4955e53d4dfedb619b9da91eefcc510975a7ecbeffad2d9dc804dd3ce496f35a",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "formal/primitive_difference_authorization_models.lean",
      "source_lf_sha256": "4178e928eac8f349a98cc03d7f9b13604296f12d57f5f221d09fc6436c410d47",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/primitive_difference_authorization_models.lean",
      "archive_lf_sha256": "4178e928eac8f349a98cc03d7f9b13604296f12d57f5f221d09fc6436c410d47",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "formal/primitive_difference_p0_bridge.lean",
      "source_lf_sha256": "205df3a04fbf7e6850e919e9f40b635c14b23b1e2bccda71bba35390bd2b7e51",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/primitive_difference_p0_bridge.lean",
      "archive_lf_sha256": "1aa8c85662b188f97b2702ffc43bd0d5e9969978a9eb4ba6b59bd80e0a431a95",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "formal/README.md",
      "source_lf_sha256": "bee9b788be86ffc01647ed94d7259d5e7d8767fd9633064488101a952ecf6793",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/README.md",
      "archive_lf_sha256": "bee9b788be86ffc01647ed94d7259d5e7d8767fd9633064488101a952ecf6793",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "formal/replay_packet_binding_models.lean",
      "source_lf_sha256": "a0d50e28e7c5fb67468ecc34f24ccf6b101542e94377969e97c963f02310ebdb",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/replay_packet_binding_models.lean",
      "archive_lf_sha256": "a0d50e28e7c5fb67468ecc34f24ccf6b101542e94377969e97c963f02310ebdb",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "formal/tape_control_authorization_models.lean",
      "source_lf_sha256": "c6d4e136cd5e0c8f696383518cee4657bd58e3354b07960f5525216b28af87df",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/tape_control_authorization_models.lean",
      "archive_lf_sha256": "c6d4e136cd5e0c8f696383518cee4657bd58e3354b07960f5525216b28af87df",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "formal/tape_transition_invariant_models.lean",
      "source_lf_sha256": "5d6467c5b88a3955bd78f55a6629fe5c204a004bfe4e68c11b24e11544e1fab0",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/tape_transition_invariant_models.lean",
      "archive_lf_sha256": "5d6467c5b88a3955bd78f55a6629fe5c204a004bfe4e68c11b24e11544e1fab0",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "formal/terminal_authorization_boundary_models.lean",
      "source_lf_sha256": "a0ac0eec152cf48147a6294c3e4c84d933b71c3032e76e19ea51e10735d954d3",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/terminal_authorization_boundary_models.lean",
      "archive_lf_sha256": "a0ac0eec152cf48147a6294c3e4c84d933b71c3032e76e19ea51e10735d954d3",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "formal_binding_manifest.md",
      "source_lf_sha256": "50b2673ad6e6ce3e8f3cba55fbcc848fac64db21600db6e8d1a9e63e96b7f915",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal_binding_manifest.md",
      "archive_lf_sha256": "50b2673ad6e6ce3e8f3cba55fbcc848fac64db21600db6e8d1a9e63e96b7f915",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "goals.yaml",
      "source_lf_sha256": "183b004161b287b4870186e5ddd75c253818a6cc846a8d4963a68ce7065a3b8a",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/goals.yaml",
      "archive_lf_sha256": "152c4e028f62066572a61a1c2feca2468a0e8670388c426114f1d2d60917bf17",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "proof_program.md",
      "source_lf_sha256": "fbd1ffe39b81da93b46b144f8b76be535514f0d58233fe20d1f1549974ab43a9",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/proof_program.md",
      "archive_lf_sha256": "e624d01a2371d6d8856a17c535ad1916abd8b1353450755c7281fe22e87b720f",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    },
    {
      "source_rel": "README.md",
      "source_lf_sha256": "8b18116c9ecab1a34827b77772cde960d49ac491bf4f37180eed42c2ad531644",
      "archive_rel": "dag/derivations/integration/recovered_sources/2026-11-06-authorization-incompleteness/README.md",
      "archive_lf_sha256": "8b18116c9ecab1a34827b77772cde960d49ac491bf4f37180eed42c2ad531644",
      "status": "IDENTICAL_LF_SHA256"
    },
    {
      "source_rel": "seal_derivation_series.md",
      "source_lf_sha256": "c5f145c39c9d1bea0eadbc6dee4337af9c6101c38e3cd4c5e4b08799c895c10a",
      "archive_rel": "atlas/archive/quantum_like_files/fsp/authorization_incompleteness/seal_derivation_series.md",
      "archive_lf_sha256": "83817ef0a12d6c1e2147115508be9a9c703f2a55f8ee58c539c6d51263f56bc3",
      "status": "ARCHIVED_WITH_RECOVERY_HEADER_OR_PATH_UPDATE"
    }
  ]
}
````````

## `evidence/auth_incompleteness_formal_replay.json`

<a id="evidence-auth-incompleteness-formal-replay-json"></a>

- sha256: `bf67b7c5fada55b04b4accc717ce5148c331a3afc7b0dafc2cf0ff61020a53cc`
- bytes: 1974

````````
{
  "authority_effect": "None",
  "carrier_candidates": {
    "candidates": [
      "AIT-DTM0",
      "AIT-PACKET4",
      "PO-022",
      "PO-023"
    ],
    "scaffold_ceiling_check": "not_rerunnable_po022_po023_sources_not_recovered",
    "unresolved_evidence": [
      "coda_university/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.md",
      "coda_university/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.md",
      "lean4/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.lean",
      "lean4/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.lean",
      "lean4/genx/lakefile.lean"
    ]
  },
  "packet": {
    "authority_effect": "None",
    "evaluation": {
      "clean_terminal_preserved": true,
      "control_only_authorization": "open_due_to_inadequate_report",
      "control_only_counterexample": {
        "first": "haltedBlank",
        "report": "stay",
        "second": "haltedMarked"
      },
      "control_only_report_adequate": false,
      "full_report_adequate": true,
      "marked_countertraces": [
        {
          "source": "runningMarked",
          "successor": "runningBlank"
        },
        {
          "source": "haltedMarked",
          "successor": "haltedBlank"
        }
      ],
      "source_claimed_pass_used": false
    },
    "formal_replay": "pass",
    "packet_id": "AIT-G3-FINITE-TRANSITION-REPLAY-V4",
    "schema_version": "coda.authorization_incompleteness.replay-packet.v1",
    "source_claimed_pass": true,
    "source_claimed_pass_used": false,
    "terminal": "open",
    "verification_status": "verified"
  },
  "elan_version": "elan 4.1.2 (58e8d545e 2025-05-26)",
  "formal_replay_toolchain": "leanprover/lean4:v4.35.0"
}
````````

## `evidence/erasure_census.json`

<a id="evidence-erasure-census-json"></a>

- sha256: `512f33e8f2c1491da25941663dd109b6b60ddc05d7c9402ed2056765e137c36f`
- bytes: 5698

````````
{
  "fano": {
    "vertices": 7,
    "triples": 7,
    "linear": true,
    "sat_count": 0,
    "punctured_6_triple_boundary": {
      "(0, 0, 0)": 5,
      "(1, 1, 1)": 5
    }
  },
  "nonlinear_5v_eq2": {
    "vertices": 5,
    "triples": 6,
    "linear": false,
    "boundary": {
      "(0, 0)": 4,
      "(1, 1)": 4
    }
  },
  "two_edge_tree_4_boundary": {
    "triples": [
      [
        0,
        1,
        4
      ],
      [
        2,
        3,
        4
      ]
    ],
    "forbidden_4_tuples": [
      [
        0,
        0,
        1,
        1
      ],
      [
        1,
        1,
        0,
        0
      ]
    ],
    "multiplicity_histogram": {
      "0": 2,
      "1": 10,
      "2": 4
    }
  },
  "ag23_analysis": {
    "ag23_vertices": 9,
    "ag23_lines": 12,
    "ag23_linear": true,
    "ag23_sat_count": 0,
    "ag23_has_7v_6e_subpatch": false,
    "single_deletion_unsat_count": 12,
    "intersecting_double_deletion_parsimonious_eq3_count": 54,
    "example_parsimonious_10_triple_patch": {
      "dropped_lines": [
        [
          0,
          1,
          2
        ],
        [
          0,
          3,
          6
        ]
      ],
      "shared_vertex": 0,
      "remaining_10_triples": [
        [
          3,
          4,
          5
        ],
        [
          6,
          7,
          8
        ],
        [
          1,
          4,
          7
        ],
        [
          2,
          5,
          8
        ],
        [
          0,
          4,
          8
        ],
        [
          1,
          5,
          6
        ],
        [
          2,
          3,
          7
        ],
        [
          0,
          5,
          7
        ],
        [
          1,
          3,
          8
        ],
        [
          2,
          4,
          6
        ]
      ],
      "boundary_li_multiplicities": {
        "(0, 0, 0)": 1,
        "(1, 1, 1)": 1
      },
      "boundary_lj_multiplicities": {
        "(0, 0, 0)": 1,
        "(1, 1, 1)": 1
      }
    },
    "parallel_double_deletion_count": 12,
    "parallel_double_deletion_sample": {
      "dropped_parallel_lines": [
        [
          0,
          1,
          2
        ],
        [
          3,
          4,
          5
        ]
      ],
      "total_sat": 12,
      "boundary_li_support": 2,
      "boundary_li_multiplicities": {
        "(0, 0, 0)": 6,
        "(1, 1, 1)": 6
      }
    }
  },
  "ternary_clone_census": {
    "total_ternary_pole_flip_invariant": 16,
    "realized": 16,
    "cases": [
      {
        "forbid_mask": 0,
        "allowed_tuples": 8,
        "num_triples": 0,
        "linear": true,
        "multiplicity": 1
      },
      {
        "forbid_mask": 1,
        "allowed_tuples": 6,
        "num_triples": 1,
        "linear": true,
        "multiplicity": 1
      },
      {
        "forbid_mask": 2,
        "allowed_tuples": 6,
        "num_triples": 8,
        "linear": true,
        "multiplicity": 5
      },
      {
        "forbid_mask": 3,
        "allowed_tuples": 4,
        "num_triples": 9,
        "linear": false,
        "multiplicity": 5
      },
      {
        "forbid_mask": 4,
        "allowed_tuples": 6,
        "num_triples": 8,
        "linear": true,
        "multiplicity": 5
      },
      {
        "forbid_mask": 5,
        "allowed_tuples": 4,
        "num_triples": 9,
        "linear": false,
        "multiplicity": 5
      },
      {
        "forbid_mask": 6,
        "allowed_tuples": 4,
        "num_triples": 16,
        "linear": true,
        "multiplicity": 25
      },
      {
        "forbid_mask": 7,
        "allowed_tuples": 2,
        "num_triples": 17,
        "linear": false,
        "multiplicity": 25
      },
      {
        "forbid_mask": 8,
        "allowed_tuples": 6,
        "num_triples": 8,
        "linear": true,
        "multiplicity": 5
      },
      {
        "forbid_mask": 9,
        "allowed_tuples": 4,
        "num_triples": 9,
        "linear": false,
        "multiplicity": 5
      },
      {
        "forbid_mask": 10,
        "allowed_tuples": 4,
        "num_triples": 16,
        "linear": true,
        "multiplicity": 25
      },
      {
        "forbid_mask": 11,
        "allowed_tuples": 2,
        "num_triples": 17,
        "linear": false,
        "multiplicity": 25
      },
      {
        "forbid_mask": 12,
        "allowed_tuples": 4,
        "num_triples": 16,
        "linear": true,
        "multiplicity": 25
      },
      {
        "forbid_mask": 13,
        "allowed_tuples": 2,
        "num_triples": 17,
        "linear": false,
        "multiplicity": 25
      },
      {
        "forbid_mask": 14,
        "allowed_tuples": 2,
        "num_triples": 24,
        "linear": true,
        "multiplicity": 125
      },
      {
        "forbid_mask": 15,
        "allowed_tuples": 0,
        "num_triples": 25,
        "linear": false,
        "multiplicity": 0
      }
    ]
  },
  "shared_first_end_two_targets": {
    "minimal_shared_first_end_occurrences": 2,
    "deterministic_sections_count": 2,
    "swap_respecting_sections_count": 0,
    "single_report_011_valid_witness_bits": [
      0,
      1
    ],
    "punctured_fano_total_models": 10,
    "punctured_fano_pole_flip_fixed_points": 0,
    "punctured_fano_boundary_ordinary_sections": 25,
    "punctured_fano_boundary_equivariant_sections": 5
  },
  "output_length_charge_stage_check": {
    "stage_word_length": 3,
    "candidate_second_ends": 8,
    "sample_query_budget": 2,
    "remaining_unqueried_candidates": 6,
    "first_unqueried_witness": [
      0,
      0,
      1
    ],
    "supplied_second_end_queries": 1,
    "max_verdict_output_length_charge": 1
  }
}
````````

## `evidence/lean_axiom_audit.json`

<a id="evidence-lean-axiom-audit-json"></a>

- sha256: `fd49bbe5e611c9ead9d034080bb85c8a68d97c6d39bad5bb6597c5cfaf1790b8`
- bytes: 47361

````````
{
  "toolchain": "leanprover/lean4:v4.33.0",
  "modules_checked": 16,
  "total_public_theorems": 470,
  "total_zero_axiom_theorems": 78,
  "total_receipt_theorems_including_private": 744,
  "total_receipt_zero_axiom_including_private": 151,
  "allowed_axioms": [
    "Quot.sound",
    "propext"
  ],
  "all_clean": true,
  "modules": {
    "Computation.WitnessedDifferenceErasure": {
      "source": "lean4/Computation/WitnessedDifferenceErasure.lean",
      "source_sha256": "a3f5e5fb19f94a0ff27f992c4ddbd5603646fa7cb5b20763db25dbb23052d262",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_difference_erasure_verification.json",
      "theorems_checked": 27,
      "all_theorems_in_receipt": 43,
      "zero_axiom_theorems": 10,
      "all_zero_axiom_in_receipt": 16,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "forget_marks": [],
        "mixedBit_iff": [],
        "mixedBit_eq_nae": [],
        "six_forces_agreement": [],
        "six_realizes_agreement": [],
        "boundary_iff": [],
        "replace_in_context": [],
        "seven_impossible": [],
        "extension_count": [],
        "allMixed_append": [
          "propext"
        ],
        "fanoPatch_iff_six": [
          "propext",
          "Quot.sound"
        ],
        "fanoComplete_unsat": [
          "propext",
          "Quot.sound"
        ],
        "mergePort_eq_of_agree": [],
        "replace_fano_in_reports": [
          "propext",
          "Quot.sound"
        ],
        "countModels_fano_compression": [
          "propext",
          "Quot.sound"
        ],
        "marked_iff_gauge": [
          "propext",
          "Quot.sound"
        ],
        "marked_sat_iff_two_colourable": [
          "propext",
          "Quot.sound"
        ],
        "marked_sat_implies_even_closed": [
          "propext",
          "Quot.sound"
        ],
        "negGadget_length": [
          "propext"
        ],
        "negGadget_forces_opposite": [
          "propext",
          "Quot.sound"
        ],
        "negGadget_satisfied_by_lift": [
          "propext",
          "Quot.sound"
        ],
        "tripleToMonotone_length": [
          "propext"
        ],
        "signedToMonotone_length": [
          "propext",
          "Quot.sound"
        ],
        "signed_nae_iff_monotone_mixed": [
          "propext",
          "Quot.sound"
        ],
        "local_machine_iff_monotone_mixed": [
          "propext",
          "Quot.sound"
        ],
        "negGadget_eq_ofFn": [
          "propext"
        ],
        "negGadget_uniform_and_linear": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.DifferencePatchAlgebra": {
      "source": "lean4/Computation/DifferencePatchAlgebra.lean",
      "source_sha256": "75072881bd8b60adeed2d248bb70ad0a3de304dcb2f44f38e06fcb7714acee96",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_difference_patch_algebra_verification.json",
      "theorems_checked": 15,
      "all_theorems_in_receipt": 27,
      "zero_axiom_theorems": 4,
      "all_zero_axiom_in_receipt": 7,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "mixed_flip": [],
        "allMixed_flip": [],
        "boundaryRealized_poleFlip_invariant": [
          "propext"
        ],
        "splitNae_mono": [
          "propext",
          "Quot.sound"
        ],
        "splitNae_vars_lt": [
          "propext",
          "Quot.sound"
        ],
        "splitNae_spec": [
          "propext",
          "Quot.sound"
        ],
        "antipodalLits_maxVarLt": [
          "propext",
          "Quot.sound"
        ],
        "chainSplits_spec": [
          "propext",
          "Quot.sound"
        ],
        "decode_encodeMonoPort": [
          "propext",
          "Quot.sound"
        ],
        "poleFlip_invariant_boundaryRealized": [
          "propext",
          "Quot.sound"
        ],
        "boundary_relation_classification": [
          "propext",
          "Quot.sound"
        ],
        "eq2NonLinear_boundary_iff": [
          "propext"
        ],
        "eq2NonLinear_count": [],
        "twoEdgeTree_boundary_iff": [
          "propext"
        ],
        "twoEdgeTree_count_histogram": []
      }
    },
    "Computation.LocalReplacementObstructions": {
      "source": "lean4/Computation/LocalReplacementObstructions.lean",
      "source_sha256": "2c9ce1f618a4105d06c1e0426bb6231b6505ebdd31e1e8a7fea76adffc0d924d",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_local_replacement_obstructions_verification.json",
      "theorems_checked": 17,
      "all_theorems_in_receipt": 31,
      "zero_axiom_theorems": 7,
      "all_zero_axiom_in_receipt": 9,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "k5Check_false": [],
        "k5_unsat": [
          "propext"
        ],
        "ag23_uniform_and_linear": [
          "propext"
        ],
        "ag23_no_7v_6e_subpatch": [
          "propext"
        ],
        "ten_forces_agreement": [],
        "ten_realizes_agreement": [],
        "ten_boundary_iff": [],
        "ten_interior_unique": [],
        "ten_extension_count": [],
        "ag23_eleven_impossible": [],
        "ag23_unsat": [
          "propext"
        ],
        "countModels_ten_parsimonious": [
          "propext",
          "Quot.sound"
        ],
        "hyperforest_distinct_ports": [
          "propext"
        ],
        "hyperforest_three_boundary_transparent": [
          "propext",
          "Quot.sound"
        ],
        "hyperforest_sat": [
          "propext",
          "Quot.sound"
        ],
        "hyperforest_forces_no_binary_relation": [
          "propext",
          "Quot.sound"
        ],
        "hyperforest_forces_no_nonedge_ternary_relation": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.ErasureCountingAndBarriers": {
      "source": "lean4/Computation/ErasureCountingAndBarriers.lean",
      "source_sha256": "993c6ff3ab8d80980b7ae3f84b6e9abecf054e5b1825ce79f386fc6faba918ee",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_erasure_counting_and_barriers_verification.json",
      "theorems_checked": 17,
      "all_theorems_in_receipt": 21,
      "zero_axiom_theorems": 1,
      "all_zero_axiom_in_receipt": 2,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "flipVec_invol": [
          "propext"
        ],
        "flipVec_length": [
          "propext"
        ],
        "flipVec_ne_self_of_nonempty": [],
        "evalList_flipVec": [
          "propext"
        ],
        "checkAllMixed_flipVec": [
          "propext"
        ],
        "allBitsHead_length": [
          "propext",
          "Quot.sound"
        ],
        "allBitsHead_nodup": [
          "propext",
          "Quot.sound"
        ],
        "flipVec_mem_allBitsHead": [
          "propext",
          "Quot.sound"
        ],
        "allBitsHead_map_flip": [
          "propext",
          "Quot.sound"
        ],
        "totalCountHead_eq_two_mul_halfCount": [
          "propext",
          "Quot.sound"
        ],
        "totalCountHead_mod_two_zero": [
          "propext",
          "Quot.sound"
        ],
        "signed_sum_vanishes": [
          "propext",
          "Quot.sound"
        ],
        "mod2_blindness_countermodel": [
          "propext"
        ],
        "mod5_blindness_countermodel": [
          "propext"
        ],
        "ag23Ten_halfCount_one": [
          "propext"
        ],
        "hypertree_small_counts": [
          "propext"
        ],
        "fano_unsealed_interior_breaks_mod5": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.CostModelIndependence": {
      "source": "lean4/Computation/CostModelIndependence.lean",
      "source_sha256": "ad74e7d71fcfef5a54151bce2e4a0f70a1037b8ab5ea52e7285ece9c654576f2",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_cost_model_independence_verification.json",
      "theorems_checked": 23,
      "all_theorems_in_receipt": 32,
      "zero_axiom_theorems": 0,
      "all_zero_axiom_in_receipt": 1,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "factor2_pairPos": [
          "propext",
          "Quot.sound"
        ],
        "fst_factor2_lt": [
          "propext",
          "Quot.sound"
        ],
        "snd_factor2_lt": [
          "propext",
          "Quot.sound"
        ],
        "decode_encodeWord": [
          "propext",
          "Quot.sound"
        ],
        "evalWithLog_size_law": [
          "propext",
          "Quot.sound"
        ],
        "queries_le_budget": [
          "propext",
          "Quot.sound"
        ],
        "evalWithLog_agree": [
          "propext",
          "Quot.sound"
        ],
        "searchLang_in_NP": [
          "propext",
          "Quot.sound"
        ],
        "decode_encodeOProg": [
          "propext",
          "Quot.sound"
        ],
        "firstUnqueried_some": [
          "propext",
          "Quot.sound"
        ],
        "stage_len_lt_succ": [
          "propext",
          "Quot.sound"
        ],
        "stage_len_mono": [
          "propext",
          "Quot.sound"
        ],
        "stage_len_gt_index": [
          "propext",
          "Quot.sound"
        ],
        "stage_pos_subset": [
          "propext",
          "Quot.sound"
        ],
        "stage_pos_mono": [
          "propext",
          "Quot.sound"
        ],
        "stage_new_ge": [
          "propext",
          "Quot.sound"
        ],
        "stage_pos_lt_bound": [
          "propext",
          "Quot.sound"
        ],
        "stage_stable_below": [
          "propext",
          "Quot.sound"
        ],
        "diagOracle_eq_stage": [
          "propext",
          "Quot.sound"
        ],
        "no_oprog_decides_diag": [
          "propext",
          "Quot.sound"
        ],
        "searchLang_not_in_P_diag": [
          "propext",
          "Quot.sound"
        ],
        "diag_not_PEqualsNP": [
          "propext",
          "Quot.sound"
        ],
        "pequalsnp_independent_of_costmodel_laws": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.ParsimoniousPatchAlgebra": {
      "source": "lean4/Computation/ParsimoniousPatchAlgebra.lean",
      "source_sha256": "41161dc6000d9cf8f858a81e97b8ed1cd6ddc7cd1db71886536c7d55f73997c9",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_parsimonious_patch_algebra_verification.json",
      "theorems_checked": 27,
      "all_theorems_in_receipt": 43,
      "zero_axiom_theorems": 4,
      "all_zero_axiom_in_receipt": 7,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "shareAtMostOne_of_subset_singleton": [
          "propext",
          "Quot.sound"
        ],
        "shareAtMostOne_of_disjoint": [
          "propext"
        ],
        "ag23TenFin_strictlyLinear": [
          "propext",
          "Quot.sound"
        ],
        "uniform3_mapReport": [],
        "shareAtMostOne_mapReport": [
          "propext"
        ],
        "strictlyLinear_map": [
          "propext",
          "Quot.sound"
        ],
        "ag23TenFin_allMixed_iff": [
          "propext",
          "Quot.sound"
        ],
        "ternaryPatch27_strictlyLinear_all16": [
          "propext",
          "Quot.sound"
        ],
        "ternaryPatch27_exact_one": [
          "propext",
          "Quot.sound"
        ],
        "relOr3_flip": [],
        "relOr3_eq_anchor_iff": [],
        "detGate_iff": [],
        "chainPortMap_injective": [
          "propext",
          "Quot.sound"
        ],
        "compileLinear_strictlyLinear": [
          "propext",
          "Quot.sound"
        ],
        "compileLinear_allMixed_iff": [
          "propext",
          "Quot.sound"
        ],
        "mem_allSplitVars": [
          "propext",
          "Quot.sound"
        ],
        "antipodalSplitClauses_distinct": [
          "propext",
          "Quot.sound"
        ],
        "antipodalSplitClauses_iff": [
          "propext",
          "Quot.sound"
        ],
        "mem_allVecs": [
          "propext",
          "Quot.sound"
        ],
        "allSumPorts_nodup": [
          "propext",
          "Quot.sound"
        ],
        "mem_allSumPorts": [
          "propext",
          "Quot.sound"
        ],
        "allSplitVars_nodup": [
          "propext",
          "Quot.sound"
        ],
        "allChainPorts_nodup": [
          "propext",
          "Quot.sound"
        ],
        "mem_allChainPorts": [
          "propext",
          "Quot.sound"
        ],
        "arbitrary_arity_linear_parsimonious": [
          "propext",
          "Quot.sound"
        ],
        "linearParsimoniousRealized_iff_fin": [
          "propext",
          "Quot.sound"
        ],
        "arbitrary_arity_linear_parsimonious_fin": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.FanoRetractionAndMatchgates": {
      "source": "lean4/Computation/FanoRetractionAndMatchgates.lean",
      "source_sha256": "ac101cbb2ef279090e675ad8a6053ea53c302ca577d3c9bcd6cf732e2d79ca2d",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_fano_retraction_and_matchgates_verification.json",
      "theorems_checked": 34,
      "all_theorems_in_receipt": 39,
      "zero_axiom_theorems": 13,
      "all_zero_axiom_in_receipt": 15,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "encoder_spec": [
          "propext"
        ],
        "reduces_iff_inP": [
          "propext",
          "Quot.sound"
        ],
        "universality_iff_pequalsnp": [
          "propext",
          "Quot.sound"
        ],
        "canonical_present_line": [],
        "present_line_iff": [
          "propext"
        ],
        "all_rows_lift_iff": [
          "propext"
        ],
        "present_line_count": [],
        "three_rotations": [],
        "fixed_readout_weight": [
          "propext"
        ],
        "total_rotated_count": [
          "propext"
        ],
        "exchange_global_flip": [],
        "section_and_failed_sign_descent": [],
        "no_binary_exchange_factor": [
          "Quot.sound"
        ],
        "odd_fibre_survives_signs": [
          "propext",
          "Quot.sound"
        ],
        "walsh_nae_table": [],
        "wire_is_weighted_equality": [],
        "crossing_residuals": [],
        "crossing_and_correction": [],
        "closed_cancellation": [],
        "unit_crossing_algebra": [],
        "double_crossing_cancels_in_any_closure": [
          "Quot.sound"
        ],
        "crossing_fan_two_terms": [
          "propext",
          "Quot.sound"
        ],
        "planarFanChords_length": [
          "propext"
        ],
        "planarFanChords_planar_noncrossing": [
          "propext",
          "Quot.sound"
        ],
        "phasedWire_parallel_pfaffian_zero": [],
        "planar_fan_ordinary_and_fermionic": [
          "propext",
          "Quot.sound"
        ],
        "disjoint_crossings_closure": [
          "propext",
          "Quot.sound"
        ],
        "disjoint_two_crossings_normalizations": [],
        "chainLinkTuples_length": [
          "propext",
          "Quot.sound"
        ],
        "chainRelReadouts_length": [
          "propext",
          "Quot.sound"
        ],
        "easy_chain_linear_witness": [
          "propext",
          "Quot.sound"
        ],
        "chainRelReadouts_legal": [
          "propext",
          "Quot.sound"
        ],
        "affine_subspace_chain_card_le": [
          "propext",
          "Quot.sound"
        ],
        "easy_chain_affine_cover_lower_bound": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.ReplacementCostAndReversalBarrier": {
      "source": "lean4/Computation/ReplacementCostAndReversalBarrier.lean",
      "source_sha256": "8e027e800dd43a4791501cf31d15a8d7ced0f9ba62ea3c22b1a638b1ed8f3d28",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_replacement_cost_and_reversal_barrier_verification.json",
      "theorems_checked": 26,
      "all_theorems_in_receipt": 51,
      "zero_axiom_theorems": 3,
      "all_zero_axiom_in_receipt": 3,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "singleEdge_support_vs_count": [],
        "supportDeriv_sound": [
          "propext",
          "Quot.sound"
        ],
        "supportDeriv_refutation_sound": [
          "propext",
          "Quot.sound"
        ],
        "countDeriv_sound": [
          "propext",
          "Quot.sound"
        ],
        "countDeriv_refutation_sound": [
          "propext",
          "Quot.sound"
        ],
        "supportDeriv_local": [
          "propext",
          "Quot.sound"
        ],
        "singleEdge_two_system_fixture": [
          "propext"
        ],
        "supportDeriv_hyperforest_le3_trivial": [
          "propext",
          "Quot.sound"
        ],
        "fano_support_refutation": [
          "propext",
          "Quot.sound"
        ],
        "empty_context_counts": [
          "propext"
        ],
        "chain_route": [
          "propext"
        ],
        "hub_flip_cost": [
          "propext"
        ],
        "hub_sum": [
          "propext",
          "Quot.sound"
        ],
        "star_peak": [
          "propext",
          "Quot.sound"
        ],
        "totalDefect_append": [
          "propext"
        ],
        "chainAssembly_length": [
          "propext",
          "Quot.sound"
        ],
        "chainPoleVal_complement": [],
        "flipWalk_trans": [],
        "chain_reversal_peak_le_two": [
          "propext",
          "Quot.sound"
        ],
        "cross_edge_has_defect": [
          "propext",
          "Quot.sound"
        ],
        "graphDefect_ge_cutSize": [
          "propext",
          "Quot.sound"
        ],
        "graph_discrete_ivt": [
          "propext",
          "Quot.sound"
        ],
        "graph_expander_reversal_barrier": [
          "propext",
          "Quot.sound"
        ],
        "petersen_3regular": [
          "propext"
        ],
        "petersen_bisection_ge_five": [
          "propext",
          "Quot.sound"
        ],
        "petersen_reversal_barrier": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.WitnessedOccurrenceCost": {
      "source": "lean4/Computation/WitnessedOccurrenceCost.lean",
      "source_sha256": "e5feda2fd49d7ada98cece79b0f7b1b60a4c530470a117076e8c104a307452ef",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_occurrence_cost_verification.json",
      "theorems_checked": 22,
      "all_theorems_in_receipt": 22,
      "zero_axiom_theorems": 11,
      "all_zero_axiom_in_receipt": 11,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "accepted_pair_settles_first_end": [],
        "eraseRelSecondEnd_in_NP": [],
        "pequalsnp_iff_second_end_erasure": [],
        "pequalsnp_iff_paired_second_end_erasure": [],
        "fnModel_charge_eq_output_length": [
          "propext",
          "Quot.sound"
        ],
        "fnModel_inP_iff_decidablePred": [
          "propext",
          "Quot.sound"
        ],
        "fnModel_np_iff_decidablePred": [
          "propext",
          "Quot.sound"
        ],
        "fnModel_retains_distinct_occurrences_and_opposite_verdicts": [
          "propext",
          "Quot.sound"
        ],
        "oOutLenModel_charge_eq_output_length": [
          "propext",
          "Quot.sound"
        ],
        "querySameLen_single_query_on_supplied_second_end": [
          "propext",
          "Quot.sound"
        ],
        "searchLang_in_NP_outLen": [
          "propext",
          "Quot.sound"
        ],
        "no_oprog_decides_diag_outLen": [
          "propext",
          "Quot.sound"
        ],
        "searchLang_not_in_P_diag_outLen": [
          "propext",
          "Quot.sound"
        ],
        "diag_outLen_not_PEqualsNP": [
          "propext",
          "Quot.sound"
        ],
        "grammar_vs_output_length_charge_separation": [
          "propext",
          "Quot.sound"
        ],
        "section_exists_on_shared_first_end": [],
        "no_section_on_two_fibre_respects_swap": [],
        "no_section_respects_swap": [],
        "no_section_fixed_by_swap": [],
        "shared_first_end_two_targets": [],
        "fano_two_witness_shared_first_end": [],
        "fano_boundary_projection_equivariant_sections": []
      }
    },
    "Computation.LinearMachineCompiler": {
      "source": "lean4/Computation/LinearMachineCompiler.lean",
      "source_sha256": "ee6115cb0c98377da41e78c64851cf686bd3eb5161c353de9eaafc9c96e443d5",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_linear_machine_compiler_verification.json",
      "theorems_checked": 20,
      "all_theorems_in_receipt": 27,
      "zero_axiom_theorems": 0,
      "all_zero_axiom_in_receipt": 3,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "mem_allFinLinVars": [
          "propext",
          "Quot.sound"
        ],
        "allFinLinVars_length": [
          "propext",
          "Quot.sound"
        ],
        "refEqClauses_distinct": [
          "propext"
        ],
        "refEqClauses_iff": [
          "propext",
          "Quot.sound"
        ],
        "chainDistinct_length": [
          "propext",
          "Quot.sound"
        ],
        "chainDistinct_distinct": [
          "propext",
          "Quot.sound"
        ],
        "topClauseDistinct_distinct": [
          "propext",
          "Quot.sound"
        ],
        "le_maxClauseLen": [
          "propext"
        ],
        "cnfToDistinctSigned_distinct": [
          "propext",
          "Quot.sound"
        ],
        "cnfToDistinctSigned_length": [
          "propext",
          "Quot.sound"
        ],
        "cnfToDistinctSigned_iff": [
          "propext",
          "Quot.sound"
        ],
        "compileLinear_length": [
          "propext",
          "Quot.sound"
        ],
        "cnfToLinearMonotone_strictlyLinear": [
          "propext",
          "Quot.sound"
        ],
        "cnfToLinearMonotone_iff": [
          "propext",
          "Quot.sound"
        ],
        "cnfToLinearMonotone_length": [
          "propext",
          "Quot.sound"
        ],
        "mem_allBoundedTableauVars": [
          "propext",
          "Quot.sound"
        ],
        "allBoundedTableauVars_length": [
          "propext",
          "Quot.sound"
        ],
        "boundedFormula_iff": [
          "propext",
          "Quot.sound"
        ],
        "boundedFormula_size": [
          "propext",
          "Quot.sound"
        ],
        "local_machine_to_strictly_linear_monotone": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.OracleTapeBGS": {
      "source": "lean4/Computation/OracleTapeBGS.lean",
      "source_sha256": "c249f5194c4335e0dfabc53e86979e747f7a1f64f1d9004dea4e4da1444c28a3",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_oracle_tape_bgs_verification.json",
      "theorems_checked": 37,
      "all_theorems_in_receipt": 93,
      "zero_axiom_theorems": 0,
      "all_zero_axiom_in_receipt": 24,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "otmSeg_trans": [
          "propext",
          "Quot.sound"
        ],
        "otmSeg_to_run": [
          "propext",
          "Quot.sound"
        ],
        "otmTrace_steps_le": [
          "propext",
          "Quot.sound"
        ],
        "otmRun_trace": [
          "propext",
          "Quot.sound"
        ],
        "otmTrace_agree": [
          "Quot.sound"
        ],
        "standardP_subset_oracleP": [
          "propext"
        ],
        "standardNP_subset_oracleNP": [
          "propext"
        ],
        "oracleP_empty_iff_standardP": [
          "propext"
        ],
        "oracleNP_empty_iff_standardNP": [
          "propext"
        ],
        "oraclePEqualsNP_empty_iff": [
          "propext"
        ],
        "matchActive_tpair": [
          "propext",
          "Quot.sound"
        ],
        "searchVerifier_in_OracleP": [
          "propext",
          "Quot.sound"
        ],
        "searchLang_in_OracleNP": [
          "propext",
          "Quot.sound"
        ],
        "decode_encodeNatList": [
          "propext",
          "Quot.sound"
        ],
        "decode_encodeInstr": [
          "propext",
          "Quot.sound"
        ],
        "decodeSpec_encodeSpec": [
          "propext",
          "Quot.sound"
        ],
        "prev_lt_diagLength": [
          "propext",
          "Quot.sound"
        ],
        "poly_lt_two_pow_diagLength": [
          "propext",
          "Quot.sound"
        ],
        "bgsOracle_eq_stage": [
          "propext",
          "Quot.sound"
        ],
        "no_otm_decides_bgs": [
          "propext",
          "Quot.sound"
        ],
        "bgs_separating_oracle": [
          "propext",
          "Quot.sound"
        ],
        "otmTrace_query_len_bound": [
          "propext",
          "Quot.sound"
        ],
        "otmTrace_init_query_len_lt": [
          "propext",
          "Quot.sound"
        ],
        "encode_decodeWord": [
          "propext",
          "Quot.sound"
        ],
        "mem_wordsOfLen_iff": [
          "propext",
          "Quot.sound"
        ],
        "mem_wordsUpTo_iff": [
          "propext",
          "Quot.sound"
        ],
        "decodeNPSpec_encodeNPSpec": [
          "propext",
          "Quot.sound"
        ],
        "verifier_budget_le_npStepBound": [
          "propext",
          "Quot.sound"
        ],
        "collapseQueryWord_len_gt": [
          "propext",
          "Quot.sound"
        ],
        "bgsCollapseFuel_stabilize": [
          "propext",
          "Quot.sound"
        ],
        "bgsCollapseOracle_query": [
          "propext",
          "Quot.sound"
        ],
        "oracleP_of_cleanQuery": [
          "propext",
          "Quot.sound"
        ],
        "collapseQueryClean_out": [
          "propext",
          "Quot.sound"
        ],
        "collapseQueryClean_poly": [
          "propext",
          "Quot.sound"
        ],
        "collapseQueryClean_out_len": [
          "propext",
          "Quot.sound"
        ],
        "bgs_collapsing_oracle": [
          "propext",
          "Quot.sound"
        ],
        "bgs_full_relativization": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.CountDerivLowerBounds": {
      "source": "lean4/Computation/CountDerivLowerBounds.lean",
      "source_sha256": "bc088b9b402af87c4af1d192016ea614427e132dee5ff201a0bf93ac509ded26",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_count_deriv_lower_bounds_verification.json",
      "theorems_checked": 54,
      "all_theorems_in_receipt": 97,
      "zero_axiom_theorems": 4,
      "all_zero_axiom_in_receipt": 14,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "nodup_subset_length": [
          "propext",
          "Quot.sound"
        ],
        "countDeriv_ports_le_peakArity": [
          "propext"
        ],
        "countDeriv_pow_ports_le_totalEntries": [
          "propext",
          "Quot.sound"
        ],
        "countDeriv_local": [
          "propext",
          "Quot.sound"
        ],
        "ContractionDeriv.ports_eq": [
          "propext"
        ],
        "ContractionDeriv.leaves_nodup": [
          "propext",
          "Quot.sound"
        ],
        "absorbedWeight_append": [
          "propext"
        ],
        "absorbedWeight_upd_unused": [
          "propext"
        ],
        "ContractionDeriv.port_origin": [
          "propext",
          "Quot.sound"
        ],
        "ContractionDeriv.elim_closed": [
          "propext"
        ],
        "ContractionDeriv.elimVars_nodup_and_disjoint": [
          "propext",
          "Quot.sound"
        ],
        "contractionDeriv_eval_eq_marginal": [
          "propext",
          "Quot.sound"
        ],
        "double_projection_guard_and_overcount_witness": [
          "propext",
          "Quot.sound"
        ],
        "shared_port_mem_ports": [
          "propext",
          "Quot.sound"
        ],
        "contraction_balanced_subtree": [
          "propext",
          "Quot.sound"
        ],
        "contraction_lower_bound_of_balanced_boundary": [
          "propext",
          "Quot.sound"
        ],
        "ag23Ten_interior_connected": [
          "propext",
          "Quot.sound"
        ],
        "graphPortNat_injective": [
          "propext",
          "Quot.sound"
        ],
        "graphAssemblyNat_length": [
          "propext",
          "Quot.sound"
        ],
        "graphAssemblyNat_get": [
          "propext",
          "Quot.sound"
        ],
        "graphAssembly_balanced_boundary_from_cut": [
          "propext",
          "Quot.sound"
        ],
        "chainBlockCountDeriv_eval": [
          "propext",
          "Quot.sound"
        ],
        "chain_countDeriv_bounded_arity": [
          "propext",
          "Quot.sound"
        ],
        "finSum_congr": [],
        "finSum_zero": [],
        "finSum_add": [
          "propext",
          "Quot.sound"
        ],
        "finSum_mul_left": [
          "propext"
        ],
        "finSum_mul_right": [
          "propext"
        ],
        "finSum_swap": [
          "propext",
          "Quot.sound"
        ],
        "finSum_delta": [
          "propext",
          "Quot.sound"
        ],
        "hasFactorRank_mul": [
          "propext",
          "Quot.sound"
        ],
        "hasFactorRank_project_left": [
          "propext",
          "Quot.sound"
        ],
        "hasFactorRank_project_right": [
          "propext",
          "Quot.sound"
        ],
        "int_linear_dep_of_lt": [
          "propext",
          "Quot.sound"
        ],
        "identity_factor_rank_ge": [
          "propext",
          "Quot.sound"
        ],
        "bitsOfFin_finOfBits": [
          "propext",
          "Quot.sound"
        ],
        "bitsOfFin_injective": [
          "propext",
          "Quot.sound"
        ],
        "eqAssign_eq_true_iff": [
          "propext",
          "Quot.sound"
        ],
        "parallel_eq_factor_rank_ge_two_pow": [
          "propext",
          "Quot.sound"
        ],
        "countDeriv_factorRank_le_left": [
          "propext",
          "Quot.sound"
        ],
        "countDeriv_factorRank_le_right": [
          "propext",
          "Quot.sound"
        ],
        "parallel_eq_countDeriv_ports_ge": [
          "propext",
          "Quot.sound"
        ],
        "sigmaNat_zero": [],
        "sigmaNat_eq_false_iff": [
          "propext",
          "Quot.sound"
        ],
        "sigmaNat_add": [
          "propext",
          "Quot.sound"
        ],
        "sigmaNat_mul": [
          "propext",
          "Quot.sound"
        ],
        "shadow_ports": [
          "propext"
        ],
        "shadow_peakArity": [
          "propext"
        ],
        "shadow_totalEntries": [
          "propext"
        ],
        "shadow_supportToCountDeriv": [
          "propext"
        ],
        "supportToCountDeriv_costs": [
          "propext"
        ],
        "countDeriv_shadow_eval": [
          "propext",
          "Quot.sound"
        ],
        "countDeriv_zero_refutation_iff_support_refutation": [
          "propext",
          "Quot.sound"
        ],
        "signed_addition_breaks_shadow": []
      }
    },
    "Computation.ExplicitExpanderFamily": {
      "source": "lean4/Computation/ExplicitExpanderFamily.lean",
      "source_sha256": "34dfcb44100996e208b3cae778beb351da07cc7e7a7f1e946295bafff247cff4",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_explicit_expander_family_verification.json",
      "theorems_checked": 61,
      "all_theorems_in_receipt": 89,
      "zero_axiom_theorems": 16,
      "all_zero_axiom_in_receipt": 24,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "finSum_bijection": [
          "propext",
          "Quot.sound"
        ],
        "finSum_const": [
          "propext",
          "Quot.sound"
        ],
        "finSum_sub": [
          "propext",
          "Quot.sound"
        ],
        "finSum_nonneg": [
          "propext",
          "Quot.sound"
        ],
        "finSum_le_finSum": [
          "propext",
          "Quot.sound"
        ],
        "finSum_eq_zero_of_nonneg": [
          "propext",
          "Quot.sound"
        ],
        "finSum_prod_pair": [
          "propext",
          "Quot.sound"
        ],
        "finSum_pair_bijection": [
          "propext",
          "Quot.sound"
        ],
        "normSq_nonneg": [
          "propext",
          "Quot.sound"
        ],
        "inner_comm": [
          "propext"
        ],
        "inner_add_left": [
          "propext",
          "Quot.sound"
        ],
        "inner_add_right": [
          "propext",
          "Quot.sound"
        ],
        "inner_sub_left": [
          "propext",
          "Quot.sound"
        ],
        "inner_mul_left": [
          "propext"
        ],
        "inner_mul_right": [
          "propext"
        ],
        "normSq_scale": [
          "propext"
        ],
        "normSq_add": [
          "propext",
          "Quot.sound"
        ],
        "normSq_sub": [
          "propext",
          "Quot.sound"
        ],
        "cauchy_schwarz": [
          "propext",
          "Quot.sound"
        ],
        "sq_finSum_le": [
          "propext",
          "Quot.sound"
        ],
        "weighted_sum_normSq_le": [
          "propext",
          "Quot.sound"
        ],
        "rot_double_sum_inv": [
          "propext",
          "Quot.sound"
        ],
        "adjOp_sum": [
          "propext",
          "Quot.sound"
        ],
        "adjOp_symm": [
          "propext",
          "Quot.sound"
        ],
        "adjOp_contraction": [
          "propext",
          "Quot.sound"
        ],
        "spectralBound_mono": [
          "propext",
          "Quot.sound"
        ],
        "edgesOfRot_length": [
          "propext"
        ],
        "edgesOfRot_degree_le": [
          "propext",
          "Quot.sound"
        ],
        "cheeger_cutSize_ge": [
          "propext",
          "Quot.sound"
        ],
        "adjOp_rotCube": [
          "propext",
          "Quot.sound"
        ],
        "spectralBound_cube": [
          "propext",
          "Quot.sound"
        ],
        "spectralBound_zigzag": [
          "propext",
          "Quot.sound"
        ],
        "zero_add": [],
        "neg_add": [],
        "add_cancel_left": [],
        "neg_neg": [],
        "sub_sub_self": [],
        "sub_eq_zero_iff": [],
        "mul_zero": [],
        "mul_neg": [],
        "mul_sub": [],
        "sub_mul": [],
        "sub_add_cancel": [],
        "add_sub_cancel": [],
        "sub_sub_cancel": [],
        "affineFieldGraph_spectralBound": [
          "propext",
          "Quot.sound"
        ],
        "adjOp_rotSq": [
          "propext",
          "Quot.sound"
        ],
        "spectralBound_sq": [
          "propext",
          "Quot.sound"
        ],
        "spectralBound_rotCastV": [],
        "baseH2_spectral": [
          "propext",
          "Quot.sound"
        ],
        "baseH1_spectral": [
          "propext",
          "Quot.sound"
        ],
        "baseB_spectral": [
          "propext",
          "Quot.sound"
        ],
        "baseH4_spectral": [
          "propext",
          "Quot.sound"
        ],
        "expanderN_pos": [],
        "expanderN_ge_base": [],
        "expanderG_spectralBound": [
          "propext",
          "Quot.sound"
        ],
        "expanderG_bounded_degree": [
          "propext",
          "Quot.sound"
        ],
        "expanderG_bisection_linear": [
          "propext",
          "Quot.sound"
        ],
        "expanderG_balanced16_linear": [
          "propext",
          "Quot.sound"
        ],
        "infinite_bounded_degree_expander_reversal_barrier": [
          "propext",
          "Quot.sound"
        ],
        "expander_contraction_lower_bound": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.ShortcutsAndQuantitativeErasure": {
      "source": "lean4/Computation/ShortcutsAndQuantitativeErasure.lean",
      "source_sha256": "af8e41151d60d8c4ceda05945d92cba35ce8baea64c73bb4287053934c643926",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_shortcuts_and_quantitative_erasure_verification.json",
      "theorems_checked": 36,
      "all_theorems_in_receipt": 49,
      "zero_axiom_theorems": 3,
      "all_zero_axiom_in_receipt": 6,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "compRep_idem": [],
        "compRep_edge_eq": [
          "propext"
        ],
        "compRep_universal": [
          "propext"
        ],
        "compRoots_nodup": [
          "propext",
          "Quot.sound"
        ],
        "compRep_mem_compRoots": [
          "propext"
        ],
        "allMixed_edgeBlockReports_iff": [
          "propext",
          "Quot.sound"
        ],
        "allMixed_graphAssembly_iff": [
          "propext",
          "Quot.sound"
        ],
        "allBoolLists_length": [
          "propext",
          "Quot.sound"
        ],
        "allBoolLists_elem_len": [
          "propext",
          "Quot.sound"
        ],
        "mem_allBoolLists": [
          "propext",
          "Quot.sound"
        ],
        "allBoolLists_nodup": [
          "propext",
          "Quot.sound"
        ],
        "graphAssembly_models_count_eq_two_pow_components": [
          "propext",
          "Quot.sound"
        ],
        "numComponents_eq_one_of_positive_cuts": [
          "propext",
          "Quot.sound"
        ],
        "connected_graphAssembly_two_models": [
          "propext",
          "Quot.sound"
        ],
        "expanderG_shortcut_beside_contraction": [
          "propext",
          "Quot.sound"
        ],
        "triangleParityConflict_unsat": [
          "propext",
          "Quot.sound"
        ],
        "parallel_eq_compact_and_bit_flip_sensitive": [
          "propext",
          "Quot.sound"
        ],
        "marked_iff_edge_neq": [],
        "partiallyMarkedSat_iff_exists_completion": [
          "propext",
          "Quot.sound"
        ],
        "buildAdjLists_work": [
          "propext",
          "Quot.sound"
        ],
        "mem_buildAdjLists_iff": [
          "propext",
          "Quot.sound"
        ],
        "bipartiteAdjCheck_spec": [
          "propext",
          "Quot.sound"
        ],
        "solvePartialErasure_spec": [
          "propext",
          "Quot.sound"
        ],
        "quantitative_erasure_regimes": [
          "propext",
          "Quot.sound"
        ],
        "functional_closure_lookup_depth_counterexample": [],
        "SizedArr.replicate_toFn": [
          "propext",
          "Quot.sound"
        ],
        "SizedArr.set_toFn": [
          "propext",
          "Quot.sound"
        ],
        "buildAdjArr_spec": [
          "propext",
          "Quot.sound"
        ],
        "scanAdjNeighborsArr_refines": [
          "propext",
          "Quot.sound"
        ],
        "bfsQueueLoopArr_refines": [
          "propext",
          "Quot.sound"
        ],
        "bfsSweepVerticesArr_refines": [
          "propext",
          "Quot.sound"
        ],
        "checkEdgesArr_spec": [
          "propext",
          "Quot.sound"
        ],
        "bipartiteAdjCheckArr_spec": [
          "propext",
          "Quot.sound"
        ],
        "buildSuppliedEdges_spec": [
          "propext",
          "Quot.sound"
        ],
        "solvePartialErasureArr_spec": [
          "propext",
          "Quot.sound"
        ],
        "quantitative_erasure_regimes_arr": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.SparseCountingCompiler": {
      "source": "lean4/Computation/SparseCountingCompiler.lean",
      "source_sha256": "2db250455cfed462fc2a1876140f9d8e5e34c1cf133552e24e920cad0193dba8",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_sparse_counting_compiler_verification.json",
      "theorems_checked": 41,
      "all_theorems_in_receipt": 63,
      "zero_axiom_theorems": 0,
      "all_zero_axiom_in_receipt": 6,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "allAssigns_outside_false": [
          "propext",
          "Quot.sound"
        ],
        "mem_allAssigns_of_supp": [
          "propext",
          "Quot.sound"
        ],
        "mem_allAssigns_total": [
          "propext",
          "Quot.sound"
        ],
        "allAssigns_nodup": [
          "propext",
          "Quot.sound"
        ],
        "filter_length_eq_of_bij_eqb": [
          "propext",
          "Quot.sound"
        ],
        "filter_length_eq_two_mul_of_pole_bij": [
          "propext",
          "Quot.sound"
        ],
        "unpinned_count_even_on_nonempty": [
          "propext",
          "Quot.sound"
        ],
        "unpinned_count_empty_le_one": [
          "propext"
        ],
        "x_or_y_three_models_unpinned_impossible": [
          "propext",
          "Quot.sound"
        ],
        "finLinWire_unused_flag_doubles_witness": [
          "propext",
          "Quot.sound"
        ],
        "mem_allSparseWires": [
          "propext",
          "Quot.sound"
        ],
        "allSparseWires_length": [
          "propext",
          "Quot.sound"
        ],
        "allSparseWires_nodup": [
          "propext",
          "Quot.sound"
        ],
        "sparseRefEqClauses_distinct": [
          "propext"
        ],
        "sparseRefEqClauses_iff": [
          "propext",
          "Quot.sound"
        ],
        "sparseClauseDetClauses_distinct": [
          "propext",
          "Quot.sound"
        ],
        "sparseClauseDetClauses_length": [
          "propext",
          "Quot.sound"
        ],
        "sparseClauseDetClauses_iff": [
          "propext",
          "Quot.sound"
        ],
        "cnfToSparseDetSigned_distinct": [
          "propext",
          "Quot.sound"
        ],
        "cnfToSparseDetSigned_length": [
          "propext",
          "Quot.sound"
        ],
        "cnfToSparseDetSigned_iff": [
          "propext",
          "Quot.sound"
        ],
        "occIndices_nodup": [
          "propext",
          "Quot.sound"
        ],
        "mem_occIndices_iff": [
          "propext"
        ],
        "occRank_inj": [
          "propext",
          "Quot.sound"
        ],
        "mem_allSparseChainPorts": [
          "propext",
          "Quot.sound"
        ],
        "allSparseChainPorts_nodup": [
          "propext",
          "Quot.sound"
        ],
        "sparseChainPortMap_injective": [
          "propext",
          "Quot.sound"
        ],
        "compileLinearSparse_strictlyLinear": [
          "propext",
          "Quot.sound"
        ],
        "compileLinearSparse_length": [
          "propext",
          "Quot.sound"
        ],
        "compileLinearSparse_allMixed_iff": [
          "propext",
          "Quot.sound"
        ],
        "sparse_counting_compiler_main": [
          "propext",
          "Quot.sound"
        ],
        "or2Formula_sparse_counts": [
          "propext",
          "Quot.sound"
        ],
        "allBoundedTableauVars_nodup": [
          "propext",
          "Quot.sound"
        ],
        "local_machine_sparse_counting": [
          "propext",
          "Quot.sound"
        ],
        "eth_linear_vs_quadratic_exponent_transfer": [
          "propext",
          "Quot.sound"
        ],
        "encodePosBin_length_le": [
          "propext",
          "Quot.sound"
        ],
        "encodeReportBin_length_le": [
          "propext",
          "Quot.sound"
        ],
        "encodeHypergraphBin_length_le": [
          "propext",
          "Quot.sound"
        ],
        "encodeReportBin_unit_example": [
          "propext",
          "Quot.sound"
        ],
        "verifyColoringLinear_spec": [
          "propext",
          "Quot.sound"
        ],
        "clock_value_vs_bitlength": [
          "propext",
          "Quot.sound"
        ]
      }
    },
    "Computation.BoundaryProjectionBridge": {
      "source": "lean4/Computation/BoundaryProjectionBridge.lean",
      "source_sha256": "d76f951b7aa0c986686c29fd0b7c5ea5d20a65166687a0f3a2c86224b89accfd",
      "receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_boundary_projection_bridge_verification.json",
      "theorems_checked": 13,
      "all_theorems_in_receipt": 17,
      "zero_axiom_theorems": 2,
      "all_zero_axiom_in_receipt": 3,
      "observed_axioms": [
        "Quot.sound",
        "propext"
      ],
      "disallowed_axioms": {},
      "dependencies": {
        "mem_pathListPushforward_iff": [
          "propext"
        ],
        "finSum_append": [
          "propext"
        ],
        "finSum_zero": [
          "propext"
        ],
        "finSum_congr": [],
        "pushforward_comp": [
          "propext"
        ],
        "pushforward_hom": [
          "propext"
        ],
        "support_pushforward_commutes": [
          "propext",
          "Quot.sound"
        ],
        "signed_and_phased_cancellation_break_support": [
          "propext"
        ],
        "schedule_vs_quotient_class_multiplicity": [
          "propext"
        ],
        "diamond_schedule_vs_class_counts": [
          "propext",
          "Quot.sound"
        ],
        "fibre_descent_vs_fibre_aggregation": [
          "propext",
          "Quot.sound"
        ],
        "pathListPushforward_length_eq_nat": [
          "propext",
          "Quot.sound"
        ],
        "ordered_list_pushforward_noncomm_counterexample": []
      }
    }
  }
}
````````

## `evidence/review_bridges_receipt.json`

<a id="evidence-review-bridges-receipt-json"></a>

- sha256: `0f8a2ac06958cdde8e5ad6a0e2496159da7057e121214d908dbdba3ef127f438`
- bytes: 4405

````````
{
  "all_checks_passed": true,
  "authority_effect": "None",
  "module": "review_bridges_check",
  "schema_version": "1.0.0",
  "section_2_repairs_and_counterexamples": {
    "s2_1_double_projection_overcount": {
      "live_port_guard_blocks_second_project": true,
      "single_projection_table": {
        "00": 1,
        "01": 2,
        "10": 2,
        "11": 1
      },
      "true_model_count": 6,
      "unguarded_double_projection_sum": 12,
      "unguarded_double_projection_table": {
        "00": 2,
        "01": 4,
        "10": 4,
        "11": 2
      }
    },
    "s2_2_parity_and_unused_flags": {
      "finlinwire_unused_flag_models": 4,
      "sparsewire_zero_unused_flag_models": 2,
      "uneven_formula_models": 1,
      "unpinned_nonempty_always_even": true,
      "x_or_y_models": 3
    },
    "s2_3_unsealed_fano_counterexamples": {
      "breached_14vertex_16report_strictly_linear": true,
      "breached_14vertex_halfCount": 1,
      "breached_14vertex_models": 2,
      "breached_7report_halfCount": 4,
      "breached_7report_models": 8
    },
    "s2_4_disjoint_crossing_normalizations": {
      "unit_adjacent": {
        "signed_sum": 0,
        "single_closure": 50,
        "two_disjoint_signed_terms": [
          625,
          -625,
          -625,
          625
        ],
        "two_disjoint_unsigned": 2500
      },
      "weight5_adjacent": {
        "signed_sum": 0,
        "single_closure": 1250,
        "two_disjoint_signed_terms": [
          390625,
          -390625,
          -390625,
          390625
        ],
        "two_disjoint_unsigned": 1562500
      }
    },
    "s2_5_three_symmetry_targets": {
      "forgotten_base_bool_to_unit": {
        "ordinary_sections": 2,
        "swap_equivariant_sections": 0
      },
      "punctured_fano_boundary_projection": {
        "fixed_full_colorings": 0,
        "global_flip_equivariant_sections": 5,
        "legal_colorings": 10,
        "ordinary_sections": 25
      }
    },
    "s2_6_planar_fan_chords_and_k1_residuals": {
      "k1_fermionic_fan_residual": 0,
      "k1_ordinary_fan_residual": 2,
      "k1_pinned_false_residual": 0,
      "k1_pinned_true_residual": 0,
      "pin_positions_k1": [
        0,
        2
      ],
      "planar_fan_chords_k1": [
        [
          1,
          3
        ]
      ]
    }
  },
  "shortcuts_and_partial_erasure": {
    "nested_closure_lookup_counterexample": {
      "n32_m1_visits_vs_closure_cmps": [
        70,
        502
      ],
      "n3_path2_visits_vs_closure_cmps": [
        17,
        18
      ],
      "n8_m0_visits_vs_closure_cmps": [
        17,
        28
      ],
      "n8_m1_visits_vs_closure_cmps": [
        22,
        34
      ]
    },
    "partial_erasure_arr_fano_unsat": {
      "bound": 7840,
      "sat": false,
      "store_ops": 5426
    },
    "partial_erasure_arr_punctured_fano_sat": {
      "bound": 3584,
      "sat": true,
      "store_ops": 2506
    },
    "petersen_assembly_models": 2,
    "petersen_components": 1,
    "repeated_port_removePort_vs_erase": {
      "double_projection_overcount_sum": 4,
      "report": [
        0,
        0,
        1
      ],
      "single_projection_table": [
        1,
        1
      ],
      "true_models": 2
    },
    "two_triangles_assembly_models": 4,
    "two_triangles_components": 2
  },
  "sparse_compiler_and_pushforward": {
    "det_gate_unique_all_8_inputs": true,
    "diamond_schedule_vs_causal_class": {
      "causal_classes": 1,
      "raw_schedules": 2
    },
    "encode_report_bin_012": {
      "bound_at_d2": 18,
      "port_bit_lengths": [
        4,
        6,
        6
      ],
      "total_bits": 16
    },
    "ordered_list_grouping_counterexample": {
      "common_nat_count": 3,
      "direct_filter": [
        0,
        1,
        2
      ],
      "grouped_concat": [
        0,
        2,
        1
      ]
    },
    "pushforward_cancellation": {
      "bool_support": true,
      "gi_sum": [
        0,
        0
      ],
      "int_sum": 0
    },
    "sparse_mixed_width_cnf_end_to_end": {
      "num_ports": 368,
      "num_reports": 465,
      "pinned_count": 1,
      "strictly_linear": true,
      "unpinned_count": 2
    },
    "sparse_x_or_y_end_to_end": {
      "num_ports": 271,
      "num_reports": 341,
      "num_wires": 7,
      "pinned_count": 3,
      "strictly_linear": true,
      "unpinned_count": 6
    }
  }
}
````````

## `packets/owe_4264_auth_packet.json`

<a id="packets-owe-4264-auth-packet-json"></a>

- sha256: `e4dc503d806fa4b5522e43cc240d834bc3754f3195e7ada731c5f39adf96f96a`
- bytes: 11765

````````
{"question": "OWE-4264 DER-189 DER-190", "snapshot_revision": "88071094e379586a2707d34142caa96729ffabad", "token_budget": 3000, "token_estimate_method": "max_words_x1.35_and_utf8_bytes_div4", "estimated_tokens_used": 2937, "budget_status": "PARTIAL_BUDGET_TRUNCATED", "included_result_cards": [{"result_id": "OWE-4264", "claim_version": "88071094e379586a2707d34142caa96729ffabad", "inclusion_reason": "exact_match (result_id)", "code": "INTAKE-4264", "title": "AIT-G3: concrete SHA-256 replay packet with 23 unit cases and 21 rejected mutations", "bucket": "OWED", "status_detail": "OPEN_PROOF_OBLIGATION", "effective_status": "OPEN", "verification_types": ["reported_by_source"], "tripartite_classification": "NON_PERFECTED", "human_reviewed": false, "statement": "Recovered claim (low value): AIT-G3: concrete SHA-256 replay packet with 23 unit cases and 21 rejected mutations Read in dag/derivations/integration/recovered_sources/2026-11-06-authorization-incompleteness/authorization_incompleteness_theory_claim_ledger.md (sha256 2f6a9075292e), Ledger row AIT-G3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.", "holds_on": ["recovered_claim_intake_2026_11_16"], "defines_terms": [], "discharged_by": [], "inference_steps": [{"applicable_terms": ["recovered_claim_intake_2026_11_16"], "conclusion_id": "OWE-4264", "conclusion_version": "88071094e379586a2707d34142caa96729ffabad", "evidence_receipt": null, "grouping_origin": "declared_derivation", "jointly_required_premises": [{"edge_kind": "supplies_terms", "is_jointly_required": true, "note": "Registered by the claim intake of 2026-11-16.", "premise_id": "OWE-3000", "premise_version": "88071094e379586a2707d34142caa96729ffabad"}], "method": "stated_derivation", "step_id": "step:OWE-4264:primary_derivation", "verification_type": "reported_by_source"}], "motivation_links": [{"from_id": "DER-190", "from_version": "88071094e379586a2707d34142caa96729ffabad", "kind": "motivates_bridge", "note": "Recovered claim that belongs next to DER-190.", "to_id": "OWE-4264", "to_version": "88071094e379586a2707d34142caa96729ffabad"}], "lean_module": null, "lean_file": null, "lean_theorems": [], "lean_receipt": null, "rust_checks": [], "verification_mode": "NONE", "receipt_binding_scope": "LEAN_OR_PROSE_ONLY", "evidence_state": {"lean_source_present": false, "lean_receipt_present": false, "lean_receipt_verified": false, "missing_registered_rust_paths": [], "gated_execution_summary": "NONE", "rust_current_receipt": false}, "source_spans": [{"kind": "dag_statement", "line_span": [85110, 85110], "source_blob_sha256": "3195b39ad21d7c7f61e98fadc7815191e6376e1be76397f450c81e511a0159f0", "source_path": "dag/derivation_dag.json"}], "negative_witnesses": [], "counterexamples_and_excluded_scope": ["no Lean in lean4/ and no Rust in code/rust states it."]}, {"result_id": "DER-190", "title": "Authorization Machines: Direct Machine Halt, Token Code Round Trip, Tape-Control Reports and Replay Binding", "bucket": "DERIVED", "effective_status": "ESTABLISHED", "statement": "In lean4/Computation/AuthorizationMachines.lean (core-only reconstruction of TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d:fm/lean/Authorization/AuthIncompleteness/DirectTM.lean, TokenCode.lean, TapeControl.lean, TapeTransition.lean, Replay.lean, and atlas 090_computation_complexity_pvnp/computation_proofs.md sections 3.3 items 3 and 4, 3.4 items 1, 3 and 4, 3.5; layer operational specification with finite structural obstructions; no Turing completeness, no fixed interpreter, no halting, Rice or P versus NP statement): for a direct machine with a halt state, a left-biased finite rule list and a total tape Int -> {blank, marked}, one step returns halted iff the configuration state is the halt state (step_halted_iff_declared_halt), and then the fuel-bounded evaluator returns halted at every fuel (execute_halted_of_declared_halt); fixtures write a mark, get stuck with no rule, and exhaust fuel; a halted result gets true from acceptHalted and false from leaveAllOpen (syntactic_halt_does_not_select_direct_machine_policy). With a machine encoded as its halt-state token followed by one five-token frame per rule, decoding inverts encoding on symbols, moves, rule lists and machines (decodeRules_encodeRules, decodeMachine_encodeMachine), so the encoder is injective and has length 5 * rules + 1 (encodeMachine_injective, encodeMachine_length), and the decoder rejects [], [0,0,0,1], [0,0,2,1,0,0] and [0,0,0,1,0,3] (four fixture evaluations). In the tape-control model the control-only report and the always-unread report each take one value on two halting presentations that the content contract separates, so neither decides it (same_halt_control_blocks_control_only_decider, unread_report_blocks_content_decider), while the reading observer does on halting presentations (read_report_decides_content_on_halt); the same read token gets opposite verdicts from two adapters and halt gets opposite values from two policies (fixture evaluations). On the four-configuration table every successor is accepted by the clean-terminal contract, so it is preserved (transition_preserves_clean_terminal_contract), the marked-cell contract is not (transition_does_not_preserve_marked_cell_contract, running marked to running blank), the identity report is adequate for it and the control report is not since halted blank and halted marked both report stay (full_configuration_report_adequate_for_marked_cell_contract, control_report_not_adequate_for_marked_cell_contract, shared_stay_control_blocks_control_only_contract_decider). In the finite replay model a replayed status implies the observed submission equals the bound one (replayed_status_requires_bound_submission), a receipt issued for a submission replays it for every root (issued_receipt_replays_own_submission), verification ignores the self-pass field for every root and submission (verify_ignores_selfPass), substitution fixtures are binding-rejected, and a verified result gets authorized or open from the two policies (terminal_policy_is_not_selected_by_verification). Replay equality is structural, not a digest. Differences from the source: simp replaced by case analysis, rfl or noConfusion, except four simp only calls; full_configuration_report_admits_marked_cell_decider is changed to read through the report (the legacy statement did not mention it) and holds by definition, the report being the identity; blank_symbol_is_not_option_absence is carried but is Option constructor disjointness with no model content; encodeMachine_injective, encodeMachine_length, read_report_decides_content_on_halt, verify_ignores_selfPass and issued_receipt_replays_own_submission are new; fixture evaluations kept and marked. Admissions: Lean core host, Nat tokens, Int heads, total tapes, left-biased lookup, the fuel bound, the declared fixtures. No minimum is claimed.", "holds_on": ["S0_lean_core_host"], "discharged_by": [], "evidence_state": {"lean_source_present": true, "lean_receipt_present": true, "lean_receipt_verified": true, "missing_registered_rust_paths": [], "gated_execution_summary": "VERIFIED", "rust_current_receipt": true}, "counterexamples_and_excluded_scope": ["layer operational specification with finite structural obstructions;", "no Turing completeness, no fixed interpreter, no halting, Rice or P versus NP statement): for a direct machine with a halt state, a left-biased finite rule list and a total tape Int -> {blank, marked}, one step returns halted iff the configuration state is the halt state (step_halted_iff_declared_halt), and then the fuel-bounded evaluator returns halted at every fuel (execute_halted_of_declared_halt);", "fixtures write a mark, get stuck with no rule, and exhaust fuel;", "a halted result gets true from acceptHalted and false from leaveAllOpen (syntactic_halt_does_not_select_direct_machine_policy).", "In the finite replay model a replayed status implies the observed submission equals the bound one (replayed_status_requires_bound_submission), a receipt issued for a submission replays it for every root (issued_receipt_replays_own_submission), verification ignores the self-pass field for every root and submission (verify_ignores_selfPass), substitution fixtures are binding-rejected, and a verified result gets authorized or open from the two policies (terminal_policy_is_not_selected_by_verification).", "blank_symbol_is_not_option_absence is carried but is Option constructor disjointness with no model content;"], "negative_witnesses": [], "source_spans": [{"kind": "asserted_section", "line_span": [23, 24], "source_blob_sha256": "e5d76a45a281b61bbf4b9b89640aec335ed6e1210a26dce0c49dee0aa5436ac3", "source_path": "dag/derivations/29_computation/der_190_authorization_machines.md"}], "lean_file": "lean4/Computation/AuthorizationMachines.lean", "lean_receipt": "dag/derivations/29_computation/evidence/lean_receipts/computation_authorization_machines_verification.json", "rust_checks": ["code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs", "code/rust/src/checks/checks_g10/tests/test_authorization_machines_mutations.rs"], "packet_detail": "claim_terms_and_typed_links"}], "included_term_definitions": {"recovered_claim_intake_2026_11_16": [{"statement": "Every human-readable file under dag/derivations was read in full on 2026-11-16 at main 59a70538 (data files, receipts and logs were hashed and checked mechanically), and every legacy claim-map entry that main does not match by name was checked against main. Each claim found there that no node states is registered as one OWED node in the ranges 3001 to 4999 and 6000 onward of the OWE ids (5000 to 5999 belong to another import), off the main line. 2,186 of them have a motivates_bridge from the node the claim belongs next to, and 134 have a motivates_bridge to an imagined node they bear on. The other 80 have no such arrow yet. An intake node records where the claim was read, the file hash, and what is known about it. It is an obligation to state the claim in Lean or Rust and register it, or to record why the graph does not need it; registering it here establishes nothing. Claims from H3V7N5QF are logged in dag/derivations/FILE_RECEIPTS.tsv only, because that repository is being imported separately. The per-file receipts are in dag/derivations/FILE_RECEIPTS.tsv.", "status_detail": "OPEN_PROOF_OBLIGATION", "supplier_id": "OWE-3000", "title": "Recovered claim intake of 2026-11-16"}], "S0_lean_core_host": [{"supplier_id": "OWE-01", "status_detail": "SUPPLIED_HOST_TERMS", "statement": "The dependent type theory of Lean 4.33.0 (types, functions, inductive types, equality, quotients, propext, and Quot.sound) is supplied by the formal host environment and is not derived from the initial mark '<>' or empty nothingness alone."}]}, "included_dependencies": [{"from": "OWE-3000", "to": "OWE-4264", "kind": "supplies_terms", "note": "Registered by the claim intake of 2026-11-16."}, {"from": "DER-190", "to": "OWE-4264", "kind": "motivates_bridge", "note": "Recovered claim that belongs next to DER-190."}, {"from": "OWE-01", "to": "DER-190", "kind": "supplies_terms"}, {"from": "DER-189", "to": "DER-190", "kind": "extends_to"}, {"from": "DER-187", "to": "DER-190", "kind": "extends_to"}], "included_passages": [], "missing_evidence_warnings": ["OWE-4264 (INTAKE-4264): remains OPEN_PROOF_OBLIGATION on terms ['recovered_claim_intake_2026_11_16']; no formal proof or discharging node exists."], "omitted_count": 9, "omitted_by_budget": [{"kind": "applicability_bundle", "id": "DER-189", "reason": "exact_match (result_id)", "estimated_bundle_tokens": 1910, "holds_on": ["S0_lean_core_host"]}]}
````````

## `packets/owe_51_packet.json`

<a id="packets-owe-51-packet-json"></a>

- sha256: `bb7cf7fe1eb6b2817fdf55f2b17a2473d1abd846ec580ea2a87c9d0f8e0e90ec`
- bytes: 11847

````````
{"question": "OWE-51", "snapshot_revision": "88071094e379586a2707d34142caa96729ffabad", "token_budget": 3000, "token_estimate_method": "max_words_x1.35_and_utf8_bytes_div4", "estimated_tokens_used": 2962, "budget_status": "PARTIAL_BUDGET_TRUNCATED", "included_result_cards": [{"result_id": "OWE-51", "title": "P versus NP relative to a Turing cost model: open", "bucket": "OWED", "effective_status": "OPEN", "statement": "OPEN: whether every language with a polynomial-time verifier and polynomially bounded certificates also has a polynomial-time decider (NP is contained in P), for the deterministic Turing machine cost model. This is the Clay Millennium problem as officially stated (claymath.org/millennium/p-vs-np); it is neither derived nor refuted here, and no node of this DAG depends on its answer. Carried today: the definitions and the inclusion P in NP relative to a declared cost model, the verifier and branching characterisations, and transport along polynomial faithful translations (Computation.PolyTimeClasses); the proposition PEqualsNP (NP contained in P within a declared model) is defined there with no theorem about its truth. The atlas readings (a certificate as an exogenous payment, replay as the polynomial check) describe the question and do not bear on its answer. A subexponential algorithm for an NP-complete problem would not by itself give a polynomial one; the reported 2026 refutation of the Exponential Time Hypothesis is unchecked and is not a premise. Source: experiments/computation/from_first_mark_to_quantum_computing.md section 4 and p_vs_np_and_eth_from_genesis.md sections 2.2, 5. Discharge: none expected; the node records the open question and its exact premises.", "holds_on": ["tm_cost_model_laws", "standard_complexity_class_equivalence", "p_versus_np_open_question"], "discharged_by": [], "evidence_state": {"lean_source_present": false, "lean_receipt_present": false, "lean_receipt_verified": false, "missing_registered_rust_paths": [], "gated_execution_summary": "NONE", "rust_current_receipt": false}, "counterexamples_and_excluded_scope": ["OPEN: whether every language with a polynomial-time verifier and polynomially bounded certificates also has a polynomial-time decider (NP is contained in P), for the deterministic Turing machine cost model.", "it is neither derived nor refuted here, and no node of this DAG depends on its answer.", "the proposition PEqualsNP (NP contained in P within a declared model) is defined there with no theorem about its truth.", "the reported 2026 refutation of the Exponential Time Hypothesis is unchecked and is not a premise.", "the node records the open question and its exact premises."], "negative_witnesses": [], "source_spans": [{"kind": "dag_statement", "line_span": [38443, 38443], "source_blob_sha256": "3195b39ad21d7c7f61e98fadc7815191e6376e1be76397f450c81e511a0159f0", "source_path": "dag/derivation_dag.json"}], "lean_file": null, "lean_receipt": null, "rust_checks": [], "packet_detail": "claim_terms_and_typed_links"}], "included_term_definitions": {"p_versus_np_open_question": [{"supplier_id": "OWE-51", "status_detail": "OPEN_PROOF_OBLIGATION", "statement_from_result": "OWE-51"}], "standard_complexity_class_equivalence": [{"supplier_id": "OWE-62", "status_detail": "DISCHARGED_PROOF_OBLIGATION", "statement": "OWED: with the Turing instance of the cost-model laws (OWE-54) in hand, two equivalences for every language L of binary words: InP of the Turing model holds for L exactly when L is in P in the standard sense (a deterministic Turing machine deciding L in time polynomial in the input length), and NP of the Turing model with its pairing holds for L exactly when L is in NP in the standard sense (a polynomial-time verifier with certificates of polynomial length). The second direction needs the witness encoding, polynomial pairing and projection, realisation of the verifier as a machine program, and uniformity (one machine for all input lengths). Adversarial test for any discharge: the same structure instantiated by fnModel of Computation.PolyTimeClasses (DER-191) meets every law while every decidable language is in InP (fnModel_PEqualsNP), so a discharge has to use properties of the Turing instance beyond the laws. Instantiating the CostModel structure does not discharge this node. Source: review of PR #41 (2026-11-11), ASK-01. Discharge: both equivalences as core Lean theorems for the Turing instance. Reconstruction: DER-16212 supplies an actual machine clock and size law. DER-16224 checks both class correspondences for the clean-output convention. Reconstruction: DER-16224 checks the following result. For each language of binary words, the P and NP predicates of the clean tape model agree in both directions with polynomially clocked finite tape deciders and verifiers in the same terminal convention. A deterministic clock recovers the program and the number of transitions. Reconstruction: DER-16232 checks the following result. Two data stacks and two presence masks represent the finite halves of an arbitrary binary tape. Each tape transition takes at most four stack instructions and preserves all caller stacks. Finite halting runs transfer with that bound. Reconstruction: DER-16233 checks the following result. A deterministic one-head binary tape decides each language by its final control state with unrestricted head position and work tape. Its polynomial time class agrees in both directions with InP of the clean cost model. The same equivalence holds for polynomially bounded witnesses and one uniform state-accepting verifier on paired words. A normalization compiler and the reverse state-based output tester provide the two directions."}], "tm_cost_model_laws": [{"supplier_id": "OWE-54", "status_detail": "DISCHARGED_PROOF_OBLIGATION", "statement": "OWED: Computation.PolyTimeClasses defines P and NP relative to a declared cost model whose laws are named fields of structures (CostModel: composition with additive cost, output size bounded by cost; PairLen, Projection, PairTransport for the pairing). This node owes three concrete parts for the core TM0 machine of Computation.TuringRewriting (DER-187): (a) machine cost semantics: a clocked or provably halting evaluator (run in the module is total, so programs must carry a step budget), the number of machine steps as cost, and a binary input and output coding of words with polynomial overhead; (b) TM0 programs for sequencing, pairing, projection and the guard used by the verifier, each with an explicit polynomial step bound; (c) an instance of CostModel and of the pairing laws built from (a) and (b). Discharging (c) does not identify InP and NP with the standard classes: fnModel of the same module meets every law while every decidable language is in InP (fnModel_PEqualsNP), so the laws alone collapse distinctions that matter; the class equivalence is the separate obligation OWE-62. The same holds for the overhead between rewriting steps and machine steps (atlas section 1: binary coding does not by itself preserve time costs). Source: atlas from_first_mark_to_quantum_computing.md sections 1-2. Discharge: core Lean statements (a), (b), (c) with explicit polynomial bounds. Reconstruction: DER-16212 checks the following result. A successful evaluation on the blank/zero/one tape returns a halted configuration within budget, and the binary readout length grows by at most the actual transition count. The separate composition result is DER-16223. Reconstruction: DER-16222 checks the following result. An eight-state deterministic TM0 projects the first component of the binary pair. Its run is total on arbitrary input words with a bound of three times the input length plus one. The readout skips blank cells. Reconstruction: DER-16223 checks the following result. One finite machine on the disjoint union of the state sets runs the first program and transfers its halted tape to the second in one transition. The clean input-output contract gives a concrete CostModel using actual step counts and the binary output length law. Reconstruction: DER-16229 checks the following result. A thirty-state binary machine compacts the first component of each valid pair, clears its workspace and restores the head. Its polynomial clock is 320 times the square of one plus the input length on all words, including malformed ones. It supplies the first-projection field and the P-to-NP inclusion for this cost model. Reconstruction: DER-16230 checks the following result. A push or pop on an indexed stack shifts only the preceding stacks and costs at most five times the packed length plus four transitions. Finite controls are numbered explicitly. A t-instruction run on input length n and k auxiliary stacks compiles within t times (5 times (n+k+1+t) plus 4) transitions and preserves binary input and output. Reconstruction: DER-16231 checks the following result. State relabelling and a finite graph of subroutine entries preserve stack traces. A transfer between routines costs one jump. Stack clearing and push and pop instructions have exact traces. Reconstruction: DER-16232 checks the following result. Two data stacks and two presence masks represent the finite halves of an arbitrary binary tape. Each tape transition takes at most four stack instructions and preserves all caller stacks. Finite halting runs transfer with that bound. Reconstruction: DER-16234 checks the following result. Finite stack routines reverse a source onto a destination and can double its bits during transfer. Their trace contracts preserve the caller frame and bound the instruction count. Reconstruction: DER-16235 checks the following result. A subroutine invokes the original finite tape machine on stack zero, extracts its clean result, clears three scratch stacks and preserves every following stack. A run of t tape steps on input x costs at most 32 times (t+length(x)+1) stack instructions. Reconstruction: DER-16236 checks the following result. A finite tape machine encodes two physically separated words in at most 1200 times (length(x)+length(y)+1) squared transitions. For any polynomial program p, a compiled program maps pair(x,y) to pair(p(x),y) and is polynomial on all binary words. Reconstruction: DER-16237 checks the following result. A finite routine copies a word length into a unary tally, restores the source word and returns the temporary stack empty in five times the source length plus three instructions. Finite loops consume their loop counter. Reconstruction: DER-16238 checks the following result. Seven binary stacks suffice to prepare c times (length(x)+1) to the power d in unary credits while keeping the input and witness. Induction on the fixed exponent supplies a polynomial instruction bound and covers zero coefficient and zero exponent. Reconstruction: DER-16239 checks the following result. The guard returns the verifier output on pair(x,y) when length(y) is at most c times (length(x)+1) to the power d and the empty word otherwise. It is polynomial on all inputs whenever the verifier is. The pair map and guard instantiate PairTransport alongside the checked length and projection laws. Reconstruction: DER-16212, DER-16223 and DER-16229 through DER-16239 supply the concrete machine clock, composition, class comparison, clean output and full polynomial pairing laws."}]}, "included_dependencies": [{"from": "OWE-62", "to": "OWE-51", "kind": "supplies_terms"}, {"from": "OWE-54", "to": "OWE-51", "kind": "supplies_terms"}], "included_passages": [], "missing_evidence_warnings": ["OWE-51 (COMP-P-VERSUS-NP-OPEN): remains OPEN_PROOF_OBLIGATION on terms ['tm_cost_model_laws', 'standard_complexity_class_equivalence', 'p_versus_np_open_question']; no formal proof or discharging node exists."], "omitted_count": 3, "omitted_by_budget": [{"kind": "applicability_bundle", "id": "DER-16808"}]}
````````

## `sources/fano_retraction_gambit/expected.json`

<a id="sources-fano-retraction-gambit-expected-json"></a>

- sha256: `037d0a59fd1c1b69000eb31e74115a278b6c184bc6fa97210f37fbe7fff54c5d`
- bytes: 833

````````
{
  "distinct_forced_mark_words_on_12_link_chain": 4096,
  "exchange_signs_per_legal_fibre": {
    "negative": 3,
    "positive": 2
  },
  "flip_equivariant_sections": 5,
  "four_patch_closure": {
    "correction": 1250,
    "ordinary": 1250,
    "signed": 0
  },
  "omitted_line_counts": [
    5,
    0,
    0,
    0,
    0,
    0,
    0,
    5
  ],
  "ordinary_sections": 25,
  "random_3sat": {
    "clauses": 28,
    "instances": 128,
    "readouts_compared": 8192,
    "satisfiable": 88,
    "seed": 526,
    "unsatisfiable": 40,
    "variables": 6
  },
  "rotated_counts": [
    0,
    3,
    3,
    3,
    3,
    3,
    3,
    0
  ],
  "surviving_line_counts": [
    0,
    1,
    1,
    3,
    3,
    1,
    1,
    0
  ],
  "walsh_nae_in_lexicographic_order": [
    6,
    0,
    0,
    -2,
    0,
    -2,
    -2,
    0
  ]
}
````````

## `sources/fano_retraction_gambit/lean_audit.txt`

<a id="sources-fano-retraction-gambit-lean-audit-txt"></a>

- sha256: `0ccd18a4b7b6483953b6f0579855d787b30d223b6c943cc4ee2b0b28749efa0d`
- bytes: 1417

````````
'FanoRetractionProbe.encoder_spec' depends on axioms: [propext]
'FanoRetractionProbe.reduces_iff_inP' depends on axioms: [propext, Quot.sound]
'FanoRetractionProbe.universality_iff_pequalsnp' depends on axioms: [propext, Quot.sound]
'FanoRetractionProbe.canonical_present_line' does not depend on any axioms
'FanoRetractionProbe.present_line_iff' depends on axioms: [propext]
'FanoRetractionProbe.all_rows_lift_iff' depends on axioms: [propext]
'FanoRetractionProbe.present_line_count' does not depend on any axioms
'FanoRetractionProbe.three_rotations' does not depend on any axioms
'FanoRetractionProbe.fixed_readout_weight' depends on axioms: [propext]
'FanoRetractionProbe.total_rotated_count' depends on axioms: [propext]
'FanoRetractionProbe.exchange_global_flip' does not depend on any axioms
'FanoRetractionProbe.section_and_failed_sign_descent' does not depend on any axioms
'FanoRetractionProbe.no_binary_exchange_factor' depends on axioms: [Quot.sound]
'FanoRetractionProbe.walsh_nae_table' does not depend on any axioms
'FanoRetractionProbe.wire_is_weighted_equality' does not depend on any axioms
'FanoRetractionProbe.crossing_residuals' does not depend on any axioms
'FanoRetractionProbe.crossing_and_correction' does not depend on any axioms
'FanoRetractionProbe.closed_cancellation' does not depend on any axioms
'FanoRetractionProbe.odd_fibre_survives_signs' depends on axioms: [propext, Quot.sound]
````````

## `sources/fano_retraction_gambit/README.md`

<a id="sources-fano-retraction-gambit-README-md"></a>

- sha256: `67b13775b1d9e3107bfcd05af502dfec37c99c8ba5028e868747b97e12919c2b`
- bytes: 11549

````````
# The Holographic Retraction Gambit, tested on Omega Codex

Tested against [omega_codex PR 526 at 759656e0](https://github.com/dbccpage/omega_codex/tree/759656e04e1d39041c62c7a1b85d7e614434380c). The checked declarations are in `FanoRetractionProbe.lean`. The integer replay is in `check_gambit.py`.

## The same Fano gadget has two interfaces

Write the six surviving triples as `auv, awz, buw, bvz, cuz, cvw`. A report accepts when its three bits are not all equal.

| Retained ports | Boundary support | Number of interior completions |
|---|---|---|
| Deleted line `a,b,c` | The three bits agree | 5 on either legal tuple |
| Surviving line `a,u,v` | The three bits are mixed | 3 when `u=v≠a`, 1 when `u≠v`, 0 otherwise |

With the second interface, set `b=c=a` and `w=z=!a`. Substitution gives exactly `mixedBit a u v` for all eight inputs. Replace every report of any finite monotone NAE instance by one such patch. Four private occurrences per report suffice. Six reports replace each original report. The shared visible bits are the original variables. Lean proves the equivalence for every visible readout, including reports that reuse ports. For a strict three-distinct-port input each copy has seven distinct ports. Wiring that reuses a terminal can identify occurrences.

For a uniform counting factor, put three copies in parallel, with the anchor at each of the three input positions in turn. Every legal tuple has one minority bit. The minority-anchor copy has three completions, and each other copy has one. Every legal tuple therefore has 3 completions and every illegal tuple has 0. With disjoint private occurrences across copies, the covered model count is exactly `3^m` times the original for `m` reports. The proof sums over any finite list of visible readouts. The symmetric construction uses `18m` reports and `12m` fresh private occurrences.

This proves that a uniform, linear-size cover with known local sections can encode the original compatibility problem intact. If the cover rule allows only deleted-line ports to meet, every interface imposes equality. The single-instance reduction to one fixed Fano boundary is stronger than either cover rule.

## What universality costs

A valid lift of the deleted line exists exactly at `000` and `111`. The all-complement interior `(!a,!a,!a,!a)` gives a constant-size section on the legal boundary. For either fixed boundary there are five completions. Choosing one independently for each boundary gives 25 ordinary sections. Requiring equivariance under simultaneous pole reversal gives five.

The fixed-target theorem uses the repository's `CostModel`, `PolyProg`, `NP`, and `PEqualsNP`. It explicitly assumes that this model can decide the fixed boundary language in polynomial time and can map an acceptance word to `000` and every rejection word to `001` in polynomial time. In an ordinary Turing model these are elementary finite tests and recodings. No particular tape machine for these routines is constructed in this file. Under the two hypotheses, Lean proves for each language that a polynomial-time reduction to this fixed Fano target is equivalent to membership in P. Quantifying over NP gives exactly `PEqualsNP`. Returning a witness for the original instance additionally requires a witness lift or a search-to-decision argument.

The source `forget_marks` constructs its mark vector from a satisfying readout. The selected disequalities can then be checked as graph parity constraints. In cochain language a fixed marked graph asks whether its edge parity is a coboundary. Identifying a class in a fixed Fano complex with fermionic sign cancellation would require a specified complex, boundary map, weights, and a vanishing theorem. [Omega Codex source](https://github.com/dbccpage/omega_codex/blob/759656e04e1d39041c62c7a1b85d7e614434380c/lean4/Computation/WitnessedDifferenceErasure.lean#L59) · [Troyer and Wiese](https://doi.org/10.1103/PhysRevLett.94.170201)

## A section can coexist with failed sign descent

As a test hypothesis, take the exchange sign `(-1)^((u xor a)(v xor a))`. The two occupations are relative to the carried pole, so a simultaneous complement preserves the sign. Over boundary `000`, the interiors `1111` and `0111` are both legal and have opposite signs. The same holds in the complementary fibre. Each legal fibre has two positive and three negative lifts. More generally, any five unit signs have a nonzero sum. Sums over several legal fibres can cancel.

The Lean probe instantiates `OmegaCore.PrimitiveDifference` on legal lifts. Its residual records the boundary-pole difference and the exchange-sign difference. Its zero predicate compares the boundary poles. An explicit section exists and the actual repository predicate `DeltaCongruent` fails. Using the repository's factorization theorem then rules out a binary residual on the quotient that recovers this chosen residual. The choice of exchange sign is a declared mathematical assumption. [Quotient definition](https://github.com/dbccpage/omega_codex/blob/759656e04e1d39041c62c7a1b85d7e614434380c/lean4/LGGR/PrimitiveDifference.lean#L67)

The seven-qubit Steane code has three independent X checks and three Z checks, all of weight four. Its CSS check matrices come from the Hamming code. A binary affine syndrome fibre has cardinality a power of two. The five completions of an NAE patch therefore cannot be one such fibre. Its projected equality relation and its explicit canonical section are simple. [Steane stabilizer tableau](https://errorcorrectionzoo.org/c/steane)

## Four real terminals detect the fermionic obstruction

Summing the third deleted-line port gives a weighted equality wire `W(a,b)=5[a=b]`.
Order four terminals cyclically as `a,b,c,d`. Two crossing equality wires give `X=W(a,c)W(b,d)`. The adjacent closure uses `C=W(a,b)W(c,d)`. The standard fermionic crossing uses `F=(-1)^(ab) X`. It preserves the four nonzero boundary tuples.

Only `0000` and `1111` survive the closure. Each contributes 625 to the unsigned count. The signed version contributes +625 and −625. The change sends 1,250 satisfying completions to a signed sum of zero.

For an even four-terminal planar matchgate tensor in this order the Pfaffian identity is
`f0000 f1111 - f1100 f0011 + f1010 f0101 - f1001 f0110 = 0`.
The exact residual is 1,250 for X and 0 for F, C and the pin P supported at 1111. The checked repair is `X=F+50P`, or `X_normalized=F_normalized+2P` for unit equality wires. The pin is itself a planar matchgate, realized for example by four isolated external vertices in the deletion convention. Thus the normalized ordinary crossing has exactly two planar matchgate summands at minimum in this basis and terminal order, over the rationals. This obstruction concerns equality of tensors, which permits replacement in arbitrary linear contexts. A different global encoding or restricted family of contexts needs its own test. [Cai and Gorenstein, especially §§2 and 5](https://theoryofcomputing.org/articles/v010a007/)

The unnormalized Walsh transform of one NAE report, grouped by Hamming weight, is `[6,0,-2,0]`. If H is the Walsh matrix on each clause end and its inverse transpose is placed on the variable ends, the contraction is unchanged. The variable equality signature of positive arity d becomes `2^(1-d)` on every even tuple and zero on odd tuples. Both transformed local signatures obey the symmetric matchgate criterion. A supplied planar incidence layout therefore permits polynomial-time exact counting by planar matchgate contraction. A supplied polynomial-size drawing with k ordinary wire crossings yields at most `2^k` such contractions by the repair identity. Charge the construction of the representation, the cost of evaluating its terms, and exact recombination. The bound becomes polynomial for `k=O(log n)`. The general planar contraction theorem is an external result. The included Lean code checks the finite Walsh table, residuals, closure and repair. [Symmetric matchgates](https://theoryofcomputing.org/articles/v010a007/) · [Planar Boolean counting CSP](https://doi.org/10.1137/17M1131672)

## Seeded test and a scaling control

The Python replay uses seed 526 for 128 random 3-SAT formulas, each with six variables and 28 clauses. It samples three distinct variable indices per clause and an independent sign for each literal. With the reference fixed to zero, replace a clause `a or b or c` by `exists t, NAE(a,b,t) and NAE(!t,c,0)`. The replay checks each of the eight local cases. Literals and their complements are evaluated directly on the original assignment. The clause auxiliaries are private. It compares the original visible truth table to the Fano-covered split on all 8,192 assignments. All comparisons passed, with 88 satisfiable formulas and 40 unsatisfiable formulas. The counting multiplier applies at the NAE stage because different 3-SAT readouts can have different numbers of split-variable witnesses.

This pilot uses exhaustive evaluation of the original variables and a direct cover construction. It measures preservation of witnesses and counts. Neither the pilot nor a convergence curve for greedy replacement establishes a worst-case decision-time bound.

For a separate exact control, use a loose chain of m reports `NAE(x[i-1],y[i],x[i])`. Every prescribed mark word is forced by some readout. At each link make precisely the selected occurrence differ from its anchor. The replay checks all 4,096 words for m=12. A linear construction sets every x to a carried pole and every y to its complement.

There is also a lower bound for an explicit union of affine sectors that preserves every readout. Recode each link by `(y[i] xor x[i-1], x[i] xor x[i-1])`, retaining the first pole. This is an invertible binary linear change of coordinates. Each pair may be 01, 10 or 11. A binary affine subspace lying in this support projects on each pair to an affine set of at most two points. Each affine sector covers at most `2 * 2^m` of the `2 * 3^m` legal readouts. Such a cover needs at least `ceil((3/2)^m)` sectors, even on this easy chain. This counting argument concerns global explicit affine covers and is supplied as prose.

## Research comparison

Option B supplies exact boundary signatures and basis changes. Option C charges the representation, including the work of finding and evaluating any correction sectors. The chain–star experiment asks for the cost of moving between legal readouts under specified edits. The holographic gambit asks when a signed quantity can detect the existence of a legal readout after gluing.

A next target is to recognize when several crossings have a shared correction term or cancel after an admissible Fano replacement. Start with two consecutive exchanges of the same carried pair, whose signs multiply to one, and compare with crossings on distinct pairs. Require correctness after external closure, give the recognized family and the construction cost, and compare term counts to the `2^k` expansion.

## Replay

From the Omega Codex root at the reviewed revision, build the imported modules and run the file with an absolute path to the extracted copy.

```sh
lake build Computation.WitnessedDifferenceErasure Computation.PolyTimeClasses LGGR.PrimitiveDifference
lake env lean /path/to/FanoRetractionProbe.lean
python /path/to/check_gambit.py
```

The probe compiled with Lean 4.33.0. Its 19 printed public theorems use only `propext` and `Quot.sound` where an axiom is needed. The independent Python output is recorded in `expected.json`.
````````

## `sources/review_526_witnesses/README.md`

<a id="sources-review-526-witnesses-README-md"></a>

- sha256: `123d620df73d40b72a89cbc1e73c7d6551e47fece1f06afd56050a23d2e588d4`
- bytes: 3659

````````
# Review companion for Omega Codex PR 526

Reviewed commit `759656e04e1d39041c62c7a1b85d7e614434380c`.

Run `python check_526.py` from the extracted folder for the standalone finite witnesses. From the Omega Codex repository root at the reviewed commit, build `lake build Computation.LocalReplacementObstructions` and run `lake env lean /path/to/Review526.lean` with the repository's Lean 4.33.0 toolchain.

## Counting and arity

Take three distinct boundary ports and an empty outside context. The two printed equations in paper §§1.3 and 3.2 predict 40 and 8. The observed counts are 10 for punctured Fano and 2 for double-punctured AG(2,3). The actual Lean statements filter the three ambient bits by equality. Identifying names while continuing to count three independent bits introduces a factor of four.

The Python check uses three disjoint copies of the ten-report patch, one per boundary coordinate. Each copy has one completion per pole. Ports 1, 2, 3 and 6 agree with port 0. Ports 4, 5, 7 and 8 disagree. For each forbidden antipodal pair, choose its representative starting with 0 and add one NAE row through the corresponding signed copy of each coordinate. That row excludes exactly the representative and its complement. Different added rows use fresh ports, so they preserve strict linearity. Exact enumeration checks all sixteen masks. Construction size is 27 vertices and 30 to 34 triples.

## The defect needed to change a readout

Join ten-report patches at equal-value ports. Take two distinct exposed equal-value ports as the observed boundary. Every satisfying boundary assignment has one completion. Hold a comparison occurrence fixed if the two endpoint readings are to be named entirely by agreement or disagreement. For each sequence of full readings changing one occurrence per step, count the violated NAE reports at each reading. Minimize the largest count over all sequences between the satisfying reading and its complement on the assembly.

* Chain of t copies. Identify port 1 of each copy with port 0 of the next. Flip the first entry and sweep the copies in the order recorded in `chain_route`. The last flip of a block is already the first flip of the next. All other blocks satisfy their reports, and the active block has at most two violations. This proves a peak at most 2 for every positive t.
* Star of t copies. Identify port 0 across all copies. Every path reversing the satisfying reading must flip that hub. In every incident block the two readings immediately before and after that step have at least two violations between them. Summing over the disjoint report sets gives at least 2t. One of those two readings therefore has at least t violations. The bound holds even for paths that revisit states.

Both assemblies have 8t + 1 ports, 10t reports, and the same exact two-port equality table. The Lean companion checks the local routes in both directions, every possible hub context, the sum and maximum bounds for lists of arbitrary length, and the empty-context count regressions. The all-length chain gluing argument above is mathematical prose. The Python file additionally checks assembled chains through 25 copies at the listed sizes.

The next conjecture concerns the same gap with a uniform bound on the number of reports containing each occurrence. A candidate construction uses a bounded-degree expander as the graph of blocks, assigning a distinct equal-value port to each incident edge. Two adjacent satisfied blocks must agree. A proof would have to show that every one-occurrence path reverses through a linear-sized set of violated blocks. Its cost measure is simultaneous violated reports.
````````

