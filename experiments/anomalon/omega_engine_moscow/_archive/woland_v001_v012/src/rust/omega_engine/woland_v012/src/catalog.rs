//! Static metadata extracted from the pinned PFP YAML tree.

pub(super) struct Stage {
    pub id: u8,
    pub file: &'static str,
    pub requires: &'static [u8],
    pub executor: &'static str,
    pub seat: Option<&'static str>,
    pub blob: &'static str,
}

pub(super) const STAGES: &[Stage] = &[
    Stage {
        id: 1,
        file: "stage_1_admit.yaml",
        requires: &[],
        executor: "host",
        seat: None,
        blob: "76dfedd94a67e19b1f4d287a8a5d69fe3c5e4853",
    },
    Stage {
        id: 2,
        file: "stage_2_ideation.yaml",
        requires: &[1],
        executor: "model",
        seat: Some("seat_begemot"),
        blob: "2cd2e5d79f4165d28b33e02912898232db099c42",
    },
    Stage {
        id: 3,
        file: "stage_3_audit.yaml",
        requires: &[1, 2],
        executor: "model",
        seat: Some("seat_koroviev"),
        blob: "30e8da80cd266a847dedad8c468f0e0724794d3e",
    },
    Stage {
        id: 4,
        file: "stage_4_l2_extraction.yaml",
        requires: &[2, 3],
        executor: "model",
        seat: Some("seat_begemot"),
        blob: "2994fe19df2362875d21efb9442597e0a793d5a9",
    },
    Stage {
        id: 5,
        file: "stage_5_evaluation.yaml",
        requires: &[2, 4],
        executor: "host",
        seat: Some("seat_woland"),
        blob: "f4008a7959fc0b2bf8ad7d88a975dacef63407eb",
    },
    Stage {
        id: 6,
        file: "stage_6_adversarial.yaml",
        requires: &[2, 4, 5],
        executor: "model",
        seat: Some("seat_margarita"),
        blob: "03d996993b7f6334829e30e8015beb40e713a496",
    },
    Stage {
        id: 7,
        file: "stage_7_challenge_replay.yaml",
        requires: &[4, 5, 6],
        executor: "host",
        seat: None,
        blob: "7bbf51f4ee7b1e4526e092643d64c67b1731b54a",
    },
    Stage {
        id: 8,
        file: "stage_8_selection.yaml",
        requires: &[5, 7],
        executor: "host",
        seat: Some("seat_the_master"),
        blob: "134d68c3fff174d66baf13e013c4406503690669",
    },
    Stage {
        id: 9,
        file: "stage_9_receipt.yaml",
        requires: &[1, 5, 7],
        executor: "host",
        seat: None,
        blob: "457c0435968293959981264d98892b0aa2c7262e",
    },
    Stage {
        id: 10,
        file: "stage_10_hand_off.yaml",
        requires: &[9],
        executor: "host",
        seat: None,
        blob: "89463e6e025f3dc44eb07ad95108650f5af2dddb",
    },
    Stage {
        id: 11,
        file: "stage_11_evidence_plan.yaml",
        requires: &[9],
        executor: "model",
        seat: None,
        blob: "730aedba4e098090357d8e899158ba16a516bea5",
    },
];

// (manifest id, contract path relative to modes/, Git blob id)
pub(super) const MODES: &[(u64, &str, &str)] = &[
    (
        1,
        "mode_01_hieroglyphics_and_glyph_alphabets/contract.yaml",
        "937471ad928b1ee01f5054f4a637569db17909f5",
    ),
    (
        2,
        "mode_02_packets_and_sealed_envelopes/contract.yaml",
        "297b5d9fe5f7d79ccdb5add689aa93f6d7a8a8b6",
    ),
    (
        3,
        "mode_03_attention_head_and_logit_steering/contract.yaml",
        "d9ebf76bf4b77355901837a6a927e96df515d4f3",
    ),
    (
        4,
        "mode_04_epistemic_antibody_injections/contract.yaml",
        "8e7e5637487ed1eaf60ec393d7c2a4460d2b7346",
    ),
    (
        5,
        "mode_05_skill_injection_and_operad_morphisms/contract.yaml",
        "bb9fe64a991cd60d1c5574ecda30989be1d8ab43",
    ),
    (
        6,
        "mode_06_cot_scratchpad_boundary_probes/contract.yaml",
        "27b14b889e27aa04dd838e2f429596ebcc03f722",
    ),
    (
        7,
        "mode_07_sn_permutation_and_braid_equivariance/contract.yaml",
        "d9e41a596d6acac9a08ff630ed92d780c3a357cc",
    ),
    (
        8,
        "mode_08_discrete_cochain_involutions/contract.yaml",
        "412634996daa94216604a46dba1f724aeca53320",
    ),
    (
        9,
        "mode_09_lean4_proof_kernel_elaboration/contract.yaml",
        "dc482d285aa176f4185a0df80c2947ab20ebe614",
    ),
    (
        10,
        "mode_10_cemetery_dag_mining/contract.yaml",
        "a546329df6a5f338a573b4cf6cd85bd0c12dcaef",
    ),
    (
        11,
        "mode_11_woland_adversarial_tribunal/contract.yaml",
        "ba2ce101dc657327fb39540c9d14f55269a541cc",
    ),
    (
        12,
        "mode_12_simplicial_triangulation_and_regge/contract.yaml",
        "a0fd68ca5df2210f53bd9e1aa0512fff15b637d8",
    ),
    (
        13,
        "mode_13_normal_form_confluent_chase/contract.yaml",
        "142fe8cdd0832c609d46e0a51f319c11b1da35f7",
    ),
    (
        14,
        "mode_14_fail_closed_typed_refusal/contract.yaml",
        "6f8804ce2e7266d2d949577b6a4b4ef53fef5225",
    ),
    (
        15,
        "mode_15_interactive_tui_repl_board/contract.yaml",
        "eb0d4d3ae52ae1f3e249be0506fc8ba914790559",
    ),
    (
        16,
        "mode_16_4e_cognitive_autopoiesis/contract.yaml",
        "b88ee4781eea2745ef6f0ab0b0689d167653898c",
    ),
    (
        17,
        "mode_17_polygraph_confluence_consensus/contract.yaml",
        "4293d2e1517c1952710a9fa4adb7d7f231b6c1df",
    ),
    (
        18,
        "mode_18_mub6_moduli_variety/contract.yaml",
        "78e114cc46ee8acd8f9ce613103b8b25c123788f",
    ),
    (
        19,
        "mode_19_genesis_first_cut_arb/contract.yaml",
        "23ee40906a6cd1c55f23452f26ad0fe73f9763ad",
    ),
    (
        20,
        "mode_20_multi_agent_debate_oversight/contract.yaml",
        "35e799745a39e18a20b15eba85d96b1632d02f21",
    ),
];
