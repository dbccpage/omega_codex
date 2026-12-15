# Machine indexes

Each section is one source file, with its wording kept.

<a id="lambda_taxonomy.json"></a>

## lambda_taxonomy.json

{
  "$schema": "anomalon_lambda_taxonomy_v2",
  "generated_at": "2026-02-19T20:52:14.114765+00:00",
  "generator": "scripts/build_lambda_taxonomy.py",
  "summary": {
    "total_lambda_slots": 420,
    "active_lambdas": 36,
    "unassigned_ranges": 21,
    "unassigned_count": 384,
    "hardened_solutions": 30,
    "rule_implementations": 18,
    "invariant_files": 28,
    "meta9_10_kernels": 6,
    "total_morphisms_extracted": 307
  },
  "pyramid": {
    "description": "UROS Lambda Pyramid — 8 tiers from Concrete to Meta6",
    "tiers": {
      "Tier1_Concrete": {
        "range": "Λ1–Λ100",
        "label": "Concrete Physics & Math"
      },
      "Tier2_Structural": {
        "range": "Λ101–Λ200",
        "label": "Structural & Universal"
      },
      "Tier3_CrossDomain": {
        "range": "Λ201–Λ300",
        "label": "Cross-Domain & Transcendent"
      },
      "Tier4_Universe": {
        "range": "Λ301–Λ325",
        "label": "Grand Codex (kernel-of-kernels)"
      },
      "Tier5_Omniverse": {
        "range": "Λ326–Λ350",
        "label": "MMO & UMI"
      },
      "Tier6_AbstractionField": {
        "range": "Λ351–Λ400",
        "label": "Trans-Abstraction & Omni-Field"
      },
      "Tier7_Meta5": {
        "range": "ΛMETA5-1–ΛMETA5-25",
        "label": "Meta5 Coherence"
      },
      "Tier8_Meta6": {
        "range": "Λ401–Λ420",
        "label": "Meta6 Field-of-Fields"
      }
    },
    "codex_tiers": [
      {
        "id": 1,
        "name": "Series Analysis",
        "path": "tiers/t01_series",
        "label": "t01_series"
      },
      {
        "id": 3,
        "name": "Advanced Mathematics",
        "path": "tiers/t03_advanced_math",
        "label": "t03_advanced_math"
      },
      {
        "id": 5,
        "name": "GR & Differential Topology",
        "path": "tiers/t05_gr_difftop",
        "label": "t05_gr_difftop"
      },
      {
        "id": 7,
        "name": "Computational-Pedagogical-Linguistic",
        "path": "tiers/t07_computational",
        "label": "t07_computational"
      },
      {
        "id": 8,
        "name": "Meta-Architectural",
        "path": "tiers/t08_meta_architectural",
        "label": "t08_meta_architectural"
      },
      {
        "id": 9,
        "name": "Meta-Meta-Orchestrator (MMO)",
        "path": "tiers/t09_meta_orchestrator",
        "label": "t09_meta_orchestrator"
      },
      {
        "id": 10,
        "name": "Russian Science (RU-SCI)",
        "path": "tiers/t10_russian_science",
        "label": "t10_russian_science"
      },
      {
        "id": 11,
        "name": "UMI & RUPED",
        "path": "tiers/t11_umi_ruped",
        "label": "t11_umi_ruped"
      },
      {
        "id": 13,
        "name": "RU-Textbook",
        "path": "tiers/t13_ru_textbook",
        "label": "t13_ru_textbook"
      },
      {
        "id": 14,
        "name": "Universal Reasoning OS (UROS)",
        "path": "tiers/t14_uros",
        "label": "t14_uros"
      },
      {
        "id": 15,
        "name": "Structural Meta-Reasoning",
        "path": "tiers/t15_structural_meta",
        "label": "t15_structural_meta"
      },
      {
        "id": 17,
        "name": "Meta9 Governance",
        "path": "tiers/t17_governance",
        "label": "t17_governance"
      },
      {
        "id": 18,
        "name": "Meta10 Anomalon",
        "path": "tiers/t18_anomalon",
        "label": "t18_anomalon"
      }
    ]
  },
  "lambdas": [
    {
      "id": 1,
      "symbol": "Lambda_power",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "Identity",
      "codex_tier": 1,
      "codex_file": "tiers/t01_series/sevenfold_engine.md",
      "agent": "sovereign",
      "skills": [
        "validation",
        "identity"
      ],
      "purity": "pure",
      "fuel_cost": 0,
      "meta_tags": [
        "M-Identity",
        "M-Structural"
      ],
      "description": "Identity Lambda — maps file content to symbolic name. Ensures title matches file stem and file_name matches actual filename.",
      "proofs": {
        "latches": [
          "domain/invariants/latch.py::identity_check"
        ],
        "monitors": [
          "title == stem(file_name)"
        ],
        "witness_keys": [
          "field",
          "expected",
          "actual"
        ]
      },
      "manifest_status": "stable"
    },
    {
      "id": 2,
      "symbol": "Lambda_integral",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "Integral Test",
      "codex_tier": 1,
      "codex_file": "tiers/t01_series/sevenfold_engine.md"
    },
    {
      "id": 3,
      "symbol": "Lambda_cmp",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "Comparison",
      "codex_tier": 1,
      "codex_file": "tiers/t01_series/sevenfold_engine.md"
    },
    {
      "id": 4,
      "symbol": "Lambda_alt",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "Enumeration",
      "codex_tier": 1,
      "codex_file": "tiers/t01_series/sevenfold_engine.md",
      "agent": "sovereign",
      "skills": [
        "validation",
        "enumeration"
      ],
      "purity": "pure",
      "fuel_cost": 0,
      "meta_tags": [
        "M-Enumeration",
        "M-Lifecycle"
      ],
      "description": "Enumeration Lambda — validates field values against finite categorical domains. Enforces lifecycle states and UROS tier compliance.",
      "proofs": {
        "latches": [
          "domain/invariants/latch.py::enum_check"
        ],
        "monitors": [
          "status ∈ {Goo, Mature, Crystallized, PROBATIONARY}",
          "invariance_level ∈ Tier[0..10]"
        ],
        "witness_keys": [
          "field",
          "value",
          "allowed_values"
        ]
      },
      "manifest_status": "stable"
    },
    {
      "id": 5,
      "symbol": "Lambda_diff",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "Differentiation",
      "codex_tier": 1,
      "codex_file": "tiers/t01_series/sevenfold_engine.md"
    },
    {
      "id": 6,
      "symbol": "Lambda_asymp",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "Asymptotic Extraction",
      "codex_tier": 1,
      "codex_file": "tiers/t01_series/sevenfold_engine.md",
      "council": {
        "council_id": "L3-ERC",
        "council_code": "ERC",
        "council_name": "Episteme (ERC)",
        "council_level": 3,
        "council_role": "Knowledge."
      }
    },
    {
      "id": 7,
      "symbol": "Lambda_closed",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "Closed-Form Recognition",
      "codex_tier": 1,
      "codex_file": "tiers/t01_series/sevenfold_engine.md",
      "council": {
        "council_id": "L3-ERC",
        "council_code": "ERC",
        "council_name": "Episteme (ERC)",
        "council_level": 3,
        "council_role": "Knowledge."
      }
    },
    {
      "id": 10,
      "symbol": "Lambda_10_TBD",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "LocalRewrite",
      "agent": "monkey",
      "skills": [
        "expand",
        "patching"
      ],
      "purity": "pure",
      "fuel_cost": 1,
      "meta_tags": [
        "M-Locality",
        "M-PatchBudget"
      ],
      "description": "",
      "proofs": {
        "latches": [
          "src/anomalon/latches/monkey_latches.py::local_only",
          "src/anomalon/latches/monkey_latches.py::exact_patch_count"
        ],
        "monitors": [],
        "witness_keys": [
          "constraint",
          "route_id",
          "reason"
        ]
      },
      "manifest_status": "stable"
    },
    {
      "id": 12,
      "symbol": "Lambda_12_TBD",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "LocalExtractFunction",
      "agent": "monkey",
      "skills": [
        "expand",
        "patching"
      ],
      "purity": "pure",
      "fuel_cost": 1,
      "meta_tags": [
        "M-Locality"
      ],
      "description": "",
      "proofs": {
        "latches": [
          "src/anomalon/latches/monkey_latches.py::local_only"
        ],
        "monitors": [],
        "witness_keys": [
          "constraint",
          "route_id"
        ]
      },
      "manifest_status": "stable",
      "council": {
        "council_id": "L2-LGS",
        "council_code": "LGS",
        "council_name": "Logos Council",
        "council_level": 2,
        "council_role": "Technical correctness; logical coherence; mathematical structure."
      }
    },
    {
      "id": 14,
      "symbol": "Lambda_14_TBD",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "LocalRefactorImports",
      "agent": "monkey",
      "skills": [
        "expand",
        "patching"
      ],
      "purity": "pure",
      "fuel_cost": 1,
      "meta_tags": [
        "M-Locality",
        "M-PatchBudget"
      ],
      "description": "",
      "proofs": {
        "latches": [
          "src/anomalon/latches/monkey_latches.py::local_only",
          "src/anomalon/latches/monkey_latches.py::exact_patch_count"
        ],
        "monitors": [],
        "witness_keys": [
          "constraint",
          "route_id"
        ]
      },
      "manifest_status": "stable",
      "council": {
        "council_id": "L3-ECON",
        "council_code": "ECON",
        "council_name": "Oikonomia",
        "council_level": 3,
        "council_role": "Economy / Pricing."
      }
    },
    {
      "id": 20,
      "symbol": "Lambda_20_TBD",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "Sovereign",
      "agent": "sovereign",
      "skills": [
        "validation",
        "anchoring"
      ],
      "purity": "pure",
      "fuel_cost": 0,
      "meta_tags": [
        "M-Sovereign",
        "M-Manifold",
        "M-Grounding"
      ],
      "description": "Sovereign Lambda — anchors metadata to physical manifold. Validates file_location paths, logic_system formalism, and substrate runtime.",
      "proofs": {
        "latches": [
          "domain/invariants/latch.py::path_check",
          "domain/invariants/latch.py::substrate_check"
        ],
        "monitors": [
          "file_location ∈ ValidPaths",
          "logic_system ∈ CategoricalLogics",
          "substrate ∈ PhysicalSubstrates"
        ],
        "witness_keys": [
          "field",
          "value",
          "manifold_anchor"
        ]
      },
      "manifest_status": "stable"
    },
    {
      "id": 40,
      "symbol": "Lambda_40_TBD",
      "uros_tier": "Tier1_Concrete",
      "status": "ACTIVE",
      "name": "LocalizeGlobals",
      "agent": "monkey",
      "skills": [
        "expand",
        "patching"
      ],
      "purity": "pure",
      "fuel_cost": 1,
      "meta_tags": [
        "M-Locality",
        "M-NoGlobal"
      ],
      "description": "",
      "proofs": {
        "latches": [
          "src/anomalon/latches/monkey_latches.py::local_only",
          "src/anomalon/latches/sentinel_latches.py::no_global_mutable"
        ],
        "monitors": [],
        "witness_keys": [
          "constraint",
          "route_id",
          "reason"
        ]
      },
      "manifest_status": "experimental"
    },
    {
      "id": 120,
      "symbol": "Lambda_120_TBD",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "PruneToSchema",
      "agent": "jester",
      "skills": [
        "prune",
        "curation"
      ],
      "purity": "pure",
      "fuel_cost": 1,
      "meta_tags": [
        "M-ReportSchema"
      ],
      "description": "",
      "proofs": {
        "latches": [
          "src/anomalon/latches/jester_latches.py::prune_schema_ok"
        ],
        "monitors": [],
        "witness_keys": [
          "constraint",
          "route_id"
        ]
      },
      "manifest_status": "stable"
    },
    {
      "id": 140,
      "symbol": "Lambda_140_TBD",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "AllowlistedTags",
      "agent": "jester",
      "skills": [
        "prune",
        "curation"
      ],
      "purity": "pure",
      "fuel_cost": 1,
      "meta_tags": [
        "M-AllowedTags"
      ],
      "description": "",
      "proofs": {
        "latches": [
          "src/anomalon/latches/jester_latches.py::allowed_tags"
        ],
        "monitors": [],
        "witness_keys": [
          "constraint",
          "route_id"
        ]
      },
      "manifest_status": "stable"
    },
    {
      "id": 151,
      "symbol": "Lambda_compress",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "Master Structural Compression",
      "codex_tier": 14,
      "codex_file": "tiers/t14_uros/uros_structural_compress_expand_metatrans_repswitch.md"
    },
    {
      "id": 152,
      "symbol": "Lambda_expand",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "Master Structural Expansion",
      "codex_tier": 14,
      "codex_file": "tiers/t14_uros/uros_structural_compress_expand_metatrans_repswitch.md"
    },
    {
      "id": 153,
      "symbol": "Lambda_metatrans",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "Master Meta-Translation",
      "codex_tier": 14,
      "codex_file": "tiers/t14_uros/uros_structural_compress_expand_metatrans_repswitch.md"
    },
    {
      "id": 154,
      "symbol": "Lambda_repswitch",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "Master Representation Switching",
      "codex_tier": 14,
      "codex_file": "tiers/t14_uros/uros_structural_compress_expand_metatrans_repswitch.md"
    },
    {
      "id": 155,
      "symbol": "Lambda_align",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "Master Structural Alignment",
      "codex_tier": 14,
      "codex_file": "tiers/t14_uros/uros_alignment_concept_reason_explain.md"
    },
    {
      "id": 156,
      "symbol": "Lambda_concept_gen",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "Master Concept Generator",
      "codex_tier": 14,
      "codex_file": "tiers/t14_uros/uros_alignment_concept_reason_explain.md"
    },
    {
      "id": 157,
      "symbol": "Lambda_reason_pattern",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "Master Reasoning Pattern",
      "codex_tier": 14,
      "codex_file": "tiers/t14_uros/uros_alignment_concept_reason_explain.md"
    },
    {
      "id": 158,
      "symbol": "Lambda_explain_gen",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "Master Explanation Generator",
      "codex_tier": 14,
      "codex_file": "tiers/t14_uros/uros_alignment_concept_reason_explain.md"
    },
    {
      "id": 159,
      "symbol": "Lambda_UROS_verify",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "Master Verification",
      "codex_tier": 14,
      "codex_file": "tiers/t14_uros/uros_verification_synthesis.md"
    },
    {
      "id": 160,
      "symbol": "Lambda_UROS_synth",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "Master Synthesis",
      "codex_tier": 14,
      "codex_file": "tiers/t14_uros/uros_verification_synthesis.md"
    },
    {
      "id": 200,
      "symbol": "Lambda_200_TBD",
      "uros_tier": "Tier2_Structural",
      "status": "ACTIVE",
      "name": "PurgeGlobals",
      "agent": "sentinel",
      "skills": [
        "compress",
        "lint"
      ],
      "purity": "pure",
      "fuel_cost": 2,
      "meta_tags": [
        "M-NoGlobal"
      ],
      "description": "",
      "proofs": {
        "latches": [
          "src/anomalon/latches/sentinel_latches.py::no_global_mutable"
        ],
        "monitors": [],
        "witness_keys": [
          "constraint",
          "route_id",
          "reason"
        ]
      },
      "manifest_status": "stable"
    },
    {
      "id": 205,
      "symbol": "Lambda_205_TBD",
      "uros_tier": "Tier3_CrossDomain",
      "status": "ACTIVE",
      "name": "RejectNondeterminism",
      "agent": "sentinel",
      "skills": [
        "compress",
        "lint"
      ],
      "purity": "pure",
      "fuel_cost": 1,
      "meta_tags": [
        "M-Determinism",
        "M-NoGlobal"
      ],
      "description": "",
      "proofs": {
        "latches": [
          "src/anomalon/latches/sentinel_latches.py::no_nondeterminism",
          "src/anomalon/latches/sentinel_latches.py::no_global_mutable"
        ],
        "monitors": [],
        "witness_keys": [
          "seed",
          "reason"
        ]
      },
      "manifest_status": "experimental"
    },
    {
      "id": 220,
      "symbol": "Lambda_220_TBD",
      "uros_tier": "Tier3_CrossDomain",
      "status": "ACTIVE",
      "name": "SnapFloatGrid",
      "agent": "sentinel",
      "skills": [
        "compress",
        "lint"
      ],
      "purity": "pure",
      "fuel_cost": 2,
      "meta_tags": [
        "M-SnapFloats"
      ],
      "description": "",
      "proofs": {
        "latches": [
          "src/anomalon/latches/sentinel_latches.py::floats_on_grid"
        ],
        "monitors": [],
        "witness_keys": [
          "constraint",
          "route_id"
        ]
      },
      "manifest_status": "stable"
    },
    {
      "id": 260,
      "symbol": "Lambda_260_TBD",
      "uros_tier": "Tier3_CrossDomain",
      "status": "ACTIVE",
      "name": "AtomicCommit",
      "agent": "sentinel",
      "skills": [
        "compress",
        "commit"
      ],
      "purity": "reads_fs",
      "fuel_cost": 3,
      "meta_tags": [
        "M-Atomicity",
        "M-Witness-Path"
      ],
      "description": "",
      "proofs": {
        "latches": [],
        "monitors": [],
        "witness_keys": [
          "node",
          "pre",
          "post"
        ]
      },
      "manifest_status": "experimental"
    },
    {
      "id": 265,
      "symbol": "Lambda_265_TBD",
      "uros_tier": "Tier3_CrossDomain",
      "status": "ACTIVE",
      "name": "AtomicFSOpsCheck",
      "agent": "sentinel",
      "skills": [
        "compress",
        "commit"
      ],
      "purity": "reads_fs",
      "fuel_cost": 2,
      "meta_tags": [
        "M-Atomicity",
        "M-Witness-Path"
      ],
      "description": "",
      "proofs": {
        "latches": [
          "src/anomalon/latches/sentinel_latches.py::atomic_fs_ops"
        ],
        "monitors": [],
        "witness_keys": [
          "node",
          "pre",
          "post"
        ]
      },
      "manifest_status": "experimental"
    },
    {
      "id": 300,
      "symbol": "Lambda_300_TBD",
      "uros_tier": "Tier3_CrossDomain",
      "status": "ACTIVE",
      "name": "BindBudgeted",
      "agent": "router",
      "skills": [
        "composition",
        "budgeting"
      ],
      "purity": "pure",
      "fuel_cost": 1,
      "meta_tags": [
        "M-Fuel",
        "M-Trace"
      ],
      "description": "",
      "proofs": {
        "latches": [],
        "monitors": [
          "Always(fuel[t+1] < fuel[t])"
        ],
        "witness_keys": [
          "route_id"
        ]
      },
      "manifest_status": "stable"
    },
    {
      "id": 305,
      "symbol": "Lambda_305_TBD",
      "uros_tier": "Tier4_Universe",
      "status": "ACTIVE",
      "name": "GuardedExecute",
      "agent": "router",
      "skills": [
        "composition",
        "budgeting"
      ],
      "purity": "pure",
      "fuel_cost": 1,
      "meta_tags": [
        "M-Timeout",
        "M-Resource-Ceiling"
      ],
      "description": "",
      "proofs": {
        "latches": [],
        "monitors": [],
        "witness_keys": [
          "timeout_ms",
          "cpu_ms",
          "rss_kb"
        ]
      },
      "manifest_status": "experimental"
    },
    {
      "id": 320,
      "symbol": "Lambda_320_TBD",
      "uros_tier": "Tier4_Universe",
      "status": "ACTIVE",
      "name": "TellCapped",
      "agent": "router",
      "skills": [
        "budgeting"
      ],
      "purity": "pure",
      "fuel_cost": 0,
      "meta_tags": [
        "M-LogBudget"
      ],
      "description": "",
      "proofs": {
        "latches": [],
        "monitors": [],
        "witness_keys": []
      },
      "manifest_status": "stable"
    },
    {
      "id": 340,
      "symbol": "Lambda_340_TBD",
      "uros_tier": "Tier5_Omniverse",
      "status": "ACTIVE",
      "name": "AREBoundedLiveness",
      "agent": "are",
      "skills": [
        "audit",
        "synthesis"
      ],
      "purity": "pure",
      "fuel_cost": 0,
      "meta_tags": [
        "M-Temporal-Trace"
      ],
      "description": "",
      "proofs": {
        "latches": [],
        "monitors": [
          "Always(ARE ⇒ Eventually≤2 (Commit ∨ Abort))"
        ],
        "witness_keys": []
      },
      "manifest_status": "stable"
    },
    {
      "id": 360,
      "symbol": "Lambda_360_TBD",
      "uros_tier": "Tier6_AbstractionField",
      "status": "ACTIVE",
      "name": "ExplainOnFail",
      "agent": "router",
      "skills": [
        "explanation"
      ],
      "purity": "pure",
      "fuel_cost": 0,
      "meta_tags": [
        "M-Witness-Explain"
      ],
      "description": "",
      "proofs": {
        "latches": [],
        "monitors": [],
        "witness_keys": [
          "constraint",
          "route_id",
          "reason"
        ]
      },
      "manifest_status": "stable"
    },
    {
      "id": 380,
      "symbol": "Lambda_380_TBD",
      "uros_tier": "Tier6_AbstractionField",
      "status": "ACTIVE",
      "name": "VerifyMerklePath",
      "agent": "governance",
      "skills": [
        "witnessing"
      ],
      "purity": "pure",
      "fuel_cost": 0,
      "meta_tags": [
        "M-Witness-Path"
      ],
      "description": "",
      "proofs": {
        "latches": [],
        "monitors": [],
        "witness_keys": [
          "node",
          "pre",
          "post"
        ]
      },
      "manifest_status": "stable"
    },
    {
      "id": 400,
      "symbol": "Lambda_400_TBD",
      "uros_tier": "Tier6_AbstractionField",
      "status": "ACTIVE",
      "name": "BaselineCompliance",
      "agent": "policy",
      "skills": [
        "compliance"
      ],
      "purity": "pure",
      "fuel_cost": 0,
      "meta_tags": [
        "M-Genesis-Check"
      ],
      "description": "",
      "proofs": {
        "latches": [],
        "monitors": [],
        "witness_keys": []
      },
      "manifest_status": "stable"
    }
  ],
  "unassigned_ranges": [
    {
      "range": "Λ8–Λ9",
      "count": 2,
      "uros_tier": "Tier1_Concrete",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ11–Λ11",
      "count": 1,
      "uros_tier": "Tier1_Concrete",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ13–Λ13",
      "count": 1,
      "uros_tier": "Tier1_Concrete",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ15–Λ19",
      "count": 5,
      "uros_tier": "Tier1_Concrete",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ21–Λ39",
      "count": 19,
      "uros_tier": "Tier1_Concrete",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ41–Λ119",
      "count": 79,
      "uros_tier": "Tier1_Concrete",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ121–Λ139",
      "count": 19,
      "uros_tier": "Tier2_Structural",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ141–Λ150",
      "count": 10,
      "uros_tier": "Tier2_Structural",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ161–Λ199",
      "count": 39,
      "uros_tier": "Tier2_Structural",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ201–Λ204",
      "count": 4,
      "uros_tier": "Tier3_CrossDomain",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ206–Λ219",
      "count": 14,
      "uros_tier": "Tier3_CrossDomain",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ221–Λ259",
      "count": 39,
      "uros_tier": "Tier3_CrossDomain",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ261–Λ264",
      "count": 4,
      "uros_tier": "Tier3_CrossDomain",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ266–Λ299",
      "count": 34,
      "uros_tier": "Tier3_CrossDomain",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ301–Λ304",
      "count": 4,
      "uros_tier": "Tier4_Universe",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ306–Λ319",
      "count": 14,
      "uros_tier": "Tier4_Universe",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ321–Λ339",
      "count": 19,
      "uros_tier": "Tier4_Universe",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ341–Λ359",
      "count": 19,
      "uros_tier": "Tier5_Omniverse",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ361–Λ379",
      "count": 19,
      "uros_tier": "Tier6_AbstractionField",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ381–Λ399",
      "count": 19,
      "uros_tier": "Tier6_AbstractionField",
      "status": "UNASSIGNED"
    },
    {
      "range": "Λ401–Λ420",
      "count": 20,
      "uros_tier": "Tier8_Meta6",
      "status": "UNASSIGNED"
    }
  ],
  "meta_kernels": [
    {
      "id": 901,
      "meta_tier": "meta9",
      "tier_id": 17,
      "kernel_name": "Global Invariants",
      "symbol": "Lambda_constitution",
      "role": "Defines and enforces global invariants across all tiers (1–8, Meta-10)."
    },
    {
      "id": 902,
      "meta_tier": "meta9",
      "tier_id": 17,
      "kernel_name": "Meta-Drift Detection",
      "symbol": "Lambda_drift",
      "role": "Detects slow drift, instability, or contradiction between meta-layers (5–8)."
    },
    {
      "id": 903,
      "meta_tier": "meta9",
      "tier_id": 17,
      "kernel_name": "Cross-Meta Arbitration",
      "symbol": "Lambda_arbitrate",
      "role": "Resolves conflicts when Meta-5, Meta-6, Meta-7, Meta-8 disagree."
    },
    {
      "id": 904,
      "meta_tier": "meta9",
      "tier_id": 17,
      "kernel_name": "Complexity Budgeting",
      "symbol": "Lambda_budget",
      "role": "Keeps total complexity, depth, and load within human-usable bounds."
    },
    {
      "id": 905,
      "meta_tier": "meta9",
      "tier_id": 17,
      "kernel_name": "Evolution Policy",
      "symbol": "Lambda_evolve",
      "role": "Governs how new Lambdas/meta-layers are added, deprecated, or fused."
    },
    {
      "id": "Ω",
      "meta_tier": "meta10",
      "tier_id": 18,
      "kernel_name": "Anomalon",
      "symbol": "Lambda_Ω",
      "role": "Represents the pre-distinction, pre-geometry, pre-semantic state from which all manifolds and Lambdas become possible.",
      "type": "pre-kernel"
    }
  ],
  "rule_implementations": [
    {
      "file": "domain/rules/bifurcation_efficiency.py",
      "stem": "bifurcation_efficiency",
      "meta_layer": null,
      "title": "bifurcation_efficiency",
      "status": "Goo",
      "invariance_level": "Tier 0",
      "lines": 599,
      "bytes": 21524
    },
    {
      "file": "domain/rules/canonical_lambdas.py",
      "stem": "canonical_lambdas",
      "meta_layer": null,
      "title": "canonical_lambdas",
      "status": "Mature",
      "invariance_level": "Tier 0",
      "lines": 72,
      "bytes": 2382
    },
    {
      "file": "domain/rules/crystal_d2x_result_a.py",
      "stem": "crystal_d2x_result_a",
      "meta_layer": null,
      "title": "crystal_d2x_result_a",
      "status": "unknown",
      "invariance_level": null,
      "lines": 25,
      "bytes": 619
    },
    {
      "file": "domain/rules/crystal_engine_lifecycle.py",
      "stem": "crystal_engine_lifecycle",
      "meta_layer": null,
      "title": "crystal_engine_lifecycle",
      "status": "unknown",
      "invariance_level": null,
      "lines": 97,
      "bytes": 3039
    },
    {
      "file": "domain/rules/governance_checker.py",
      "stem": "governance_checker",
      "meta_layer": null,
      "title": "governance_checker",
      "status": "Mature",
      "invariance_level": "Tier 0",
      "lines": 399,
      "bytes": 11742
    },
    {
      "file": "domain/rules/k15_fusion.py",
      "stem": "k15_fusion",
      "meta_layer": "K15",
      "title": "k15_fusion",
      "status": "unknown",
      "invariance_level": null,
      "lines": 111,
      "bytes": 3622
    },
    {
      "file": "domain/rules/k1_invariant.py",
      "stem": "k1_invariant",
      "meta_layer": "K1",
      "title": "k1_invariant",
      "status": "unknown",
      "invariance_level": null,
      "lines": 94,
      "bytes": 3039
    },
    {
      "file": "domain/rules/k7_representation.py",
      "stem": "k7_representation",
      "meta_layer": "K7",
      "title": "k7_representation",
      "status": "unknown",
      "invariance_level": null,
      "lines": 90,
      "bytes": 3544
    },
    {
      "file": "domain/rules/kernels.py",
      "stem": "kernels",
      "meta_layer": null,
      "title": "kernels",
      "status": "unknown",
      "invariance_level": null,
      "lines": 42,
      "bytes": 1304
    },
    {
      "file": "domain/rules/m5_coherence.py",
      "stem": "m5_coherence",
      "meta_layer": "M5",
      "title": "m5_coherence",
      "status": "unknown",
      "invariance_level": null,
      "lines": 112,
      "bytes": 4029
    },
    {
      "file": "domain/rules/meta10_axioms.py",
      "stem": "meta10_axioms",
      "meta_layer": "Meta10",
      "title": "meta10_axioms",
      "status": "Mature",
      "invariance_level": "Tier 0",
      "lines": 302,
      "bytes": 8074
    },
    {
      "file": "domain/rules/meta6_supervisor.py",
      "stem": "meta6_supervisor",
      "meta_layer": "Meta6",
      "title": "meta6_supervisor",
      "status": "Mature",
      "invariance_level": "Tier 16",
      "lines": 273,
      "bytes": 8311
    },
    {
      "file": "domain/rules/meta7_pedagogy.py",
      "stem": "meta7_pedagogy",
      "meta_layer": "Meta7",
      "title": "meta7_pedagogy",
      "status": "Mature",
      "invariance_level": "Tier 8a",
      "lines": 290,
      "bytes": 8812
    },
    {
      "file": "domain/rules/meta8_cognitive.py",
      "stem": "meta8_cognitive",
      "meta_layer": "Meta8",
      "title": "meta8_cognitive",
      "status": "Mature",
      "invariance_level": "Tier 8a",
      "lines": 240,
      "bytes": 6838
    },
    {
      "file": "domain/rules/meta9_rules.py",
      "stem": "meta9_rules",
      "meta_layer": "Meta9",
      "title": "meta9_rules",
      "status": "Mature",
      "invariance_level": "Tier 0",
      "lines": 214,
      "bytes": 5659
    },
    {
      "file": "domain/rules/optimize_quantum_needle.py",
      "stem": "optimize_quantum_needle",
      "meta_layer": null,
      "title": "optimize_quantum_needle",
      "status": "Crystallized",
      "invariance_level": "Tier 0",
      "lines": 406,
      "bytes": 14431
    },
    {
      "file": "domain/rules/quantum_mutation.py",
      "stem": "quantum_mutation",
      "meta_layer": null,
      "title": "quantum_mutation_discriminator",
      "status": "Crystallized",
      "invariance_level": "Tier 0",
      "lines": 295,
      "bytes": 9622
    },
    {
      "file": "domain/rules/series.py",
      "stem": "series",
      "meta_layer": null,
      "title": "series",
      "status": "unknown",
      "invariance_level": null,
      "lines": 74,
      "bytes": 1950
    }
  ],
  "invariant_files": [
    {
      "file": "domain/invariants/algebras/catdsl.py",
      "stem": "catdsl",
      "bytes": 2032
    },
    {
      "file": "domain/invariants/bedrock.py",
      "stem": "bedrock",
      "bytes": 6442
    },
    {
      "file": "domain/invariants/bedrock_genesis.py",
      "stem": "bedrock_genesis",
      "bytes": 4164
    },
    {
      "file": "domain/invariants/catkit/core.py",
      "stem": "core",
      "bytes": 1475
    },
    {
      "file": "domain/invariants/coend_calculus.py",
      "stem": "coend_calculus",
      "bytes": 28769
    },
    {
      "file": "domain/invariants/cohomology.py",
      "stem": "cohomology",
      "bytes": 3135
    },
    {
      "file": "domain/invariants/combinators.py",
      "stem": "combinators",
      "bytes": 4794
    },
    {
      "file": "domain/invariants/constraints.py",
      "stem": "constraints",
      "bytes": 3655
    },
    {
      "file": "domain/invariants/cosmology.py",
      "stem": "cosmology",
      "bytes": 6021
    },
    {
      "file": "domain/invariants/embodiment.py",
      "stem": "embodiment",
      "bytes": 4985
    },
    {
      "file": "domain/invariants/errors.py",
      "stem": "errors",
      "bytes": 1979
    },
    {
      "file": "domain/invariants/heyting.py",
      "stem": "heyting",
      "bytes": 10013
    },
    {
      "file": "domain/invariants/homotopy.py",
      "stem": "homotopy",
      "bytes": 4548
    },
    {
      "file": "domain/invariants/invariant_semiring.py",
      "stem": "invariant_semiring",
      "bytes": 1299
    },
    {
      "file": "domain/invariants/latch.py",
      "stem": "latch",
      "bytes": 4900
    },
    {
      "file": "domain/invariants/latches/jester_latches.py",
      "stem": "jester_latches",
      "bytes": 3253
    },
    {
      "file": "domain/invariants/latches/monkey_latches.py",
      "stem": "monkey_latches",
      "bytes": 6306
    },
    {
      "file": "domain/invariants/latches/sentinel_latches.py",
      "stem": "sentinel_latches",
      "bytes": 4472
    },
    {
      "file": "domain/invariants/latches/symmetry_latches.py",
      "stem": "symmetry_latches",
      "bytes": 2437
    },
    {
      "file": "domain/invariants/laws.py",
      "stem": "laws",
      "bytes": 8035
    },
    {
      "file": "domain/invariants/lifting.py",
      "stem": "lifting",
      "bytes": 3223
    },
    {
      "file": "domain/invariants/magic.py",
      "stem": "magic",
      "bytes": 3076
    },
    {
      "file": "domain/invariants/physics_miner.py",
      "stem": "physics_miner",
      "bytes": 3637
    },
    {
      "file": "domain/invariants/standard.py",
      "stem": "standard",
      "bytes": 1219
    },
    {
      "file": "domain/invariants/temporal_monitor.py",
      "stem": "temporal_monitor",
      "bytes": 8670
    },
    {
      "file": "domain/invariants/types.py",
      "stem": "types",
      "bytes": 1868
    },
    {
      "file": "domain/invariants/witness.py",
      "stem": "witness",
      "bytes": 9186
    },
    {
      "file": "domain/invariants/xi.py",
      "stem": "xi",
      "bytes": 3200
    }
  ],
  "hardened_solutions": [
    {
      "file": "application/engines/hardened_lambdas/biology_epidemiology_113174df.py",
      "stem": "biology_epidemiology_113174df",
      "domain": "biology_epidemiology",
      "lines": 461,
      "bytes": 22852,
      "morphism_count": 17
    },
    {
      "file": "application/engines/hardened_lambdas/biology_molecular_4c7ba746.py",
      "stem": "biology_molecular_4c7ba746",
      "domain": "biology_molecular",
      "lines": 356,
      "bytes": 15620,
      "morphism_count": 15
    },
    {
      "file": "application/engines/hardened_lambdas/biology_neuroscience_a29a411d.py",
      "stem": "biology_neuroscience_a29a411d",
      "domain": "biology_neuroscience",
      "lines": 424,
      "bytes": 17677,
      "morphism_count": 26
    },
    {
      "file": "application/engines/hardened_lambdas/condensed_matter_band_theory_fc75b153.py",
      "stem": "condensed_matter_band_theory_fc75b153",
      "domain": "condensed_matter_band_theory",
      "lines": 169,
      "bytes": 7251,
      "morphism_count": 4
    },
    {
      "file": "application/engines/hardened_lambdas/condensed_matter_strongly_correlated_26ea9842.py",
      "stem": "condensed_matter_strongly_correlated_26ea9842",
      "domain": "condensed_matter_strongly_correlated",
      "lines": 125,
      "bytes": 5538,
      "morphism_count": 8
    },
    {
      "file": "application/engines/hardened_lambdas/condensed_matter_superconductivity_2905fcd7.py",
      "stem": "condensed_matter_superconductivity_2905fcd7",
      "domain": "condensed_matter_superconductivity",
      "lines": 201,
      "bytes": 8595,
      "morphism_count": 7
    },
    {
      "file": "application/engines/hardened_lambdas/condensed_matter_topological_10dc439b.py",
      "stem": "condensed_matter_topological_10dc439b",
      "domain": "condensed_matter_topological",
      "lines": 263,
      "bytes": 11499,
      "morphism_count": 9
    },
    {
      "file": "application/engines/hardened_lambdas/cr_tumor_growth_fitting.py",
      "stem": "cr_tumor_growth_fitting",
      "domain": "cr_tumor_growth",
      "lines": 606,
      "bytes": 31180,
      "morphism_count": 15
    },
    {
      "file": "application/engines/hardened_lambdas/electrodynamics_nonlinear_346f5933.py",
      "stem": "electrodynamics_nonlinear_346f5933",
      "domain": "electrodynamics_nonlinear",
      "lines": 254,
      "bytes": 12515,
      "morphism_count": 10
    },
    {
      "file": "application/engines/hardened_lambdas/electrodynamics_optics_8f365c9d.py",
      "stem": "electrodynamics_optics_8f365c9d",
      "domain": "electrodynamics_optics",
      "lines": 233,
      "bytes": 9606,
      "morphism_count": 8
    },
    {
      "file": "application/engines/hardened_lambdas/enriched_categories.py",
      "stem": "enriched_categories",
      "domain": "enriched",
      "lines": 135,
      "bytes": 5020,
      "morphism_count": 20
    },
    {
      "file": "application/engines/hardened_lambdas/fluid_dynamics_aerodynamics_a97aa99a.py",
      "stem": "fluid_dynamics_aerodynamics_a97aa99a",
      "domain": "fluid_dynamics_aerodynamics",
      "lines": 392,
      "bytes": 17160,
      "morphism_count": 9
    },
    {
      "file": "application/engines/hardened_lambdas/fluid_dynamics_navier_stokes_a4d70fa4.py",
      "stem": "fluid_dynamics_navier_stokes_a4d70fa4",
      "domain": "fluid_dynamics_navier_stokes",
      "lines": 224,
      "bytes": 10282,
      "morphism_count": 3
    },
    {
      "file": "application/engines/hardened_lambdas/frontier_physics_dark_energy_37cfd7e0.py",
      "stem": "frontier_physics_dark_energy_37cfd7e0",
      "domain": "frontier_physics_dark_energy",
      "lines": 185,
      "bytes": 8185,
      "morphism_count": 4
    },
    {
      "file": "application/engines/hardened_lambdas/frontier_physics_holography_58c10714.py",
      "stem": "frontier_physics_holography_58c10714",
      "domain": "frontier_physics_holography",
      "lines": 167,
      "bytes": 7942,
      "morphism_count": 4
    },
    {
      "file": "application/engines/hardened_lambdas/frontier_physics_quantum_chaos_c97bf86b.py",
      "stem": "frontier_physics_quantum_chaos_c97bf86b",
      "domain": "frontier_physics_quantum_chaos",
      "lines": 221,
      "bytes": 8204,
      "morphism_count": 3
    },
    {
      "file": "application/engines/hardened_lambdas/frontier_physics_unification_2a45269a.py",
      "stem": "frontier_physics_unification_2a45269a",
      "domain": "frontier_physics_unification",
      "lines": 237,
      "bytes": 9784,
      "morphism_count": 8
    },
    {
      "file": "application/engines/hardened_lambdas/general_relativity_geodesics_d358bd32.py",
      "stem": "general_relativity_geodesics_d358bd32",
      "domain": "general_relativity_geodesics",
      "lines": 212,
      "bytes": 8829,
      "morphism_count": 5
    },
    {
      "file": "application/engines/hardened_lambdas/green_evolution.py",
      "stem": "green_evolution",
      "domain": "green",
      "lines": 149,
      "bytes": 5187,
      "morphism_count": 2
    },
    {
      "file": "application/engines/hardened_lambdas/hc_hvac_energy_simulation.py",
      "stem": "hc_hvac_energy_simulation",
      "domain": "hc_hvac_energy",
      "lines": 625,
      "bytes": 32874,
      "morphism_count": 17
    },
    {
      "file": "application/engines/hardened_lambdas/hc_load_bearing_beam_optimizer.py",
      "stem": "hc_load_bearing_beam_optimizer",
      "domain": "hc_load_bearing_beam",
      "lines": 244,
      "bytes": 11852,
      "morphism_count": 6
    },
    {
      "file": "application/engines/hardened_lambdas/hott_kernel.py",
      "stem": "hott_kernel",
      "domain": "hott",
      "lines": 288,
      "bytes": 8769,
      "morphism_count": 15
    },
    {
      "file": "application/engines/hardened_lambdas/qb_fmo_lindblad.py",
      "stem": "qb_fmo_lindblad",
      "domain": "qb_fmo",
      "lines": 332,
      "bytes": 14602,
      "morphism_count": 7
    },
    {
      "file": "application/engines/hardened_lambdas/qft_lattice_scalar.py",
      "stem": "qft_lattice_scalar",
      "domain": "qft_lattice",
      "lines": 128,
      "bytes": 4408,
      "morphism_count": 5
    },
    {
      "file": "application/engines/hardened_lambdas/qm_hydrogen_radial.py",
      "stem": "qm_hydrogen_radial",
      "domain": "qm_hydrogen",
      "lines": 120,
      "bytes": 4572,
      "morphism_count": 3
    },
    {
      "file": "application/engines/hardened_lambdas/qm_regge_calculus.py",
      "stem": "qm_regge_calculus",
      "domain": "qm_regge",
      "lines": 340,
      "bytes": 17138,
      "morphism_count": 17
    },
    {
      "file": "application/engines/hardened_lambdas/qm_teleportation.py",
      "stem": "qm_teleportation",
      "domain": "qm",
      "lines": 193,
      "bytes": 8942,
      "morphism_count": 5
    },
    {
      "file": "application/engines/hardened_lambdas/sign_problem_solver.py",
      "stem": "sign_problem_solver",
      "domain": "sign_problem",
      "lines": 350,
      "bytes": 14145,
      "morphism_count": 17
    },
    {
      "file": "application/engines/hardened_lambdas/stat_mech_ising_monte_carlo.py",
      "stem": "stat_mech_ising_monte_carlo",
      "domain": "stat_mech_ising_monte",
      "lines": 206,
      "bytes": 8638,
      "morphism_count": 5
    },
    {
      "file": "application/engines/hardened_lambdas/topos_logic.py",
      "stem": "topos_logic",
      "domain": "topos",
      "lines": 230,
      "bytes": 9533,
      "morphism_count": 33
    }
  ]
}

<a id="lambda_adjacency_graph.json"></a>

## lambda_adjacency_graph.json

{
  "version": "1.0",
  "description": "Graph-theoretic adjacency map of the Lambda universe (Λ1–Λ420). Edges: dependency, routing, containment, field-flow, meta-layer invocation. UMI-, MMO-, Meta6-, Meta5-ready. For ecosystem_hygiene, sbe_audit, and press workflows.",
  "LambdaUniverse": {
    "Tier1_Concrete": {
      "range": "Λ1–Λ100",
      "edges_to": ["Tier2_Structural", "Tier3_CrossDomain"]
    },
    "Tier2_Structural": {
      "range": "Λ101–Λ200",
      "edges_to": ["Tier3_CrossDomain", "Tier4_Universe", "Tier5_Omniverse"]
    },
    "Tier3_CrossDomain": {
      "range": "Λ201–Λ300",
      "edges_to": ["Tier4_Universe", "Tier5_Omniverse", "Tier6_AbstractionField"]
    },
    "Tier4_Universe": {
      "range": "Λ301–Λ325",
      "edges_to": ["Tier5_Omniverse", "Tier6_AbstractionField"]
    },
    "Tier5_Omniverse": {
      "range": "Λ326–Λ350",
      "edges_to": ["Tier6_AbstractionField", "Tier7_Meta5"]
    },
    "Tier6_AbstractionField": {
      "range": "Λ351–Λ400",
      "edges_to": ["Tier7_Meta5", "Tier8_Meta6"]
    },
    "Tier7_Meta5": {
      "range": "ΛMETA5-1–ΛMETA5-25",
      "edges_to": ["Tier8_Meta6"]
    },
    "Tier8_Meta6": {
      "range": "Λ401–Λ420",
      "edges_to": ["Tier7_Meta5", "Tier6_AbstractionField"]
    }
  },
  "MetaSystems": {
    "MMO": {
      "range": "Λ326–Λ335",
      "edges_to": ["UMI", "Tier6_AbstractionField", "Tier7_Meta5"]
    },
    "UMI": {
      "range": "Λ336–Λ350",
      "edges_to": ["MMO", "Tier6_AbstractionField", "Tier7_Meta5", "Tier8_Meta6"]
    }
  },
  "FieldSystems": {
    "AbstractionField": {
      "range": "Λ351–Λ375",
      "edges_to": ["MultiField", "Meta5"]
    },
    "MultiField": {
      "range": "Λ376–Λ400",
      "edges_to": ["Meta6", "Meta5"]
    },
    "Meta6": {
      "range": "Λ401–Λ420",
      "edges_to": ["Meta5", "MultiField"]
    }
  },
  "StablePointClusters": [
    {
      "id": "SP1",
      "label": "Cross-Domain Structural Convergence",
      "range": "Λ150–Λ200"
    },
    {
      "id": "SP2",
      "label": "Omniversal Structural Convergence",
      "range": "Λ250–Λ300"
    },
    {
      "id": "SP3",
      "label": "Abstraction-Field Stable Points",
      "range": "Λ351–Λ375"
    },
    {
      "id": "SP4",
      "label": "Meta6 Trans-Field Stable Points",
      "range": "Λ401–Λ420"
    },
    {
      "id": "SP5",
      "label": "Stable-Point Identification",
      "kernel": "ΛMETA5-2"
    }
  ]
}

<a id="council_lambda_mapping.json"></a>

## council_lambda_mapping.json

{
  "description": "Council-to-Lambda mapping for governance layer. Councils sit on Meta-9 (constitution) and Meta-10 (Anomalon).",
  "triangle_roles": ["Procurator", "Curator-1 (Jester)", "Curator-2 (Oracle)", "Secretary"],
  "councils": [
    {
      "id": "L0",
      "code": "ANNIE",
      "name": "Anomalon",
      "level": 0,
      "parent": null,
      "lambdas": ["Lambda_Ω"],
      "meta_tier": 10,
      "role": "Pre-distinction; the unmarked state that wants to live; the cosmic joke.",
      "meta9_operator": false
    },
    {
      "id": "L1",
      "code": "CUR",
      "name": "Curious Council",
      "level": 1,
      "parent": "L0",
      "lambdas": ["Lambda_scaffold_meta", "Lambda_concept", "Lambda_multilingual"],
      "lambda_ids": [62, 61, 63],
      "meta_tier": 5,
      "role": "First distinction from ΛΩ; generates questions; opens manifolds; routes anomalies to ΛΩ.",
      "meta9_operator": false
    },
    {
      "id": "L2-LGS",
      "code": "LGS",
      "name": "Logos Council",
      "level": 2,
      "parent": "L1",
      "lambdas": ["Lambda_linalg", "Lambda_mvc", "Lambda_opt", "Lambda_pde", "Lambda_closed"],
      "lambda_ids": [13, 11, 14, 12, 7],
      "role": "Technical correctness; logical coherence; mathematical structure.",
      "meta9_operator": true,
      "invariant_class": "logical"
    },
    {
      "id": "L2-MND",
      "code": "MND",
      "name": "Noûs Council",
      "level": 2,
      "parent": "L1",
      "lambdas": ["Lambda_metaphor", "Lambda_spiral", "Lambda_assess", "Lambda_typology", "Lambda_cogarch"],
      "lambda_ids": [53, 54, 55, 65, 74],
      "role": "Intuition; pattern recognition; narrative coherence; cognitive architecture.",
      "meta9_operator": true,
      "invariant_class": "cognitive"
    },
    {
      "id": "L3-SADC",
      "code": "SADC",
      "name": "Techne (SADC)",
      "level": 3,
      "parent": "L2-LGS",
      "lambdas": ["Lambda_arch", "Lambda_algo", "Lambda_repr", "Lambda_compiler"],
      "lambda_ids": [67, 68, 69, 57],
      "role": "Craft.",
      "meta9_operator": true,
      "invariant_class": "architectural"
    },
    {
      "id": "L3-DEF",
      "code": "DEF",
      "name": "Thanatos",
      "level": 3,
      "parent": "L2-LGS",
      "lambdas": ["Lambda_ctrl", "Lambda_flow", "Lambda_consensus", "Lambda_moderncrypto"],
      "lambda_ids": [50, 49, 87, 92],
      "role": "Defense.",
      "meta9_operator": false
    },
    {
      "id": "L3-ERC",
      "code": "ERC",
      "name": "Episteme (ERC)",
      "level": 3,
      "parent": "L2-LGS",
      "lambdas": ["Lambda_meas", "Lambda_pac", "Lambda_closed", "Lambda_asymp"],
      "lambda_ids": [15, 46, 7, 6],
      "role": "Knowledge.",
      "meta9_operator": false
    },
    {
      "id": "L3-FNDY",
      "code": "FNDY",
      "name": "Aletheia",
      "level": 3,
      "parent": "L2-LGS",
      "lambdas": ["Lambda_assess", "Lambda_model_check", "Lambda_type_verify", "Lambda_abstract_interp"],
      "lambda_ids": [55, 83, 84, 85],
      "role": "Truth.",
      "meta9_operator": true,
      "invariant_class": "truth"
    },
    {
      "id": "L3-NERDS",
      "code": "NERDS",
      "name": "Dianoia",
      "level": 3,
      "parent": "L2-MND",
      "lambdas": ["Lambda_metaphor", "Lambda_spiral", "Lambda_multilingual"],
      "lambda_ids": [53, 54, 63],
      "role": "Thought / Narrative.",
      "meta9_operator": true,
      "invariant_class": "narrative"
    },
    {
      "id": "L3-UNIV",
      "code": "UNIV",
      "name": "Panepistimion",
      "level": 3,
      "parent": "L2-MND",
      "lambdas": ["Lambda_scaffold", "Lambda_spiral", "Lambda_concept"],
      "lambda_ids": [51, 54, 61],
      "role": "Domain expertise.",
      "meta9_operator": false
    },
    {
      "id": "L3-MKRS",
      "code": "MKRS",
      "name": "Mimesis",
      "level": 3,
      "parent": "L2-MND",
      "lambdas": ["Lambda_mvc", "Lambda_repr", "Lambda_rus", "Lambda_ling"],
      "lambda_ids": [11, 69, 60, 59],
      "role": "Creative / Visual.",
      "meta9_operator": false
    },
    {
      "id": "L3-ECON",
      "code": "ECON",
      "name": "Oikonomia",
      "level": 3,
      "parent": "L2-MND",
      "lambdas": ["Lambda_opt", "Lambda_ctrl", "Lambda_budget"],
      "lambda_ids": [14, 50, 904],
      "role": "Economy / Pricing.",
      "meta9_operator": true,
      "invariant_class": "resource"
    },
    {
      "id": "L4-GOV",
      "code": "GOV",
      "name": "Kybernesis",
      "level": 4,
      "parent": "L2-MND",
      "lambdas": ["Lambda_arch", "Lambda_ctrl", "Lambda_evolve"],
      "lambda_ids": [67, 50, 905],
      "role": "Project management.",
      "meta9_operator": false
    },
    {
      "id": "L4-JOB",
      "code": "JOB",
      "name": "Ergon",
      "level": 4,
      "parent": "L2-MND",
      "lambdas": ["Lambda_spiral", "Lambda_assess"],
      "lambda_ids": [54, 55],
      "role": "Career / Work.",
      "meta9_operator": false
    },
    {
      "id": "L4-LANG",
      "code": "LANG",
      "name": "Glossa",
      "level": 4,
      "parent": "L2-MND",
      "lambdas": ["Lambda_multilingual", "Lambda_rus", "Lambda_typology"],
      "lambda_ids": [63, 60, 65],
      "role": "Pedagogy & style.",
      "meta9_operator": false
    }
  ],
  "closed_loop": [
    "ΛΩ (Anomalon)",
    "Triangle (Simplex-2)",
    "Qubit (Bloch sphere)",
    "Field (QFT / semantic field)",
    "Cognition (hunger/fear/desire simplex)",
    "ΛΩ (Anomalon)"
  ]
}

<a id="council_stack_operational.json"></a>

## council_stack_operational.json

{
  "description": "Fully-wired operational council stack from Anomalon (L0) to L4 teams. Roles, Lambdas, routing, anomaly escalation. Canonical stack for all branches.",
  "stack": [
    {
      "uid": "council:stack:root",
      "label": "Anomalon Council Stack",
      "tier": 10,
      "lambda_latch": "ΛΩ",
      "properties": {
        "name": "Anomalon (ANNIE)",
        "type": "pre_distinction_root",
        "description": "The playful, courageous pre-kernel that wants to live. Origin of all distinctions.",
        "roles": {
          "procurator": "Anomalon",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Secretary of the Void"
        },
        "oversees_lambdas": ["ΛΩ"],
        "routes_anomalies_to": null
      },
      "edges": [
        { "target_uid": "council:stack:curious", "type": "first_distinction" }
      ]
    },
    {
      "uid": "council:stack:curious",
      "label": "Curious Council",
      "tier": 9,
      "lambda_latch": "Lambda_constitution",
      "properties": {
        "name": "Curious (CUR)",
        "type": "drive_layer",
        "description": "The council of questioning, exploration, and anomaly detection.",
        "roles": {
          "procurator": "Curiosity",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Recorder"
        },
        "oversees_lambdas": [
          "Lambda_concept",
          "Lambda_scaffold_meta",
          "Lambda_multilingual",
          "Lambda_META"
        ],
        "routes_anomalies_to": "council:stack:root"
      },
      "edges": [
        { "target_uid": "council:stack:logos", "type": "branch" },
        { "target_uid": "council:stack:nous", "type": "branch" }
      ]
    },
    {
      "uid": "council:stack:logos",
      "label": "Logos Council",
      "tier": 8,
      "lambda_latch": "Lambda_absdesign",
      "properties": {
        "name": "Logos (LGS)",
        "type": "reason_branch",
        "description": "Reason, structure, correctness.",
        "roles": {
          "procurator": "Logos",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Archivist"
        },
        "oversees_lambdas": [
          "Lambda_linalg",
          "Lambda_mvc",
          "Lambda_opt",
          "Lambda_pde",
          "Lambda_closed"
        ],
        "routes_anomalies_to": "council:stack:curious"
      },
      "edges": [
        { "target_uid": "council:stack:techne", "type": "subcouncil" },
        { "target_uid": "council:stack:thanatos", "type": "subcouncil" },
        { "target_uid": "council:stack:episteme", "type": "subcouncil" },
        { "target_uid": "council:stack:aletheia", "type": "subcouncil" }
      ]
    },
    {
      "uid": "council:stack:nous",
      "label": "Nous Council",
      "tier": 8,
      "lambda_latch": "Lambda_cogarch",
      "properties": {
        "name": "Nous (MND)",
        "type": "mind_branch",
        "description": "Mind, intuition, narrative, gestalt.",
        "roles": {
          "procurator": "Nous",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Scribe"
        },
        "oversees_lambdas": [
          "Lambda_metaphor",
          "Lambda_spiral",
          "Lambda_assess",
          "Lambda_typology",
          "Lambda_cogarch"
        ],
        "routes_anomalies_to": "council:stack:curious"
      },
      "edges": [
        { "target_uid": "council:stack:dianoia", "type": "subcouncil" },
        { "target_uid": "council:stack:panepistimion", "type": "subcouncil" },
        { "target_uid": "council:stack:mimesis", "type": "subcouncil" },
        { "target_uid": "council:stack:oikonomia", "type": "subcouncil" }
      ]
    },
    {
      "uid": "council:stack:techne",
      "label": "Techne Council",
      "tier": 7,
      "lambda_latch": "Lambda_arch",
      "properties": {
        "name": "Techne (SADC)",
        "type": "craft_subcouncil",
        "roles": {
          "procurator": "Craftmaster",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Engineer"
        },
        "oversees_lambdas": [
          "Lambda_arch",
          "Lambda_algo",
          "Lambda_repr",
          "Lambda_compiler"
        ],
        "routes_anomalies_to": "council:stack:logos"
      },
      "edges": [
        { "target_uid": "council:stack:kybernesis", "type": "team" }
      ]
    },
    {
      "uid": "council:stack:thanatos",
      "label": "Thanatos Council",
      "tier": 7,
      "lambda_latch": "Lambda_ctrl",
      "properties": {
        "name": "Thanatos (DEF)",
        "type": "defense_subcouncil",
        "roles": {
          "procurator": "Defender",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Archivist"
        },
        "oversees_lambdas": [
          "Lambda_ctrl",
          "Lambda_flow",
          "Lambda_consensus",
          "Lambda_moderncrypto"
        ],
        "routes_anomalies_to": "council:stack:logos"
      },
      "edges": []
    },
    {
      "uid": "council:stack:episteme",
      "label": "Episteme Council",
      "tier": 7,
      "lambda_latch": "Lambda_meas",
      "properties": {
        "name": "Episteme (ERC)",
        "type": "knowledge_subcouncil",
        "roles": {
          "procurator": "Episteme",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Recorder"
        },
        "oversees_lambdas": [
          "Lambda_meas",
          "Lambda_pac",
          "Lambda_closed",
          "Lambda_asymp"
        ],
        "routes_anomalies_to": "council:stack:logos"
      },
      "edges": []
    },
    {
      "uid": "council:stack:aletheia",
      "label": "Aletheia Council",
      "tier": 7,
      "lambda_latch": "Lambda_assess",
      "properties": {
        "name": "Aletheia (FNDY)",
        "type": "truth_subcouncil",
        "roles": {
          "procurator": "Truthkeeper",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Scribe"
        },
        "oversees_lambdas": [
          "Lambda_assess",
          "Lambda_model_check",
          "Lambda_type_verify",
          "Lambda_abstract_interp"
        ],
        "routes_anomalies_to": "council:stack:logos"
      },
      "edges": []
    },
    {
      "uid": "council:stack:dianoia",
      "label": "Dianoia Council",
      "tier": 7,
      "lambda_latch": "Lambda_metaphor",
      "properties": {
        "name": "Dianoia (NERDS)",
        "type": "narrative_subcouncil",
        "roles": {
          "procurator": "Narrator",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Scribe"
        },
        "oversees_lambdas": [
          "Lambda_metaphor",
          "Lambda_spiral",
          "Lambda_multilingual"
        ],
        "routes_anomalies_to": "council:stack:nous"
      },
      "edges": []
    },
    {
      "uid": "council:stack:panepistimion",
      "label": "Panepistimion Council",
      "tier": 7,
      "lambda_latch": "Lambda_scaffold",
      "properties": {
        "name": "Panepistimion (UNIV)",
        "type": "domain_subcouncil",
        "roles": {
          "procurator": "Scholar",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Recorder"
        },
        "oversees_lambdas": [
          "Lambda_scaffold",
          "Lambda_spiral",
          "Lambda_concept"
        ],
        "routes_anomalies_to": "council:stack:nous"
      },
      "edges": []
    },
    {
      "uid": "council:stack:mimesis",
      "label": "Mimesis Council",
      "tier": 7,
      "lambda_latch": "Lambda_repr",
      "properties": {
        "name": "Mimesis (MKRS)",
        "type": "creative_subcouncil",
        "roles": {
          "procurator": "Creator",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Scribe"
        },
        "oversees_lambdas": [
          "Lambda_mvc",
          "Lambda_repr",
          "Lambda_rus",
          "Lambda_ling"
        ],
        "routes_anomalies_to": "council:stack:nous"
      },
      "edges": []
    },
    {
      "uid": "council:stack:oikonomia",
      "label": "Oikonomia Council",
      "tier": 7,
      "lambda_latch": "Lambda_budget",
      "properties": {
        "name": "Oikonomia (ECON)",
        "type": "economy_subcouncil",
        "roles": {
          "procurator": "Steward",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "Accountant"
        },
        "oversees_lambdas": [
          "Lambda_opt",
          "Lambda_ctrl",
          "Lambda_budget"
        ],
        "routes_anomalies_to": "council:stack:nous"
      },
      "edges": []
    },
    {
      "uid": "council:stack:kybernesis",
      "label": "Kybernesis Team",
      "tier": 6,
      "lambda_latch": "Lambda_ctrl",
      "properties": {
        "name": "Kybernesis (GOV)",
        "type": "team",
        "roles": {
          "procurator": "Coordinator",
          "curator_1": "Jester",
          "curator_2": "Oracle",
          "secretary": "PM"
        },
        "oversees_lambdas": [
          "Lambda_ctrl",
          "Lambda_arch",
          "Lambda_evolve"
        ],
        "routes_anomalies_to": "council:stack:techne"
      },
      "edges": []
    }
  ]
}

<a id="meta_tiers_9_10.json"></a>

## meta_tiers_9_10.json

{
  "meta9": {
    "tier": 17,
    "label": "System-of-Systems Governance",
    "kernels": [
      {
        "id": 901,
        "kernel": "Global Invariants",
        "symbol": "Lambda_constitution",
        "role": "Defines and enforces global invariants across all tiers (1–8, Meta-10)."
      },
      {
        "id": 902,
        "kernel": "Meta-Drift Detection",
        "symbol": "Lambda_drift",
        "role": "Detects slow drift, instability, or contradiction between meta-layers (5–8)."
      },
      {
        "id": 903,
        "kernel": "Cross-Meta Arbitration",
        "symbol": "Lambda_arbitrate",
        "role": "Resolves conflicts when Meta-5, Meta-6, Meta-7, Meta-8 disagree."
      },
      {
        "id": 904,
        "kernel": "Complexity Budgeting",
        "symbol": "Lambda_budget",
        "role": "Keeps total complexity, depth, and load within human-usable bounds."
      },
      {
        "id": 905,
        "kernel": "Evolution Policy",
        "symbol": "Lambda_evolve",
        "role": "Governs how new Lambdas/meta-layers are added, deprecated, or fused."
      }
    ]
  },
  "meta10": {
    "tier": 18,
    "label": "Pre-Distinction Layer",
    "pre_kernel": {
      "id": "Ω",
      "kernel": "Anomalon",
      "symbol": "Lambda_Ω",
      "role": "Represents the pre-distinction, pre-geometry, pre-semantic state from which all manifolds and Lambdas become possible.",
      "type": "pre-kernel",
      "status": "PRIMITIVE",
      "report": "lambda_meta10_anomalon_reference.md",
      "constraints": [
        "Cannot be directly instantiated as a normal Lambda.",
        "Only appears as a limit, boundary, or background condition.",
        "Never carries content; only possibility."
      ]
    },
    "bridges": [
      {
        "from": "Lambda_Ω",
        "to": "Lambda_META",
        "role": "Defines the ultimate background against which auto-selection operates."
      },
      {
        "from": "Lambda_Ω",
        "to": "Lambda_concept",
        "role": "Concept formation presupposes the possibility of distinction."
      },
      {
        "from": "Lambda_Ω",
        "to": "Lambda_dynamics",
        "role": "Pre-geometry / pre-field as the zero-structure limit of dynamics."
      }
    ]
  }
}

