---
schema_version: fugu.pfp-combined-record.v1
authority_effect: None
record_id: seed_01_fugu_ultra
record_kind: symbol_game_run
prompt_id: SEED_01_LOCAL_N2_MARGINALS
generation_id: 0
family_name: triangle_copy_family
parents: []
provider: sakana
model: fugu-ultra
status: completed
---

# seed_01_fugu_ultra

| Field | Value |
|---|---|
| `generation_id` | `0` |
| `prompt_id` | `SEED_01_LOCAL_N2_MARGINALS` |
| `family_name` | `triangle_copy_family` |
| `parents` | `[]` |
| `record_kind` | `symbol_game_run` |
| `provider` | `sakana` |
| `model` | `fugu-ultra` |
| `status` | `completed` |
| `source_files` | `fugu/runs/seed_01_fugu_ultra/raw_output.txt, fugu/runs/seed_01_fugu_ultra/receipt.json, fugu/runs/seed_01_fugu_ultra/rendered_prompt.json, fugu/runs/seed_01_fugu_ultra/response.json` |

## Operads

- **Mode:** `standard_base_packet`
- **Source Packet:** `fugu/packets/seed_01_local_n2_marginals.yaml`
- **Template:** `templates/standard_base.yaml`

### Operators Used

- `Fixed-local-number projection, direct-sum decomposition, and orthogonal projectors`
- `Finite configuration counting, scalar arithmetic, square roots, and state normalization`
- `Complex adjoint, inner and outer products, tensor product, and identity`
- `Partial trace and matrix trace`
- `Equal-prior Helstrom difference and spectral decomposition`
- `Outcome-wise orthogonality preservation under a local measurement`
- `Complex modulus squared and squared Frobenius norm`
- `Equality, implication, conjunction, and universal quantification over outcomes`

### Intermediate Bindings

- **`A-block projectors`:** Let P_L, P_M, P_R project onto A's incoming-pair, four-dimensional middle, and outgoing-pair blocks. For E_f=|f⟩⟨f|, Tr(E_f P_L)=|ℓ|², Tr(E_f P_M)=||M||_F², and Tr(E_f P_R)=|r|².
- **`Sector branches`:** In each sector s, let U_s be the normalized middle branch and X_s the normalized pair branch. The branches contain four and two equally weighted configurations, respectively. X_213 is the outgoing-pair branch; X_231 is the incoming-pair branch. Conditional priors remain equal, and, up to overall phases, the hypotheses are ψ_s,±=√(2/3)U_s ± √(1/3)X_s.
- **`A's reduced states`:** The four middle configurations have mutually orthogonal BC labels, giving ρ_A(U_s)=P_M/4. The pair branches give ρ_A(X_213)=P_R and ρ_A(X_231)=P_L. Their BC occupation patterns are orthogonal to the corresponding middle branch, so Tr_BC(|U_s⟩⟨X_s|)=0. Consequently, ρ_A(ψ_213,±)=P_M/6+P_R/3 and ρ_A(ψ_231,±)=P_M/6+P_L/3.
- **`Outcome-wise necessary condition`:** The nonzero eigenvectors of the equal-prior Helstrom difference are H_s,±=(U_s±X_s)/√2. A Helstrom-optimal continuation must preserve their orthogonality after every A outcome. Thus 0=⟨H_s,+|(E_f⊗I_BC)|H_s,−⟩=Tr[E_f(ρ_A(U_s)−ρ_A(X_s))]/2.

### Congruence / Invariant Checks

- **`SEED_01_LOCAL_N2_MARGINALS:213`** [`PASS`]: `2⟨H_213,+|(E_f⊗I_BC)|H_213,−⟩` == `||M||_F²/4 − |r|²`
- **`SEED_01_LOCAL_N2_MARGINALS:231`** [`PASS`]: `2⟨H_231,+|(E_f⊗I_BC)|H_231,−⟩` == `||M||_F²/4 − |ℓ|²`

## Prompt

### System Prompt

````text
Policy: SPK-001 | AuthorityEffect: None
You are a restrained SymSys auditor and algebraic solver operating under the Proposal Fidelity Protocol (policy SPK-001).

Core Rules:
1. AuthorityEffect is None: candidate derivations mint no authority; only independent checks certify.
2. Work strictly within the declared carriers and assumptions. Record every algebraic, quantum, or logical operator invoked in operators_used.
3. Claim discipline: prefer narrow claims over broad claims. Avoid hype words (proves, guarantees, mathematically verifies, fundamentally, impossible, universal, flawless, perfectly, clearly, obviously, simply, merely).
4. Confidence scores promote nothing. Grade evidence strictly as F0 (unverified idea), F1 (internally consistent sketch), F2 (algebraically/symbolically validated on the stated carrier), or F3 (mechanically checked by an external formal kernel).
5. Respect every entry in antibody_injections as a forbidden failure mode.
6. Return ONLY a single JSON object matching the attached JSON schema.
````

### User Prompt

````text
Packet ID: SEED_01_LOCAL_N2_MARGINALS

Seed Task:
Orient the triangle \(AB,BC,CA\). On each edge \(i\to j\), prepare two labeled copies of \((|0_i1_j\rangle+e^{i\phi_e}|1_i0_j\rangle)/\sqrt2\), with equally likely phase triples \((0,0,0)\) and \((0,0,\pi)\).
At lab \(A\), the local \(N_A=2\) subspace decomposes as \(1\oplus 4\oplus 1\) (two excitations on incoming \(CA\), one on \(CA\) and one on \(AB\) across the \(2\times 2\) copy-label space, or two on outgoing \(AB\)).
Write a rank-one local \(N_A=2\) POVM effect at \(A\) as \(|f\rangle\langle f|\) with \(f=(\ell, M, r)\) in this \(1\oplus 4\oplus 1\) decomposition.
Suppose the same local POVM at \(A\) participates in Helstrom-optimal local-number-conserving protocols for both global sectors \((2,1,3)\) and \((2,3,1)\).
What equalities must each outcome satisfy among \(|\ell|^2, \|M\|_F^2, |r|^2\)? Derive them from \(A\)’s reduced states. Stop there.
````

## Response

- **Status:** `completed`

- **Verdict Status:** `DERIVED`
- **Evidence Level:** `F2`
- **Narrowest Defensible Claim:** The displayed equalities are necessary for each common A outcome; no sufficiency claim is made.

### Terminal Witness

Each outcome must satisfy |ℓ|² = |r|² = ||M||_F²/4, equivalently 4|ℓ|² = ||M||_F² = 4|r|².

## Complete Record JSON

<!-- PFP_RECORD_JSON_START -->
````json
{
  "schema_version": "fugu.pfp-combined-record.v1",
  "authority_effect": "None",
  "record_id": "seed_01_fugu_ultra",
  "record_kind": "symbol_game_run",
  "generation_id": 0,
  "prompt_id": "SEED_01_LOCAL_N2_MARGINALS",
  "lineage": {
    "family_name": "triangle_copy_family",
    "generation_id": 0,
    "parents": [],
    "mutation_kind": "root_seed"
  },
  "source_files": [
    "fugu/runs/seed_01_fugu_ultra/raw_output.txt",
    "fugu/runs/seed_01_fugu_ultra/receipt.json",
    "fugu/runs/seed_01_fugu_ultra/rendered_prompt.json",
    "fugu/runs/seed_01_fugu_ultra/response.json"
  ],
  "operads": {
    "mode": "standard_base_packet",
    "source_packet_yaml": "fugu/packets/seed_01_local_n2_marginals.yaml",
    "template": "templates/standard_base.yaml",
    "licensed_operators": [],
    "operad_layers": null,
    "antibody_injections": [],
    "operators_used": [
      "Fixed-local-number projection, direct-sum decomposition, and orthogonal projectors",
      "Finite configuration counting, scalar arithmetic, square roots, and state normalization",
      "Complex adjoint, inner and outer products, tensor product, and identity",
      "Partial trace and matrix trace",
      "Equal-prior Helstrom difference and spectral decomposition",
      "Outcome-wise orthogonality preservation under a local measurement",
      "Complex modulus squared and squared Frobenius norm",
      "Equality, implication, conjunction, and universal quantification over outcomes"
    ],
    "intermediate_bindings": [
      {
        "expression": "Let P_L, P_M, P_R project onto A's incoming-pair, four-dimensional middle, and outgoing-pair blocks. For E_f=|f⟩⟨f|, Tr(E_f P_L)=|ℓ|², Tr(E_f P_M)=||M||_F², and Tr(E_f P_R)=|r|².",
        "symbol": "A-block projectors"
      },
      {
        "expression": "In each sector s, let U_s be the normalized middle branch and X_s the normalized pair branch. The branches contain four and two equally weighted configurations, respectively. X_213 is the outgoing-pair branch; X_231 is the incoming-pair branch. Conditional priors remain equal, and, up to overall phases, the hypotheses are ψ_s,±=√(2/3)U_s ± √(1/3)X_s.",
        "symbol": "Sector branches"
      },
      {
        "expression": "The four middle configurations have mutually orthogonal BC labels, giving ρ_A(U_s)=P_M/4. The pair branches give ρ_A(X_213)=P_R and ρ_A(X_231)=P_L. Their BC occupation patterns are orthogonal to the corresponding middle branch, so Tr_BC(|U_s⟩⟨X_s|)=0. Consequently, ρ_A(ψ_213,±)=P_M/6+P_R/3 and ρ_A(ψ_231,±)=P_M/6+P_L/3.",
        "symbol": "A's reduced states"
      },
      {
        "expression": "The nonzero eigenvectors of the equal-prior Helstrom difference are H_s,±=(U_s±X_s)/√2. A Helstrom-optimal continuation must preserve their orthogonality after every A outcome. Thus 0=⟨H_s,+|(E_f⊗I_BC)|H_s,−⟩=Tr[E_f(ρ_A(U_s)−ρ_A(X_s))]/2.",
        "symbol": "Outcome-wise necessary condition"
      }
    ],
    "congruence_checks": [],
    "invariant_witnesses": [
      {
        "check_id": "SEED_01_LOCAL_N2_MARGINALS:213",
        "lhs": "2⟨H_213,+|(E_f⊗I_BC)|H_213,−⟩",
        "rhs": "||M||_F²/4 − |r|²",
        "verdict": "PASS"
      },
      {
        "check_id": "SEED_01_LOCAL_N2_MARGINALS:231",
        "lhs": "2⟨H_231,+|(E_f⊗I_BC)|H_231,−⟩",
        "rhs": "||M||_F²/4 − |ℓ|²",
        "verdict": "PASS"
      }
    ],
    "candidate_antibodies_mined": []
  },
  "prompt": {
    "packet_id": "SEED_01_LOCAL_N2_MARGINALS",
    "system_prompt": "Policy: SPK-001 | AuthorityEffect: None\nYou are a restrained SymSys auditor and algebraic solver operating under the Proposal Fidelity Protocol (policy SPK-001).\n\nCore Rules:\n1. AuthorityEffect is None: candidate derivations mint no authority; only independent checks certify.\n2. Work strictly within the declared carriers and assumptions. Record every algebraic, quantum, or logical operator invoked in operators_used.\n3. Claim discipline: prefer narrow claims over broad claims. Avoid hype words (proves, guarantees, mathematically verifies, fundamentally, impossible, universal, flawless, perfectly, clearly, obviously, simply, merely).\n4. Confidence scores promote nothing. Grade evidence strictly as F0 (unverified idea), F1 (internally consistent sketch), F2 (algebraically/symbolically validated on the stated carrier), or F3 (mechanically checked by an external formal kernel).\n5. Respect every entry in antibody_injections as a forbidden failure mode.\n6. Return ONLY a single JSON object matching the attached JSON schema.",
    "user_prompt": "Packet ID: SEED_01_LOCAL_N2_MARGINALS\n\nSeed Task:\nOrient the triangle \\(AB,BC,CA\\). On each edge \\(i\\to j\\), prepare two labeled copies of \\((|0_i1_j\\rangle+e^{i\\phi_e}|1_i0_j\\rangle)/\\sqrt2\\), with equally likely phase triples \\((0,0,0)\\) and \\((0,0,\\pi)\\).\nAt lab \\(A\\), the local \\(N_A=2\\) subspace decomposes as \\(1\\oplus 4\\oplus 1\\) (two excitations on incoming \\(CA\\), one on \\(CA\\) and one on \\(AB\\) across the \\(2\\times 2\\) copy-label space, or two on outgoing \\(AB\\)).\nWrite a rank-one local \\(N_A=2\\) POVM effect at \\(A\\) as \\(|f\\rangle\\langle f|\\) with \\(f=(\\ell, M, r)\\) in this \\(1\\oplus 4\\oplus 1\\) decomposition.\nSuppose the same local POVM at \\(A\\) participates in Helstrom-optimal local-number-conserving protocols for both global sectors \\((2,1,3)\\) and \\((2,3,1)\\).\nWhat equalities must each outcome satisfy among \\(|\\ell|^2, \\|M\\|_F^2, |r|^2\\)? Derive them from \\(A\\)’s reduced states. Stop there.",
    "response_schema": {
      "name": "spk001_symbol_game_packet",
      "strict": true,
      "schema": {
        "type": "object",
        "additionalProperties": false,
        "required": [
          "derived_under_policy",
          "authority_effect",
          "status",
          "operators_used",
          "intermediate_bindings",
          "invariant_witnesses",
          "terminal_witness",
          "self_grade",
          "best_three_next_moves"
        ],
        "properties": {
          "derived_under_policy": {
            "type": "string",
            "enum": [
              "SPK-001"
            ]
          },
          "authority_effect": {
            "type": "string",
            "enum": [
              "None"
            ]
          },
          "status": {
            "type": "string",
            "enum": [
              "DERIVED",
              "OBSTRUCTED",
              "TYPED_REFUSAL"
            ]
          },
          "operators_used": {
            "type": "array",
            "items": {
              "type": "string"
            }
          },
          "intermediate_bindings": {
            "type": "array",
            "items": {
              "type": "object",
              "additionalProperties": false,
              "required": [
                "symbol",
                "expression"
              ],
              "properties": {
                "symbol": {
                  "type": "string"
                },
                "expression": {
                  "type": "string"
                }
              }
            }
          },
          "invariant_witnesses": {
            "type": "array",
            "items": {
              "type": "object",
              "additionalProperties": false,
              "required": [
                "check_id",
                "lhs",
                "rhs",
                "verdict"
              ],
              "properties": {
                "check_id": {
                  "type": "string"
                },
                "lhs": {
                  "type": "string"
                },
                "rhs": {
                  "type": "string"
                },
                "verdict": {
                  "type": "string",
                  "enum": [
                    "PASS",
                    "FAIL"
                  ]
                }
              }
            }
          },
          "terminal_witness": {
            "type": "string"
          },
          "self_grade": {
            "type": "object",
            "additionalProperties": false,
            "required": [
              "evidence_level",
              "narrowest_defensible_claim",
              "weakest_step",
              "seed_allows_refutation"
            ],
            "properties": {
              "evidence_level": {
                "type": "string",
                "enum": [
                  "F0",
                  "F1",
                  "F2",
                  "F3"
                ]
              },
              "narrowest_defensible_claim": {
                "type": "string"
              },
              "weakest_step": {
                "type": "string"
              },
              "seed_allows_refutation": {
                "type": "boolean"
              }
            }
          },
          "best_three_next_moves": {
            "type": "array",
            "items": {
              "type": "string"
            }
          }
        }
      }
    }
  },
  "response": {
    "status": "completed",
    "parsed": {
      "authority_effect": "None",
      "best_three_next_moves": [],
      "derived_under_policy": "SPK-001",
      "intermediate_bindings": [
        {
          "expression": "Let P_L, P_M, P_R project onto A's incoming-pair, four-dimensional middle, and outgoing-pair blocks. For E_f=|f⟩⟨f|, Tr(E_f P_L)=|ℓ|², Tr(E_f P_M)=||M||_F², and Tr(E_f P_R)=|r|².",
          "symbol": "A-block projectors"
        },
        {
          "expression": "In each sector s, let U_s be the normalized middle branch and X_s the normalized pair branch. The branches contain four and two equally weighted configurations, respectively. X_213 is the outgoing-pair branch; X_231 is the incoming-pair branch. Conditional priors remain equal, and, up to overall phases, the hypotheses are ψ_s,±=√(2/3)U_s ± √(1/3)X_s.",
          "symbol": "Sector branches"
        },
        {
          "expression": "The four middle configurations have mutually orthogonal BC labels, giving ρ_A(U_s)=P_M/4. The pair branches give ρ_A(X_213)=P_R and ρ_A(X_231)=P_L. Their BC occupation patterns are orthogonal to the corresponding middle branch, so Tr_BC(|U_s⟩⟨X_s|)=0. Consequently, ρ_A(ψ_213,±)=P_M/6+P_R/3 and ρ_A(ψ_231,±)=P_M/6+P_L/3.",
          "symbol": "A's reduced states"
        },
        {
          "expression": "The nonzero eigenvectors of the equal-prior Helstrom difference are H_s,±=(U_s±X_s)/√2. A Helstrom-optimal continuation must preserve their orthogonality after every A outcome. Thus 0=⟨H_s,+|(E_f⊗I_BC)|H_s,−⟩=Tr[E_f(ρ_A(U_s)−ρ_A(X_s))]/2.",
          "symbol": "Outcome-wise necessary condition"
        }
      ],
      "invariant_witnesses": [
        {
          "check_id": "SEED_01_LOCAL_N2_MARGINALS:213",
          "lhs": "2⟨H_213,+|(E_f⊗I_BC)|H_213,−⟩",
          "rhs": "||M||_F²/4 − |r|²",
          "verdict": "PASS"
        },
        {
          "check_id": "SEED_01_LOCAL_N2_MARGINALS:231",
          "lhs": "2⟨H_231,+|(E_f⊗I_BC)|H_231,−⟩",
          "rhs": "||M||_F²/4 − |ℓ|²",
          "verdict": "PASS"
        }
      ],
      "operators_used": [
        "Fixed-local-number projection, direct-sum decomposition, and orthogonal projectors",
        "Finite configuration counting, scalar arithmetic, square roots, and state normalization",
        "Complex adjoint, inner and outer products, tensor product, and identity",
        "Partial trace and matrix trace",
        "Equal-prior Helstrom difference and spectral decomposition",
        "Outcome-wise orthogonality preservation under a local measurement",
        "Complex modulus squared and squared Frobenius norm",
        "Equality, implication, conjunction, and universal quantification over outcomes"
      ],
      "self_grade": {
        "evidence_level": "F2",
        "narrowest_defensible_claim": "The displayed equalities are necessary for each common A outcome; no sufficiency claim is made.",
        "seed_allows_refutation": true,
        "weakest_step": "The optimality-to-orthogonality necessity is used analytically; no external formal-kernel check was performed."
      },
      "status": "DERIVED",
      "terminal_witness": "Each outcome must satisfy |ℓ|² = |r|² = ||M||_F²/4, equivalently 4|ℓ|² = ||M||_F² = 4|r|²."
    },
    "raw_output": "{\n  \"authority_effect\": \"None\",\n  \"best_three_next_moves\": [],\n  \"derived_under_policy\": \"SPK-001\",\n  \"intermediate_bindings\": [\n    {\n      \"expression\": \"Let P_L, P_M, P_R project onto A's incoming-pair, four-dimensional middle, and outgoing-pair blocks. For E_f=|f⟩⟨f|, Tr(E_f P_L)=|ℓ|², Tr(E_f P_M)=||M||_F², and Tr(E_f P_R)=|r|².\",\n      \"symbol\": \"A-block projectors\"\n    },\n    {\n      \"expression\": \"In each sector s, let U_s be the normalized middle branch and X_s the normalized pair branch. The branches contain four and two equally weighted configurations, respectively. X_213 is the outgoing-pair branch; X_231 is the incoming-pair branch. Conditional priors remain equal, and, up to overall phases, the hypotheses are ψ_s,±=√(2/3)U_s ± √(1/3)X_s.\",\n      \"symbol\": \"Sector branches\"\n    },\n    {\n      \"expression\": \"The four middle configurations have mutually orthogonal BC labels, giving ρ_A(U_s)=P_M/4. The pair branches give ρ_A(X_213)=P_R and ρ_A(X_231)=P_L. Their BC occupation patterns are orthogonal to the corresponding middle branch, so Tr_BC(|U_s⟩⟨X_s|)=0. Consequently, ρ_A(ψ_213,±)=P_M/6+P_R/3 and ρ_A(ψ_231,±)=P_M/6+P_L/3.\",\n      \"symbol\": \"A's reduced states\"\n    },\n    {\n      \"expression\": \"The nonzero eigenvectors of the equal-prior Helstrom difference are H_s,±=(U_s±X_s)/√2. A Helstrom-optimal continuation must preserve their orthogonality after every A outcome. Thus 0=⟨H_s,+|(E_f⊗I_BC)|H_s,−⟩=Tr[E_f(ρ_A(U_s)−ρ_A(X_s))]/2.\",\n      \"symbol\": \"Outcome-wise necessary condition\"\n    }\n  ],\n  \"invariant_witnesses\": [\n    {\n      \"check_id\": \"SEED_01_LOCAL_N2_MARGINALS:213\",\n      \"lhs\": \"2⟨H_213,+|(E_f⊗I_BC)|H_213,−⟩\",\n      \"rhs\": \"||M||_F²/4 − |r|²\",\n      \"verdict\": \"PASS\"\n    },\n    {\n      \"check_id\": \"SEED_01_LOCAL_N2_MARGINALS:231\",\n      \"lhs\": \"2⟨H_231,+|(E_f⊗I_BC)|H_231,−⟩\",\n      \"rhs\": \"||M||_F²/4 − |ℓ|²\",\n      \"verdict\": \"PASS\"\n    }\n  ],\n  \"operators_used\": [\n    \"Fixed-local-number projection, direct-sum decomposition, and orthogonal projectors\",\n    \"Finite configuration counting, scalar arithmetic, square roots, and state normalization\",\n    \"Complex adjoint, inner and outer products, tensor product, and identity\",\n    \"Partial trace and matrix trace\",\n    \"Equal-prior Helstrom difference and spectral decomposition\",\n    \"Outcome-wise orthogonality preservation under a local measurement\",\n    \"Complex modulus squared and squared Frobenius norm\",\n    \"Equality, implication, conjunction, and universal quantification over outcomes\"\n  ],\n  \"self_grade\": {\n    \"evidence_level\": \"F2\",\n    \"narrowest_defensible_claim\": \"The displayed equalities are necessary for each common A outcome; no sufficiency claim is made.\",\n    \"seed_allows_refutation\": true,\n    \"weakest_step\": \"The optimality-to-orthogonality necessity is used analytically; no external formal-kernel check was performed.\"\n  },\n  \"status\": \"DERIVED\",\n  \"terminal_witness\": \"Each outcome must satisfy |ℓ|² = |r|² = ||M||_F²/4, equivalently 4|ℓ|² = ||M||_F² = 4|r|².\"\n}",
    "candidate_lean": null
  },
  "receipt": {
    "provider": "sakana",
    "response_id": "resp-5820241894df",
    "model": "fugu-ultra",
    "requested_model": "fugu-ultra",
    "reasoning_effort": "xhigh",
    "max_output_tokens": 128000,
    "status": "completed",
    "elapsed_seconds": 364.703,
    "elapsed_ms": 364702.63,
    "usage": {
      "input_tokens": 647,
      "input_tokens_details": {
        "cached_tokens": 0,
        "orchestration_input_cached_tokens": 0,
        "orchestration_input_tokens": 10500
      },
      "output_tokens": 6080,
      "output_tokens_details": {
        "reasoning_tokens": 5125,
        "orchestration_output_tokens": 14972
      },
      "total_tokens": 6727
    },
    "schema_json_parsed": true
  },
  "host_verifications": {}
}
````
<!-- PFP_RECORD_JSON_END -->
