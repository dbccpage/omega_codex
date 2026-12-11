---
schema_version: fugu.pfp-combined-record.v1
authority_effect: None
record_id: seed_01_miner_cerebras_qwen27b
record_kind: symbol_game_run
prompt_id: SEED_01_LOCAL_N2_MARGINALS
generation_id: 0
family_name: triangle_copy_family
parents: []
provider: null
model: null
status: NO_RESPONSE
---

# seed_01_miner_cerebras_qwen27b

| Field | Value |
|---|---|
| `generation_id` | `0` |
| `prompt_id` | `SEED_01_LOCAL_N2_MARGINALS` |
| `family_name` | `triangle_copy_family` |
| `parents` | `[]` |
| `record_kind` | `symbol_game_run` |
| `provider` | `—` |
| `model` | `—` |
| `status` | `NO_RESPONSE` |
| `source_files` | `fugu/runs/seed_01_miner_cerebras_qwen27b/rendered_prompt.json` |

## Operads

- **Mode:** `standard_base_packet`
- **Source Packet:** `fugu/packets/seed_01_local_n2_marginals.yaml`
- **Template:** `templates/standard_base.yaml`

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

- **Status:** `NO_RESPONSE`

_No response recorded._

## Complete Record JSON

<!-- PFP_RECORD_JSON_START -->
````json
{
  "schema_version": "fugu.pfp-combined-record.v1",
  "authority_effect": "None",
  "record_id": "seed_01_miner_cerebras_qwen27b",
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
    "fugu/runs/seed_01_miner_cerebras_qwen27b/rendered_prompt.json"
  ],
  "operads": {
    "mode": "standard_base_packet",
    "source_packet_yaml": "fugu/packets/seed_01_local_n2_marginals.yaml",
    "template": "templates/standard_base.yaml",
    "licensed_operators": [],
    "operad_layers": null,
    "antibody_injections": [],
    "operators_used": [],
    "intermediate_bindings": [],
    "congruence_checks": [],
    "invariant_witnesses": [],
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
    "status": "NO_RESPONSE",
    "parsed": null,
    "raw_output": null,
    "candidate_lean": null
  },
  "receipt": null,
  "host_verifications": {}
}
````
<!-- PFP_RECORD_JSON_END -->
