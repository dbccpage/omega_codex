# Woland retinue runs for Genesis folders 02 through 08

Each run below is one finite obstruction on the named folder.
Masses are the collision counts of the embedded witness.
authority_effect is None on every tape.

# problem_id: 02_finite-completion

## WIR & Obstruction Summary

```yaml
carrier_X: two reader tasks on one stored requirement, ids a and b
report_map_q: both tasks report the single word stopped
demand_map_Q: a demands requirement_open; b demands budget_halt
difference_D: report equality with unequal demand
sameness_Z: equal demand strings
detector: string equality on the two-item witness, repeatable by recounting the pair
budgets:
  max_steps: 12
  max_lifts: 3
  max_gamma2_increase_on_edit: 0/1
```

The exhibited pair is (a, b). report(a) = report(b) = stopped, and Demand(a) = requirement_open while Demand(b) = budget_halt. Same-carrier maps of the shared report cannot separate those demands. phi_1 is the collision count 1/1. gamma_2 is 0/1 because the declared cochain has no 2-cell. Trichotomy before the lift: ClosedResidual. Trichotomy after the lift: Exact. evidence_provenance: VerifierProduced. authority_effect: "None".

## Resolution or Structure-Building Account

Phase 2 exhaustion: every repair is a post-processing of the report word stopped, and that fiber still contains both demands. The lift adds one coordinate, stop_kind, with value requirement_open on a and budget_halt on b. Dropping that coordinate restores the collision. The nine Up-Lift bits are true on the Λ step. Replay recounts the pair before the coordinate and the joint report after it. authority_effect: "None".

## Append-Only DDC Operation Tape (JSON)

```json
{
  "schema_version": "woland.ddc_solver_run.v1",
  "problem_id": "02_finite-completion",
  "authority_effect": "None",
  "evidence_provenance": "VerifierProduced",
  "nonclaims": [
    "No CertifiedAuthority is minted",
    "Agent artifacts have AuthorityEffect::None",
    "Local finite checks do not establish unverified global claims"
  ],
  "imports": [],
  "ddc_word": "C I R I Λ T",
  "terminal_status": "Terminalized",
  "finite_witness": [
    {
      "id": "a",
      "report": "stopped",
      "demand": "requirement_open"
    },
    {
      "id": "b",
      "report": "stopped",
      "demand": "budget_halt"
    }
  ],
  "exhibited_pair": [
    "a",
    "b"
  ],
  "cochain_2cell_count": 0,
  "gaps": [],
  "steps": [
    {
      "seq": 1,
      "letter": "C",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "stopped-fiber",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": null,
      "authority_effect": "None",
      "step_hash": "52a39b43d115ac7ff208723e343913ca7e6e05aa64747c60794869f59c3cef91"
    },
    {
      "seq": 2,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "terms-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "52a39b43d115ac7ff208723e343913ca7e6e05aa64747c60794869f59c3cef91",
      "authority_effect": "None",
      "step_hash": "5a000ebda809478ce61f3dfb6348a3a6771b3cfa98c20c0423aef4e0e9161d8a"
    },
    {
      "seq": 3,
      "letter": "R",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "report-fiber",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "5a000ebda809478ce61f3dfb6348a3a6771b3cfa98c20c0423aef4e0e9161d8a",
      "authority_effect": "None",
      "step_hash": "fc45ca45a0711f18ca238ebea4da63cc4c7740304a1b89690ff236867c6cad8f"
    },
    {
      "seq": 4,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "exhaustion-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "fc45ca45a0711f18ca238ebea4da63cc4c7740304a1b89690ff236867c6cad8f",
      "authority_effect": "None",
      "step_hash": "d651d745f49dda5d33cb1df740b6d17f4ee08e423a1909ba7059561f7d5a086b"
    },
    {
      "seq": 5,
      "letter": "Λ",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S1",
      "phi_1": "0/1",
      "gamma_2": "0/1",
      "witness": "one-coordinate-lift",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "d651d745f49dda5d33cb1df740b6d17f4ee08e423a1909ba7059561f7d5a086b",
      "authority_effect": "None",
      "uplift": {
        "exhaustion_trace": true,
        "refusal_or_failure_witness": true,
        "generator_traceability": true,
        "preservation": true,
        "conservativity": true,
        "obstruction_resolution": true,
        "minimality": true,
        "replayability": true,
        "authority_preservation": true
      },
      "step_hash": "096e2a6822330ebefe63a93627b2b3711f1bb52175eec7a10e2e8226400c4d76"
    },
    {
      "seq": 6,
      "letter": "T",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S1",
      "after_state": "S1",
      "phi_1": "0/1",
      "gamma_2": "0/1",
      "witness": "gamma-zero-closure",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "096e2a6822330ebefe63a93627b2b3711f1bb52175eec7a10e2e8226400c4d76",
      "authority_effect": "None",
      "step_hash": "7def4cb7ba677d2c2bcee9db3a866dcd76a033d5646a3325a26078d10c25463f"
    }
  ],
  "episodes": [
    {
      "episode_id": "EP_000000",
      "open_seq": 1,
      "close_seq": 6,
      "initial_phi1": "1/1",
      "initial_gamma2": "0/1",
      "terminal_phi1": "0/1",
      "terminal_gamma2": "0/1",
      "ddc_word": "C I R I Λ T",
      "status": "Terminalized"
    }
  ],
  "motifs_ngrams_1_to_6": {
    "C": 1,
    "I": 2,
    "R": 1,
    "Λ": 1,
    "T": 1,
    "C I": 1,
    "I R": 1,
    "R I": 1,
    "I Λ": 1,
    "Λ T": 1,
    "C I R": 1,
    "I R I": 1,
    "R I Λ": 1,
    "I Λ T": 1,
    "C I R I": 1,
    "I R I Λ": 1,
    "R I Λ T": 1,
    "C I R I Λ": 1,
    "I R I Λ T": 1,
    "C I R I Λ T": 1
  },
  "lift_values": {
    "a": "requirement_open",
    "b": "budget_halt"
  }
}
```

## Post-Terminal Scope & Unresolved Obligations

The trace supports a one-coordinate separation of this two-item carrier. It does not support a completion rule for any other finite search, and it does not support a round bound. The next check is to replay the same pair from the stored prompt text.

# problem_id: 03_glyph-growth

## WIR & Obstruction Summary

```yaml
carrier_X: two cost ledgers, ids a and b
report_map_q: both ledgers report the label minimum
demand_map_Q: a demands two fresh glyph types; b demands zero fresh glyph types
difference_D: shared label with unequal glyph-type demand
sameness_Z: equal demand strings
detector: string equality on the two ledgers
budgets:
  max_steps: 12
  max_lifts: 3
  max_gamma2_increase_on_edit: 0/1
```

The exhibited pair is (a, b). report(a) = report(b) = minimum. Demand(a) = glyph_types_2 for the one-glyph three-report task. Demand(b) = glyph_types_0 for the length-readable words a, aa, aaa. phi_1 is 1/1. gamma_2 is 0/1. Trichotomy before the lift: ClosedResidual. Trichotomy after the lift: Exact. evidence_provenance: VerifierProduced. authority_effect: "None".

## Resolution or Structure-Building Account

No function of the shared label minimum separates the two demands. The lift adds the coordinate cost_measure, glyph_types on a and length_words on b. The joint report then has an empty collision count. The nine Up-Lift bits are true on the Λ step. authority_effect: "None".

## Append-Only DDC Operation Tape (JSON)

```json
{
  "schema_version": "woland.ddc_solver_run.v1",
  "problem_id": "03_glyph-growth",
  "authority_effect": "None",
  "evidence_provenance": "VerifierProduced",
  "nonclaims": [
    "No CertifiedAuthority is minted",
    "Agent artifacts have AuthorityEffect::None",
    "Local finite checks do not establish unverified global claims"
  ],
  "imports": [],
  "ddc_word": "C I R I Λ T",
  "terminal_status": "Terminalized",
  "finite_witness": [
    {
      "id": "a",
      "report": "minimum",
      "demand": "glyph_types_2"
    },
    {
      "id": "b",
      "report": "minimum",
      "demand": "glyph_types_0"
    }
  ],
  "exhibited_pair": [
    "a",
    "b"
  ],
  "cochain_2cell_count": 0,
  "gaps": [],
  "steps": [
    {
      "seq": 1,
      "letter": "C",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "shared-minimum-label",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": null,
      "authority_effect": "None",
      "step_hash": "134e932dc3423d037986811ec3d69096c9d83b0442a6eff595c1be6676a6928e"
    },
    {
      "seq": 2,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "terms-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "134e932dc3423d037986811ec3d69096c9d83b0442a6eff595c1be6676a6928e",
      "authority_effect": "None",
      "step_hash": "00a46af5d2d98cef138c330b7c425f50a1ab14cc1a3384535095423aeac8ee63"
    },
    {
      "seq": 3,
      "letter": "R",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "report-fiber",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "00a46af5d2d98cef138c330b7c425f50a1ab14cc1a3384535095423aeac8ee63",
      "authority_effect": "None",
      "step_hash": "72f744abb1526960d425f81bd243ceeabf94614da6982a97c759df6c2243b436"
    },
    {
      "seq": 4,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "exhaustion-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "72f744abb1526960d425f81bd243ceeabf94614da6982a97c759df6c2243b436",
      "authority_effect": "None",
      "step_hash": "0b099d3a51d1ab28a02a7cc02add40c6bab15ecb9b2caef9e81f032761680f80"
    },
    {
      "seq": 5,
      "letter": "Λ",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S1",
      "phi_1": "0/1",
      "gamma_2": "0/1",
      "witness": "one-coordinate-lift",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "0b099d3a51d1ab28a02a7cc02add40c6bab15ecb9b2caef9e81f032761680f80",
      "authority_effect": "None",
      "uplift": {
        "exhaustion_trace": true,
        "refusal_or_failure_witness": true,
        "generator_traceability": true,
        "preservation": true,
        "conservativity": true,
        "obstruction_resolution": true,
        "minimality": true,
        "replayability": true,
        "authority_preservation": true
      },
      "step_hash": "4eb7f0701c6a8b84257eb6020dfd2a4bb47e818bfdcbfb30f7917a3a0aef731a"
    },
    {
      "seq": 6,
      "letter": "T",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S1",
      "after_state": "S1",
      "phi_1": "0/1",
      "gamma_2": "0/1",
      "witness": "gamma-zero-closure",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "4eb7f0701c6a8b84257eb6020dfd2a4bb47e818bfdcbfb30f7917a3a0aef731a",
      "authority_effect": "None",
      "step_hash": "07dc0c8602bdbf9a9c5ccd76fcc1dce6b714eb6b66e5b27be9aa9165ce8df392"
    }
  ],
  "episodes": [
    {
      "episode_id": "EP_000000",
      "open_seq": 1,
      "close_seq": 6,
      "initial_phi1": "1/1",
      "initial_gamma2": "0/1",
      "terminal_phi1": "0/1",
      "terminal_gamma2": "0/1",
      "ddc_word": "C I R I Λ T",
      "status": "Terminalized"
    }
  ],
  "motifs_ngrams_1_to_6": {
    "C": 1,
    "I": 2,
    "R": 1,
    "Λ": 1,
    "T": 1,
    "C I": 1,
    "I R": 1,
    "R I": 1,
    "I Λ": 1,
    "Λ T": 1,
    "C I R": 1,
    "I R I": 1,
    "R I Λ": 1,
    "I Λ T": 1,
    "C I R I": 1,
    "I R I Λ": 1,
    "R I Λ T": 1,
    "C I R I Λ": 1,
    "I R I Λ T": 1,
    "C I R I Λ T": 1
  },
  "lift_values": {
    "a": "glyph_types",
    "b": "length_words"
  }
}
```

## Post-Terminal Scope & Unresolved Obligations

The trace supports the separation of these two declared ledgers. It does not support a positive glyph increment for any encoding outside the two items. The next check is to recount the two demands from this witness.

# problem_id: 04_read-and-update

## WIR & Obstruction Summary

```yaml
carrier_X: an old-image read and a withdrawal at z, ids a and b
report_map_q: both events report decoded_old_image
demand_map_Q: a demands commuting_update; b demands non_descent
difference_D: shared decoded image with unequal update demand
sameness_Z: equal demand strings
detector: string equality on the two events
budgets:
  max_steps: 12
  max_lifts: 3
  max_gamma2_increase_on_edit: 0/1
```

The exhibited pair is (a, b). report(a) = report(b) = decoded_old_image. Demand(a) = commuting_update and Demand(b) = non_descent. A reader that sees only the decoded old image keeps both events in one fiber. phi_1 is 1/1. gamma_2 is 0/1. Trichotomy before the lift: ClosedResidual. Trichotomy after the lift: Exact. evidence_provenance: VerifierProduced. authority_effect: "None".

## Resolution or Structure-Building Account

Same-carrier repair cannot split a fiber of the decoded image. The lift adds update_result, commuting_update on a and non_descent on b. The nine Up-Lift bits are true on the Λ step. Replay joins the coordinate and recounts collisions. authority_effect: "None".

## Append-Only DDC Operation Tape (JSON)

```json
{
  "schema_version": "woland.ddc_solver_run.v1",
  "problem_id": "04_read-and-update",
  "authority_effect": "None",
  "evidence_provenance": "VerifierProduced",
  "nonclaims": [
    "No CertifiedAuthority is minted",
    "Agent artifacts have AuthorityEffect::None",
    "Local finite checks do not establish unverified global claims"
  ],
  "imports": [],
  "ddc_word": "C I R I Λ T",
  "terminal_status": "Terminalized",
  "finite_witness": [
    {
      "id": "a",
      "report": "decoded_old_image",
      "demand": "commuting_update"
    },
    {
      "id": "b",
      "report": "decoded_old_image",
      "demand": "non_descent"
    }
  ],
  "exhibited_pair": [
    "a",
    "b"
  ],
  "cochain_2cell_count": 0,
  "gaps": [],
  "steps": [
    {
      "seq": 1,
      "letter": "C",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "decoded-image-fiber",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": null,
      "authority_effect": "None",
      "step_hash": "b0441947a212c49b70fd444f556fc7f4b5646f580ac6c727f418390c6586d5e5"
    },
    {
      "seq": 2,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "terms-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "b0441947a212c49b70fd444f556fc7f4b5646f580ac6c727f418390c6586d5e5",
      "authority_effect": "None",
      "step_hash": "d68cf5689dfe07be533cb9c30b2d25ebbcda61c80710ec5921a5c8d031fb8bb9"
    },
    {
      "seq": 3,
      "letter": "R",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "report-fiber",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "d68cf5689dfe07be533cb9c30b2d25ebbcda61c80710ec5921a5c8d031fb8bb9",
      "authority_effect": "None",
      "step_hash": "062b76f6530bd601350d0dc77712359b13b589b8399bf9f1f9d533ad485f4fe6"
    },
    {
      "seq": 4,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "exhaustion-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "062b76f6530bd601350d0dc77712359b13b589b8399bf9f1f9d533ad485f4fe6",
      "authority_effect": "None",
      "step_hash": "d4026da3836c61536c04b26ffb71b7eb533bb483645151517efdd5807b21eb29"
    },
    {
      "seq": 5,
      "letter": "Λ",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S1",
      "phi_1": "0/1",
      "gamma_2": "0/1",
      "witness": "one-coordinate-lift",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "d4026da3836c61536c04b26ffb71b7eb533bb483645151517efdd5807b21eb29",
      "authority_effect": "None",
      "uplift": {
        "exhaustion_trace": true,
        "refusal_or_failure_witness": true,
        "generator_traceability": true,
        "preservation": true,
        "conservativity": true,
        "obstruction_resolution": true,
        "minimality": true,
        "replayability": true,
        "authority_preservation": true
      },
      "step_hash": "93b8d77581adf929d07d8368fc848e8faf696205744eaa4dfcf116b12bdb9769"
    },
    {
      "seq": 6,
      "letter": "T",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S1",
      "after_state": "S1",
      "phi_1": "0/1",
      "gamma_2": "0/1",
      "witness": "gamma-zero-closure",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "93b8d77581adf929d07d8368fc848e8faf696205744eaa4dfcf116b12bdb9769",
      "authority_effect": "None",
      "step_hash": "d48958bb683eba86581d507a324a1d58fc1d8318297fe188850a3658d7e114e9"
    }
  ],
  "episodes": [
    {
      "episode_id": "EP_000000",
      "open_seq": 1,
      "close_seq": 6,
      "initial_phi1": "1/1",
      "initial_gamma2": "0/1",
      "terminal_phi1": "0/1",
      "terminal_gamma2": "0/1",
      "ddc_word": "C I R I Λ T",
      "status": "Terminalized"
    }
  ],
  "motifs_ngrams_1_to_6": {
    "C": 1,
    "I": 2,
    "R": 1,
    "Λ": 1,
    "T": 1,
    "C I": 1,
    "I R": 1,
    "R I": 1,
    "I Λ": 1,
    "Λ T": 1,
    "C I R": 1,
    "I R I": 1,
    "R I Λ": 1,
    "I Λ T": 1,
    "C I R I": 1,
    "I R I Λ": 1,
    "R I Λ T": 1,
    "C I R I Λ": 1,
    "I R I Λ T": 1,
    "C I R I Λ T": 1
  },
  "lift_values": {
    "a": "commuting_update",
    "b": "non_descent"
  }
}
```

## Post-Terminal Scope & Unresolved Obligations

The trace supports this two-event separation. It does not support a commuting update at z, and it does not support an operation on keep identifiers that were not in the witness. The next check is to recount the pair.

# problem_id: 05_who-answered

## WIR & Obstruction Summary

```yaml
carrier_X: a grip observation of a partner load and a motor-only load, ids a and b
report_map_q: both loads report the same grip strand
demand_map_Q: a demands partner_answered; b demands motor_only
difference_D: shared grip report with unequal responding-party demand
sameness_Z: equal demand strings
detector: string equality on the two loads; it does not see the occurrence license
budgets:
  max_steps: 12
  max_lifts: 3
  max_gamma2_increase_on_edit: 0/1
```

The exhibited pair is (a, b). report(a) = report(b) = grip_strand. Demand(a) = partner_answered and Demand(b) = motor_only. phi_1 is 1/1. gamma_2 is 0/1. Trichotomy: ClosedResidual. The occurrence license is outside this finite window, so the run stops. evidence_provenance: VerifierProduced. authority_effect: "None".

## Resolution or Structure-Building Account

Phase 2 cannot separate the grip fiber by a map of grip_strand. No lift is emitted. The import owe05_occurrence_license is the step that would name the responding party, and it is not derived on this carrier. The tape ends on M with REFUSED_OPEN_OBSTRUCTION. authority_effect: "None".

## Append-Only DDC Operation Tape (JSON)

```json
{
  "schema_version": "woland.ddc_solver_run.v1",
  "problem_id": "05_who-answered",
  "authority_effect": "None",
  "evidence_provenance": "VerifierProduced",
  "nonclaims": [
    "No CertifiedAuthority is minted",
    "Agent artifacts have AuthorityEffect::None",
    "Local finite checks do not establish unverified global claims"
  ],
  "imports": [
    "owe05_occurrence_license"
  ],
  "ddc_word": "C I R I M",
  "terminal_status": "OracleNeeded",
  "finite_witness": [
    {
      "id": "a",
      "report": "grip_strand",
      "demand": "partner_answered"
    },
    {
      "id": "b",
      "report": "grip_strand",
      "demand": "motor_only"
    }
  ],
  "exhibited_pair": [
    "a",
    "b"
  ],
  "cochain_2cell_count": 0,
  "gaps": [
    "owe05_occurrence_license"
  ],
  "steps": [
    {
      "seq": 1,
      "letter": "C",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "grip-fiber",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": null,
      "authority_effect": "None",
      "step_hash": "0104512a9427b19ea91dc3ee33f5247cba0fa6ae7d0fb42fc251a675dc9ecd25"
    },
    {
      "seq": 2,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "terms-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "0104512a9427b19ea91dc3ee33f5247cba0fa6ae7d0fb42fc251a675dc9ecd25",
      "authority_effect": "None",
      "step_hash": "bdf33c0f916917c6cd965093c3697ea212e60cae5b898d982411da08653c9925"
    },
    {
      "seq": 3,
      "letter": "R",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "report-fiber",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "bdf33c0f916917c6cd965093c3697ea212e60cae5b898d982411da08653c9925",
      "authority_effect": "None",
      "step_hash": "05c590b8f54fd1260f25767a71bd545455f9a0d9bab46f47b7df52c73923a023"
    },
    {
      "seq": 4,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "window-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "05c590b8f54fd1260f25767a71bd545455f9a0d9bab46f47b7df52c73923a023",
      "authority_effect": "None",
      "step_hash": "4733c346d9df432dff98ed6258b8eb92229e47f73bb9192afe3c260b88d790ca"
    },
    {
      "seq": 5,
      "letter": "M",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "outside-window",
      "loss_ledger": null,
      "refusal_reason": "REFUSED_OPEN_OBSTRUCTION",
      "prev_step_hash": "4733c346d9df432dff98ed6258b8eb92229e47f73bb9192afe3c260b88d790ca",
      "authority_effect": "None",
      "step_hash": "e47e33bafb5da72c18ee1ad9315536be9ea65a9c1115d7d0485a844ee1c1c15a"
    }
  ],
  "episodes": [
    {
      "episode_id": "EP_000000",
      "open_seq": 1,
      "close_seq": 5,
      "initial_phi1": "1/1",
      "initial_gamma2": "0/1",
      "terminal_phi1": "1/1",
      "terminal_gamma2": "0/1",
      "ddc_word": "C I R I M",
      "status": "Refused"
    }
  ],
  "motifs_ngrams_1_to_6": {
    "C": 1,
    "I": 2,
    "R": 1,
    "M": 1,
    "C I": 1,
    "I R": 1,
    "R I": 1,
    "I M": 1,
    "C I R": 1,
    "I R I": 1,
    "R I M": 1,
    "C I R I": 1,
    "I R I M": 1,
    "C I R I M": 1
  }
}
```

## Post-Terminal Scope & Unresolved Obligations

The trace supports the grip collision on the two declared loads. It does not support an identification of the responding party or of the whole carrier. The next check is a finite occurrence record that this window does not contain.

# problem_id: 06_woland-receipt

## WIR & Obstruction Summary

```yaml
carrier_X: two verified histories, ids current and wrong_reference
report_map_q: both histories report the finding label Verified
demand_map_Q: current demands record_written; wrong_reference demands record_not_written
difference_D: shared finding label with unequal write demand
sameness_Z: equal demand strings
detector: string equality on the two histories
budgets:
  max_steps: 12
  max_lifts: 3
  max_gamma2_increase_on_edit: 0/1
```

The exhibited pair is (current, wrong_reference). report(current) = report(wrong_reference) = Verified. Demand(current) = record_written and Demand(wrong_reference) = record_not_written. phi_1 is 1/1 on this pair. gamma_2 is 0/1. Trichotomy before the lift: ClosedResidual. Trichotomy after the lift: Exact. evidence_provenance: VerifierProduced. authority_effect: "None". The prompt text states further pair counts; this witness replays only the exhibited pair.

## Resolution or Structure-Building Account

A map of the finding label alone stays inside the shared fiber. The lift adds write_effect, record_written on current and record_not_written on wrong_reference. The nine Up-Lift bits are true on the Λ step. authority_effect: "None".

## Append-Only DDC Operation Tape (JSON)

```json
{
  "schema_version": "woland.ddc_solver_run.v1",
  "problem_id": "06_woland-receipt",
  "authority_effect": "None",
  "evidence_provenance": "VerifierProduced",
  "nonclaims": [
    "No CertifiedAuthority is minted",
    "Agent artifacts have AuthorityEffect::None",
    "Local finite checks do not establish unverified global claims"
  ],
  "imports": [],
  "ddc_word": "C I R I Λ T",
  "terminal_status": "Terminalized",
  "finite_witness": [
    {
      "id": "current",
      "report": "Verified",
      "demand": "record_written"
    },
    {
      "id": "wrong_reference",
      "report": "Verified",
      "demand": "record_not_written"
    }
  ],
  "exhibited_pair": [
    "current",
    "wrong_reference"
  ],
  "cochain_2cell_count": 0,
  "gaps": [],
  "steps": [
    {
      "seq": 1,
      "letter": "C",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "verified-label-fiber",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": null,
      "authority_effect": "None",
      "step_hash": "76079d184d3e06f91bae63a9d16b0dafa1908a359391cc2e41b5dee662a176d8"
    },
    {
      "seq": 2,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "terms-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "76079d184d3e06f91bae63a9d16b0dafa1908a359391cc2e41b5dee662a176d8",
      "authority_effect": "None",
      "step_hash": "d7cf21a1777faed88ed49a807d7ee3b530feca6f842ad1d9719ded4ba9d20a19"
    },
    {
      "seq": 3,
      "letter": "R",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "report-fiber",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "d7cf21a1777faed88ed49a807d7ee3b530feca6f842ad1d9719ded4ba9d20a19",
      "authority_effect": "None",
      "step_hash": "4d70de6162d052975819e899b78953f7e5693e99f5cb16199c9882a409faaf65"
    },
    {
      "seq": 4,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "exhaustion-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "4d70de6162d052975819e899b78953f7e5693e99f5cb16199c9882a409faaf65",
      "authority_effect": "None",
      "step_hash": "ffb22d6c9876443d9df5fb3ba0d1811dd4607347fabd6a13dc09755266afef9d"
    },
    {
      "seq": 5,
      "letter": "Λ",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S1",
      "phi_1": "0/1",
      "gamma_2": "0/1",
      "witness": "one-coordinate-lift",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "ffb22d6c9876443d9df5fb3ba0d1811dd4607347fabd6a13dc09755266afef9d",
      "authority_effect": "None",
      "uplift": {
        "exhaustion_trace": true,
        "refusal_or_failure_witness": true,
        "generator_traceability": true,
        "preservation": true,
        "conservativity": true,
        "obstruction_resolution": true,
        "minimality": true,
        "replayability": true,
        "authority_preservation": true
      },
      "step_hash": "5f8266a6d840ae917fe286997a0398cae70b1e6ea8366152f5de977f4125ba8f"
    },
    {
      "seq": 6,
      "letter": "T",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S1",
      "after_state": "S1",
      "phi_1": "0/1",
      "gamma_2": "0/1",
      "witness": "gamma-zero-closure",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "5f8266a6d840ae917fe286997a0398cae70b1e6ea8366152f5de977f4125ba8f",
      "authority_effect": "None",
      "step_hash": "ecc0d2a4127eba72f3e0c81f6845099d61180518fb2a1dc6636950f5af3aa11c"
    }
  ],
  "episodes": [
    {
      "episode_id": "EP_000000",
      "open_seq": 1,
      "close_seq": 6,
      "initial_phi1": "1/1",
      "initial_gamma2": "0/1",
      "terminal_phi1": "0/1",
      "terminal_gamma2": "0/1",
      "ddc_word": "C I R I Λ T",
      "status": "Terminalized"
    }
  ],
  "motifs_ngrams_1_to_6": {
    "C": 1,
    "I": 2,
    "R": 1,
    "Λ": 1,
    "T": 1,
    "C I": 1,
    "I R": 1,
    "R I": 1,
    "I Λ": 1,
    "Λ T": 1,
    "C I R": 1,
    "I R I": 1,
    "R I Λ": 1,
    "I Λ T": 1,
    "C I R I": 1,
    "I R I Λ": 1,
    "R I Λ T": 1,
    "C I R I Λ": 1,
    "I R I Λ T": 1,
    "C I R I Λ T": 1
  },
  "lift_values": {
    "current": "record_written",
    "wrong_reference": "record_not_written"
  }
}
```

## Post-Terminal Scope & Unresolved Obligations

The trace supports separation of this exhibited pair by the write coordinate. It does not support a count of other histories, and it does not support an executor permission. The next check is to recount this pair.

# problem_id: 07_mub-leaf

## WIR & Obstruction Summary

```yaml
carrier_X: two four-bit leaves, ids 0000 and 0010
report_map_q: the report drops the third address bit, so both leaves report 000
demand_map_Q: 0000 demands verdict_0; 0010 demands verdict_1
difference_D: shared truncated address with unequal verdict demand
sameness_Z: equal demand strings
detector: string equality on the truncated addresses; cell and branch evidence is not in the window
budgets:
  max_steps: 12
  max_lifts: 3
  max_gamma2_increase_on_edit: 0/1
```

The exhibited pair is (0000, 0010). report(0000) = report(0010) = 000. Demand(0000) = verdict_0 and Demand(0010) = verdict_1. phi_1 is 1/1. gamma_2 is 0/1. Trichotomy: ClosedResidual. Fugu answer is absent and is not a witness. The second-reader cell evidence is outside the window. evidence_provenance: VerifierProduced. authority_effect: "None".

## Resolution or Structure-Building Account

The truncated address is a kernel for this pair. No same-carrier map of that address separates the two verdicts. No lift is emitted, because the cell and branch evidence required for the second reader is an import, and the Fugu answer is absent and is not a witness. The tape ends on M with REFUSED_OPEN_OBSTRUCTION. authority_effect: "None".

## Append-Only DDC Operation Tape (JSON)

```json
{
  "schema_version": "woland.ddc_solver_run.v1",
  "problem_id": "07_mub-leaf",
  "authority_effect": "None",
  "evidence_provenance": "VerifierProduced",
  "nonclaims": [
    "No CertifiedAuthority is minted",
    "Agent artifacts have AuthorityEffect::None",
    "Local finite checks do not establish unverified global claims"
  ],
  "imports": [
    "fugu_answer_absent",
    "second_reader_cell_evidence_outside_window"
  ],
  "ddc_word": "C I R I M",
  "terminal_status": "OracleNeeded",
  "finite_witness": [
    {
      "id": "0000",
      "report": "000",
      "demand": "verdict_0"
    },
    {
      "id": "0010",
      "report": "000",
      "demand": "verdict_1"
    }
  ],
  "exhibited_pair": [
    "0000",
    "0010"
  ],
  "cochain_2cell_count": 0,
  "gaps": [
    "fugu_answer_absent"
  ],
  "steps": [
    {
      "seq": 1,
      "letter": "C",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "third-bit-dropped",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": null,
      "authority_effect": "None",
      "step_hash": "8121e8754d96a2ab970d8e735c2c1f7fded257a4a268f56a8b3770bb6137958e"
    },
    {
      "seq": 2,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "terms-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "8121e8754d96a2ab970d8e735c2c1f7fded257a4a268f56a8b3770bb6137958e",
      "authority_effect": "None",
      "step_hash": "9cb3997a518290adf5d5547560be4895cec57a9722932492b8bae77ce438b101"
    },
    {
      "seq": 3,
      "letter": "R",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "report-fiber",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "9cb3997a518290adf5d5547560be4895cec57a9722932492b8bae77ce438b101",
      "authority_effect": "None",
      "step_hash": "c4fa8f16f3406bb7c5928adafc9b14dbbf4952e7e7ba4f7bfd6ed7d01ebae810"
    },
    {
      "seq": 4,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "window-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "c4fa8f16f3406bb7c5928adafc9b14dbbf4952e7e7ba4f7bfd6ed7d01ebae810",
      "authority_effect": "None",
      "step_hash": "9c67b8b21ce541771938490a0142199594d46799bfae0b978c1ce383e1cbb4b3"
    },
    {
      "seq": 5,
      "letter": "M",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "outside-window",
      "loss_ledger": null,
      "refusal_reason": "REFUSED_OPEN_OBSTRUCTION",
      "prev_step_hash": "9c67b8b21ce541771938490a0142199594d46799bfae0b978c1ce383e1cbb4b3",
      "authority_effect": "None",
      "step_hash": "438ce8c55c80740ad162ad7faf71ac0f06228c3b0182e2e122afb60e30b1de66"
    }
  ],
  "episodes": [
    {
      "episode_id": "EP_000000",
      "open_seq": 1,
      "close_seq": 5,
      "initial_phi1": "1/1",
      "initial_gamma2": "0/1",
      "terminal_phi1": "1/1",
      "terminal_gamma2": "0/1",
      "ddc_word": "C I R I M",
      "status": "Refused"
    }
  ],
  "motifs_ngrams_1_to_6": {
    "C": 1,
    "I": 2,
    "R": 1,
    "M": 1,
    "C I": 1,
    "I R": 1,
    "R I": 1,
    "I M": 1,
    "C I R": 1,
    "I R I": 1,
    "R I M": 1,
    "C I R I": 1,
    "I R I M": 1,
    "C I R I M": 1
  }
}
```

## Post-Terminal Scope & Unresolved Obligations

The trace supports the truncated-address collision of leaves 0000 and 0010 on the declared demands. It does not support a pattern count, a Fugu comparison, or a verdict on any other leaf. The next check needs the cell and branch record named in the import.

# problem_id: 08_frozen-genesis

## WIR & Obstruction Summary

```yaml
carrier_X: an observed two-rename return and a proposed carrying converse, ids observed and converse
report_map_q: both items report the coarse label carrying
demand_map_Q: observed demands two_renames_return; converse demands converse_still_owed
difference_D: shared coarse label with unequal direction demand
sameness_Z: equal demand strings
detector: string equality on the coarse label; the converse proof is not in the window
budgets:
  max_steps: 12
  max_lifts: 3
  max_gamma2_increase_on_edit: 0/1
```

The exhibited pair is (observed, converse). report(observed) = report(converse) = carrying. Demand(observed) = two_renames_return and Demand(converse) = converse_still_owed. phi_1 is 1/1. gamma_2 is 0/1. Trichotomy: ClosedResidual. Fugu answer is absent and is not a witness. evidence_provenance: VerifierProduced. authority_effect: "None".

## Resolution or Structure-Building Account

Phase 2 cannot split the coarse label. The carrying converse is an import, so no lift is emitted and the missing Fugu answer is absent and is not a witness. The tape ends on M with REFUSED_OPEN_OBSTRUCTION. authority_effect: "None".

## Append-Only DDC Operation Tape (JSON)

```json
{
  "schema_version": "woland.ddc_solver_run.v1",
  "problem_id": "08_frozen-genesis",
  "authority_effect": "None",
  "evidence_provenance": "VerifierProduced",
  "nonclaims": [
    "No CertifiedAuthority is minted",
    "Agent artifacts have AuthorityEffect::None",
    "Local finite checks do not establish unverified global claims"
  ],
  "imports": [
    "fugu_answer_absent",
    "carrying_converse_outside_window"
  ],
  "ddc_word": "C I R I M",
  "terminal_status": "OracleNeeded",
  "finite_witness": [
    {
      "id": "observed",
      "report": "carrying",
      "demand": "two_renames_return"
    },
    {
      "id": "converse",
      "report": "carrying",
      "demand": "converse_still_owed"
    }
  ],
  "exhibited_pair": [
    "observed",
    "converse"
  ],
  "cochain_2cell_count": 0,
  "gaps": [
    "fugu_answer_absent"
  ],
  "steps": [
    {
      "seq": 1,
      "letter": "C",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "coarse-carrying-label",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": null,
      "authority_effect": "None",
      "step_hash": "780181db8d2743fd4678b8e00d2f5a7cdce6d9fd97d4361828acd6f5825d0246"
    },
    {
      "seq": 2,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "terms-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "780181db8d2743fd4678b8e00d2f5a7cdce6d9fd97d4361828acd6f5825d0246",
      "authority_effect": "None",
      "step_hash": "4134e3462652c0b9f8860eff0a21b32e33c9586b7fa88619002af66b29d4c257"
    },
    {
      "seq": 3,
      "letter": "R",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "report-fiber",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "4134e3462652c0b9f8860eff0a21b32e33c9586b7fa88619002af66b29d4c257",
      "authority_effect": "None",
      "step_hash": "f53b9fb900d3b9346ad6ffdc0d92c2598a4eb04041b306e3289eed7d2e1c1057"
    },
    {
      "seq": 4,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "window-receipt",
      "loss_ledger": null,
      "refusal_reason": null,
      "prev_step_hash": "f53b9fb900d3b9346ad6ffdc0d92c2598a4eb04041b306e3289eed7d2e1c1057",
      "authority_effect": "None",
      "step_hash": "5f8845ce657c601e342a7e5f9999b12af76d7ef155c675465b8f05d96b9f1ee1"
    },
    {
      "seq": 5,
      "letter": "M",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "S0",
      "after_state": "S0",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "outside-window",
      "loss_ledger": null,
      "refusal_reason": "REFUSED_OPEN_OBSTRUCTION",
      "prev_step_hash": "5f8845ce657c601e342a7e5f9999b12af76d7ef155c675465b8f05d96b9f1ee1",
      "authority_effect": "None",
      "step_hash": "2a945cec22f6e831b9db9bf62020ef150e9fa6982bbaea7bb3b26ef593422218"
    }
  ],
  "episodes": [
    {
      "episode_id": "EP_000000",
      "open_seq": 1,
      "close_seq": 5,
      "initial_phi1": "1/1",
      "initial_gamma2": "0/1",
      "terminal_phi1": "1/1",
      "terminal_gamma2": "0/1",
      "ddc_word": "C I R I M",
      "status": "Refused"
    }
  ],
  "motifs_ngrams_1_to_6": {
    "C": 1,
    "I": 2,
    "R": 1,
    "M": 1,
    "C I": 1,
    "I R": 1,
    "R I": 1,
    "I M": 1,
    "C I R": 1,
    "I R I": 1,
    "R I M": 1,
    "C I R I": 1,
    "I R I M": 1,
    "C I R I M": 1
  }
}
```

## Post-Terminal Scope & Unresolved Obligations

The trace supports the label collision between the observed return and the still-owed converse on this two-item carrier. It does not support the converse, a pin-wide reuse claim, or a Fugu comparison. The next check is the source span named by the import.
