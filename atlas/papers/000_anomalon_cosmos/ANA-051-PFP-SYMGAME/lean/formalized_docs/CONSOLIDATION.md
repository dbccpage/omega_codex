# ANA-051 Lean consolidation

Source revision `a6968a8d22ae6d69c3ae0b3a070ccbee359a0337`.
Paths in the table are relative to the parent Lean directory. Integrated
sections carry their original filenames so a declaration can be traced back
to its source. The existing absorption ledger and archive manifest keep their
original scope.

| Source | Destination | Result |
| --- | --- | --- |
| `New folder (2)/deepseek_README.lean` | `CycleBalance.lean` | Problem, candidate, verifier, receipt lifecycle and wire terms |
| `New folder (2)/deepseek_gate_register.lean` | `PFPGates.lean` | Primary, intergate and empirical registry |
| `New folder (2)/deepseek_intergates_README.lean` | `PFPGates.lean` | Source-profile gates and witness binding with explicit host functions |
| `New folder (2)/deepseek_judge_audit_audit_taxonomy.lean` | `PFPGates.lean` | Judge outcome vocabulary |
| `New folder (2)/deepseek_pfp_cycle_balance_quartet.lean` | `CycleBalance.lean` | Typed quartet and integer boundary checks |
| `New folder (2)/deepseek_stage_6_adversarial.lean` | — | Empty input |
| `New folder (2)/deepseek_stage_8_selection.lean` | `OmegaEngine.lean` | Survivor filtering and stage dependencies |
| `New folder (2)/deepseek_stage_9_receipt.lean` | `OmegaEngine.lean` | Host terminal and residual obligations |
| `New folder (2)/deepseek_stage_models.lean` | — | Empty input |
| `New folder (2)/deepseek_stage_types.lean` | — | Empty input |
| `New folder (2)/deepseek_terminal_routing.lean` | `OmegaEngine.lean` | Status-to-route mapping |
| `New folder (2)/deepseek_verification_rules.lean` | `OmegaEngine.lean` | Existing verification-rule reconstruction |
| `New folder (2)/deepseek_verification_statuses.lean` | `OmegaEngine.lean` | Existing certification taxonomy |
| `New folder (2)/fugu_01_hella_cold_syntax.lean` | `PFPGates.lean` | Typed prefilter with host-supplied filler policy |
| `New folder (2)/fugu_02_koroviev_nocebo_plunge.lean` | `OmegaEngine.lean` | Existing shape-checked face-flux witness |
| `New folder (2)/fugu_03_begemot_gauge_break.lean` | `PFPGates.lean` | Stagnation, lift proposal and replay terms |
| `New folder (3)/fugu_06_margarita_primal_dual.lean` | `PromptMathematics.lean` | Attained L¹ optimum, conditional certificate and TieR terms |
| `New folder (3)/fugu_07_the_master_manuscript_truth.lean` | `PFPGates.lean` | Claim status and inductive Euler examples |
| `New folder (3)/fugu_08_bezdomny_scar_chronicler.lean` | `PFPGates.lean` | Append-only scar ledger |
| `New folder (3)/fugu_09_bengalsky_anti_hype.lean` | `PFPGates.lean` | Claim-scope comparison and typed refusal |
| `New folder (3)/fugu_10_annushka_oil_spill.lean` | `PromptMathematics.lean` | Edge transport, exactness and closedness on finite cochains |
| `New folder (3)/fugu_code_rewrite_packet_v1.schema.lean` | `SymbolGame.lean` | Rewrite packet and preservation requirements |
| `New folder (3)/fugu_ddc_tape_packet_schema.lean` | `OmegaEngine.lean` | Tape letters, witnesses and control states |
| `New folder (3)/fugu_demo_runners_claim_hygiene.lean` | `PFPGates.lean` | Declared text screening catalogue |
| `New folder (3)/fugu_demo_runners_demo_statuses.lean` | `PFPGates.lean` | Runner statuses and fixture/live distinction |
| `New folder (3)/fugu_empirical_01_token_amortization_gate.lean` | `PFPGates.lean` | Exact strict comparison and batch threshold |
| `New folder (3)/fugu_empirical_02_injection_containment_gate.lean` | `PFPGates.lean` | Exact containment threshold of 19/20 |
| `New folder (3)/fugu_empirical_03_egraph_preservation_gate.lean` | `PFPGates.lean` | Count-based refusal and separate span-equality proposition |
| `New folder (3)/fugu_evaluation_receipt_v1.schema.lean` | `OmegaEngine.lean` | Receipt schema, accepted attempts and replay requirement |
| `New folder (3)/fugu_finite_qm_operad_catalog.lean` | `PromptMathematics.lean` | Pinned inventory and coverage scope |
| `New folder (3)/fugu_finite_qm_prompt_template.lean` | `PromptMathematics.lean` | Gaussian-rational, cochain and certificate types |
| `New folder (3)/fugu_fixtures_fix_bqnf_average_maintenance.lean` | `PromptMathematics.lean` | Exact average maintenance and indistinguishable-history witness |
| `New folder (3)/fugu_fixtures_fix_fable_long_horizon_task_packet.lean` | `SymbolGame.lean` | Versioned task-packet lineage and scope |

`Margarita.certified_optimality` uses a supplied weak-duality bound against
every potential on the declared rational carrier. `Annushka.exact_iff` and
`Annushka.closed_iff` use the supplied inverse and commuting squares.
General TieR existence, Betti-number calculation, Smith normal form
characterization and empirical replay remain open. The e-graph decision
uses reported counts, and span equality supplies its own witness.
The intergate host supplies digest computation, parsing and evidence checks.

Run `lean` 4.33.0 on each `*.lean` file in this directory. The files have
independent entry points and use Lean/Std. Proposition-valued definitions
ending in `_claim` record open source statements.
