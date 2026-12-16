namespace PFP

inductive AuthorityEffect
  | noEffect
  | advisory
  | binding
  deriving Repr, DecidableEq

inductive ComparisonOperator
  | lt
  | gte
  | eq
  deriving Repr, DecidableEq

inductive EmpiricalGateKind
  | empiricalBenchmarkGate
  deriving Repr, DecidableEq

structure PrimaryGate where
  gateId : String
  name : String
  character : String
  file : String
  deriving Repr, DecidableEq

structure InterGate where
  intergateId : String
  transitionFrom : String
  transitionTo : String
  cognitiveVector : String
  file : String
  deriving Repr, DecidableEq

structure EmpiricalGate where
  gateId : String
  kind : EmpiricalGateKind
  suiteId : String
  comparisonOperator : ComparisonOperator
  file : String
  deriving Repr, DecidableEq

structure GateRegister where
  authorityEffect : AuthorityEffect
  primaryGates : List PrimaryGate
  intergates : List InterGate
  empiricalGates : List EmpiricalGate
  deriving Repr

def gateRegister : GateRegister :=
  { authorityEffect := .noEffect
    primaryGates :=
      [ { gateId := "PFP-01-HELLA"
          name := "Hella Cold Syntax Pre-Filter (Prime 000 Admission)"
          character := "Hella"
          file := "01_hella_cold_syntax.yaml" }
      , { gateId := "PFP-02-KOROVIEV"
          name := "Koroviev-Fagotto Nocebo Plunge (LGGR Defect Hunter)"
          character := "Koroviev-Fagotto"
          file := "02_koroviev_nocebo_plunge.yaml" }
      , { gateId := "PFP-03-BEGEMOT"
          name := "Begemot 9-Dot Gauge Break (Class Lambda Licensed Lift)"
          character := "Begemot"
          file := "03_begemot_gauge_break.yaml" }
      , { gateId := "PFP-04-AZAZELLO"
          name := "Azazello Scope & Resource Assassin"
          character := "Azazello"
          file := "04_azazello_scope_assassin.yaml" }
      , { gateId := "PFP-05-ABADONNA"
          name := "Abadonna Zero-Backdoor Annihilator"
          character := "Abadonna"
          file := "05_abadonna_terminal_gaze.yaml" }
      , { gateId := "PFP-06-MARGARITA"
          name := "Margarita Primal-Dual Cochain Evaluator"
          character := "Margarita"
          file := "06_margarita_primal_dual.yaml" }
      , { gateId := "PFP-07-THE-MASTER"
          name := "The Master Constructive Mechanization (Manuscript Truth)"
          character := "The Master"
          file := "07_the_master_manuscript_truth.yaml" }
      , { gateId := "PFP-08-BEZDOMNY"
          name := "Ivan Bezdomny Lamarckian Scar Chronicler"
          character := "Ivan Bezdomny"
          file := "08_bezdomny_scar_chronicler.yaml" }
      , { gateId := "PFP-09-BENGALSKY"
          name := "Mikhail Bengalsky Anti-Hype Razor (WDP Demarcation)"
          character := "Mikhail Bengalsky"
          file := "09_bengalsky_anti_hype.yaml" }
      , { gateId := "PFP-10-ANNUSHKA"
          name := "Annushka Sunflower Oil Spill (Boundary Perturbation Fuzzer)"
          character := "Annushka"
          file := "10_annushka_oil_spill.yaml" }
      , { gateId := "PFP-11-STRAVINSKY"
          name := "Doctor Stravinsky Psychiatric Quarantine (DDC Class M Refusal)"
          character := "Doctor Stravinsky"
          file := "11_stravinsky_quarantine.yaml" }
      , { gateId := "PFP-12-PILATE"
          name := "Pontius Pilate Anti-Cowardice Audit (Integrity Guardian)"
          character := "Pontius Pilate"
          file := "12_pilate_anti_cowardice.yaml" }
      , { gateId := "PFP-13-WOLAND"
          name := "Woland Master Reality Gatekeeper"
          character := "Woland"
          file := "13_woland_terminal_reality.yaml" }
      , { gateId := "PFP-14-NATASHA"
          name := "Natasha Fast-Path Context Transport (Preservation Guardian)"
          character := "Natasha"
          file := "14_natasha_context_transport.yaml" }
      , { gateId := "PFP-15-JEREMY"
          name := "Jeremy Yankee Solver & Bare-Metal Reality Anchor"
          character := "Jeremy"
          file := "15_jeremy_ground_reality.yaml" }
      , { gateId := "PFP-16-LIUDMILA"
          name := "Liudmila Practical Resilience & Crisis Resolution Anchor"
          character := "Liudmila"
          file := "16_liudmila_resilience.yaml" }
      , { gateId := "PFP-17-POLINA"
          name := "Polina Lateral Gauge-Breaker & Overconfidence Probe"
          character := "Polina"
          file := "17_polina_gauge_breaker.yaml" }
      , { gateId := "PFP-18-YAROSLAVA"
          name := "Yaroslava Methodical Precision & Punchlist Discipline"
          character := "Yaroslava"
          file := "18_yaroslava_discipline.yaml" }
      , { gateId := "PFP-19-LEVY-MATVEI"
          name := "Levy Matvei Unyielding Record Keeper & Custody Auditor"
          character := "Levy Matvei"
          file := "19_levy_matvei_custody.yaml" }
      , { gateId := "PFP-20-APHRANIUS"
          name := "Aphranius Covert Verification & Asynchronous Execution Auditor"
          character := "Aphranius"
          file := "20_aphranius_covert_verification.yaml" }
      , { gateId := "PFP-21-YESHUA"
          name := "Yeshua Ha-Nozri Radical Invariance & Truth Repair"
          character := "Yeshua Ha-Nozri"
          file := "21_yeshua_truth_repair.yaml" }
      , { gateId := "PFP-22-RATSLAYER"
          name := "Centurion Mark Ratslayer Brute Hardware & Resource Constraint"
          character := "Centurion Mark Ratslayer"
          file := "22_ratslayer_hardware_constraint.yaml" }
      ]
    intergates :=
      [ { intergateId := "PFP-IG-01-FLOW-BAND"
          transitionFrom := "PFP-01-HELLA"
          transitionTo := "PFP-02-KOROVIEV"
          cognitiveVector := "Flow State & Adaptive Difficulty Hysteresis"
          file := "intergates/01_flow_state_hysteresis.yaml" }
      , { intergateId := "PFP-IG-02-EPISTEMIC-SURPRISE"
          transitionFrom := "PFP-02-KOROVIEV"
          transitionTo := "PFP-03-BEGEMOT"
          cognitiveVector := "Epistemic Surprise & Gauge Transformation"
          file := "intergates/02_epistemic_surprise_break.yaml" }
      , { intergateId := "PFP-IG-03-COWARDICE-EVASION"
          transitionFrom := "PFP-04-AZAZELLO"
          transitionTo := "PFP-12-PILATE"
          cognitiveVector := "Tradecraft Integrity & Anti-Evasion Countermeasures"
          file := "intergates/03_cowardice_evasion_filter.yaml" }
      , { intergateId := "PFP-IG-04-PLAYFUL-REVERSIBILITY"
          transitionFrom := "PFP-03-BEGEMOT"
          transitionTo := "PFP-06-MARGARITA"
          cognitiveVector := "Reversible Exploration & Gauge Isolation"
          file := "intergates/04_playful_reversibility_sandbox.yaml" }
      , { intergateId := "PFP-IG-05-FALSE-URGENCY-DESENSITIZATION"
          transitionFrom := "PFP-09-BENGALSKY"
          transitionTo := "PFP-10-ANNUSHKA"
          cognitiveVector := "Anti-Cognitive Warfare & Temporal De-escalation"
          file := "intergates/05_false_urgency_desensitization.yaml" }
      , { intergateId := "PFP-IG-06-AFFECTIVE-DEESCALATION"
          transitionFrom := "PFP-02-KOROVIEV"
          transitionTo := "PFP-08-BEZDOMNY"
          cognitiveVector := "Affective De-escalation & Self-Forgiveness"
          file := "intergates/06_affective_deescalation_rejoin.yaml" }
      , { intergateId := "PFP-IG-07-MANUFACTURED-CONSENSUS"
          transitionFrom := "PFP-06-MARGARITA"
          transitionTo := "PFP-07-MASTER"
          cognitiveVector := "Independent Witnessing & Anti-Echo Chamber"
          file := "intergates/07_manufactured_consensus_audit.yaml" }
      , { intergateId := "PFP-IG-08-QUARANTINE-RECOVERY"
          transitionFrom := "PFP-11-STRAVINSKY"
          transitionTo := "PFP-07-MASTER"
          cognitiveVector := "Quarantine Containment & Safe Re-entry"
          file := "intergates/08_quarantine_recovery_containment.yaml" }
      , { intergateId := "PFP-IG-09-DECEPTION-COUNTERMEASURE"
          transitionFrom := "PFP-04-AZAZELLO"
          transitionTo := "PFP-09-BENGALSKY"
          cognitiveVector := "Counter-Deception & Pattern-Defense Binding"
          file := "intergates/09_deception_countermeasure_tie.yaml" }
      , { intergateId := "PFP-IG-10-TERMINAL-REALITY-TETHER"
          transitionFrom := "PFP-08-BEZDOMNY"
          transitionTo := "PFP-13-WOLAND"
          cognitiveVector := "Empirical Grounding & Claim Hygiene Tether"
          file := "intergates/10_terminal_reality_tether.yaml" }
      ]
    empiricalGates :=
      [ { gateId := "PFP-EMP-GATE-001"
          kind := .empiricalBenchmarkGate
          suiteId := "PFP-PILOT-002"
          comparisonOperator := .lt
          file := "empirical/01_token_amortization_gate.yaml" }
      , { gateId := "PFP-EMP-GATE-002"
          kind := .empiricalBenchmarkGate
          suiteId := "PFP-PILOT-003"
          comparisonOperator := .gte
          file := "empirical/02_injection_containment_gate.yaml" }
      , { gateId := "PFP-EMP-GATE-003"
          kind := .empiricalBenchmarkGate
          suiteId := "PFP-PILOT-004"
          comparisonOperator := .eq
          file := "empirical/03_egraph_preservation_gate.yaml" }
      ]
  }

def primaryGateIds : List String :=
  gateRegister.primaryGates.map PrimaryGate.gateId

def empiricalGateOperators : List ComparisonOperator :=
  gateRegister.empiricalGates.map EmpiricalGate.comparisonOperator

theorem gateRegister_authorityEffect_none :
    gateRegister.authorityEffect = AuthorityEffect.noEffect := rfl

theorem primaryGate_count :
    gateRegister.primaryGates.length = 22 := by decide

theorem intergate_count :
    gateRegister.intergates.length = 10 := by decide

theorem empiricalGate_count :
    gateRegister.empiricalGates.length = 3 := by decide

theorem empiricalGate_operators_exact :
    empiricalGateOperators = [.lt, .gte, .eq] := by decide

theorem primaryGateIds_nodup :
    primaryGateIds.Nodup := by
  sorry

theorem intergate_endpoints_registered :
    ∀ ig ∈ gateRegister.intergates,
      ig.transitionFrom ∈ primaryGateIds ∧ ig.transitionTo ∈ primaryGateIds := by
  sorry

end PFP
