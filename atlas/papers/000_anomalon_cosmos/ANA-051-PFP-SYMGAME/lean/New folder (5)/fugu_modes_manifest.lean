/-!
# The Twenty Canonical Modes of The Symbol Game (PFP)

A Lean 4 formalization of the "Proposal Fidelity Protocol (PFP) Canonical
Play Modes Manifest" (manifest version 2.0.0).  The manifest organizes
twenty operational modalities of the Symbol Game into five clusters:

* Cluster I   - Carrier & Representation
* Cluster II  - Internal & Attention Steering
* Cluster III - Group & Cochain Structure
* Cluster IV  - Dialectical & Adversarial
* Cluster V   - Foundational & Mechanized Proof

This file records the taxonomy as inductive types, structures, functions
and theorems.  Proofs that are not supplied are recorded with `sorry`.
-/

/-- The five canonical clusters of play modes. -/
inductive Cluster
  | carrierRepresentation          -- Cluster I
  | internalSteering               -- Cluster II
  | groupCochainStructure          -- Cluster III
  | dialecticalAdversarial         -- Cluster IV
  | foundationalMechanization      -- Cluster V
  deriving DecidableEq, Repr

/-- The human-readable name of each cluster. -/
def Cluster.name : Cluster → String
  | .carrierRepresentation     => "Carrier & Representation Modes"
  | .internalSteering          => "Internal & Attention Steering Modes"
  | .groupCochainStructure     => "Group & Cochain Structure Modes"
  | .dialecticalAdversarial    => "Dialectical & Adversarial Modes"
  | .foundationalMechanization => "Foundational & Mechanized Proof Modes"

/-- The canonical label of each cluster. -/
def Cluster.label : Cluster → String
  | .carrierRepresentation     => "Cluster I: Carrier & Representation"
  | .internalSteering          => "Cluster II: Internal Steering"
  | .groupCochainStructure     => "Cluster III: Group & Cochain Structure"
  | .dialecticalAdversarial    => "Cluster IV: Dialectical & Adversarial"
  | .foundationalMechanization => "Cluster V: Foundational Mechanization"

/-- The full list of canonical clusters, in manifest order. -/
def allClusters : List Cluster :=
  [ .carrierRepresentation
  , .internalSteering
  , .groupCochainStructure
  , .dialecticalAdversarial
  , .foundationalMechanization ]

/-- The twenty canonical play modes of the Symbol Game. -/
inductive Mode
  | hieroglyphicsAndGlyphAlphabets        -- id 1
  | packetsAndSealedEnvelopes             -- id 2
  | attentionHeadAndLogitSteering         -- id 3
  | epistemicAntibodyInjections           -- id 4
  | skillInjectionAndOperadMorphisms      -- id 5
  | cotScratchpadBoundaryProbes           -- id 6
  | snPermutationAndBraidEquivariance     -- id 7
  | discreteCochainInvolutions            -- id 8
  | lean4ProofKernelElaboration           -- id 9
  | cemeteryDagMining                     -- id 10
  | wolandAdversarialTribunal             -- id 11
  | simplicialTriangulationAndRegge       -- id 12
  | normalFormConfluentChase              -- id 13
  | failClosedTypedRefusal                -- id 14
  | interactiveTuiReplBoard               -- id 15
  | fourECognitiveAutopoiesis             -- id 16
  | polygraphConfluenceConsensus          -- id 17
  | mub6ModuliVariety                     -- id 18
  | genesisFirstCutArb                    -- id 19
  | multiAgentDebateOversight             -- id 20
  deriving DecidableEq, Repr

/-- The manifest identifier (1-indexed) of each mode. -/
def Mode.id : Mode → Nat
  | .hieroglyphicsAndGlyphAlphabets    => 1
  | .packetsAndSealedEnvelopes         => 2
  | .attentionHeadAndLogitSteering     => 3
  | .epistemicAntibodyInjections       => 4
  | .skillInjectionAndOperadMorphisms  => 5
  | .cotScratchpadBoundaryProbes       => 6
  | .snPermutationAndBraidEquivariance => 7
  | .discreteCochainInvolutions        => 8
  | .lean4ProofKernelElaboration       => 9
  | .cemeteryDagMining                 => 10
  | .wolandAdversarialTribunal         => 11
  | .simplicialTriangulationAndRegge   => 12
  | .normalFormConfluentChase          => 13
  | .failClosedTypedRefusal            => 14
  | .interactiveTuiReplBoard           => 15
  | .fourECognitiveAutopoiesis         => 16
  | .polygraphConfluenceConsensus      => 17
  | .mub6ModuliVariety                 => 18
  | .genesisFirstCutArb                => 19
  | .multiAgentDebateOversight         => 20

/-- The human-readable name of each mode. -/
def Mode.name : Mode → String
  | .hieroglyphicsAndGlyphAlphabets    => "Hieroglyphics & Glyph Alphabets"
  | .packetsAndSealedEnvelopes         => "Packets & Sealed Envelopes"
  | .attentionHeadAndLogitSteering     => "Attention Head & Logit Steering"
  | .epistemicAntibodyInjections       => "Epistemic Antibody Injections"
  | .skillInjectionAndOperadMorphisms  => "Skill Injection & Operad Morphisms"
  | .cotScratchpadBoundaryProbes       => "Chain-of-Thought Scratchpad Boundary Probes"
  | .snPermutationAndBraidEquivariance => "S(n) Permutation & Braid Equivariance"
  | .discreteCochainInvolutions        => "Discrete Cochain Involutions & Sign Cancellation"
  | .lean4ProofKernelElaboration       => "Lean 4 Proof Kernel Elaboration"
  | .cemeteryDagMining                 => "Cemetery DAG Mining (Playing the Dead)"
  | .wolandAdversarialTribunal         => "Woland Adversarial Tribunal & Dialectic Bouts"
  | .simplicialTriangulationAndRegge   => "Simplicial Triangulation & Deficit Geometry"
  | .normalFormConfluentChase          => "Normal Form Confluent Chase (0NF -> 6NF)"
  | .failClosedTypedRefusal            => "Fail-Closed Typed Refusal as the Winning Move"
  | .interactiveTuiReplBoard           => "Interactive TUI / REPL Live Board"
  | .fourECognitiveAutopoiesis         => "4E Cognitive Autopoiesis & Sense-Making"
  | .polygraphConfluenceConsensus      => "Polygraph Confluence & Multi-Examiner Consensus"
  | .mub6ModuliVariety                 => "MUB(6) Moduli Variety & Orthogonal Basis Play"
  | .genesisFirstCutArb                => "Genesis First-Cut <arb> Marking"
  | .multiAgentDebateOversight         => "Multi-Agent Debate & Weak-to-Strong Oversight"

/-- The relative file path of each mode's contract file, per the manifest. -/
def Mode.file : Mode → String
  | .hieroglyphicsAndGlyphAlphabets    => "mode_01_hieroglyphics_and_glyph_alphabets/contract.yaml"
  | .packetsAndSealedEnvelopes         => "mode_02_packets_and_sealed_envelopes/contract.yaml"
  | .attentionHeadAndLogitSteering     => "mode_03_attention_head_and_logit_steering/contract.yaml"
  | .epistemicAntibodyInjections       => "mode_04_epistemic_antibody_injections/contract.yaml"
  | .skillInjectionAndOperadMorphisms  => "mode_05_skill_injection_and_operad_morphisms/contract.yaml"
  | .cotScratchpadBoundaryProbes       => "mode_06_cot_scratchpad_boundary_probes/contract.yaml"
  | .snPermutationAndBraidEquivariance => "mode_07_sn_permutation_and_braid_equivariance/contract.yaml"
  | .discreteCochainInvolutions        => "mode_08_discrete_cochain_involutions/contract.yaml"
  | .lean4ProofKernelElaboration       => "mode_09_lean4_proof_kernel_elaboration/contract.yaml"
  | .cemeteryDagMining                 => "mode_10_cemetery_dag_mining/contract.yaml"
  | .wolandAdversarialTribunal         => "mode_11_woland_adversarial_tribunal/contract.yaml"
  | .simplicialTriangulationAndRegge   => "mode_12_simplicial_triangulation_and_regge/contract.yaml"
  | .normalFormConfluentChase          => "mode_13_normal_form_confluent_chase/contract.yaml"
  | .failClosedTypedRefusal            => "mode_14_fail_closed_typed_refusal/contract.yaml"
  | .interactiveTuiReplBoard           => "mode_15_interactive_tui_repl_board/contract.yaml"
  | .fourECognitiveAutopoiesis         => "mode_16_4e_cognitive_autopoiesis/contract.yaml"
  | .polygraphConfluenceConsensus      => "mode_17_polygraph_confluence_consensus/contract.yaml"
  | .mub6ModuliVariety                 => "mode_18_mub6_moduli_variety/contract.yaml"
  | .genesisFirstCutArb                => "mode_19_genesis_first_cut_arb/contract.yaml"
  | .multiAgentDebateOversight         => "mode_20_multi_agent_debate_oversight/contract.yaml"

/-- The cluster assignment of each mode, per the manifest. -/
def Mode.cluster : Mode → Cluster
  | .hieroglyphicsAndGlyphAlphabets    => .carrierRepresentation
  | .packetsAndSealedEnvelopes         => .carrierRepresentation
  | .attentionHeadAndLogitSteering     => .internalSteering
  | .epistemicAntibodyInjections       => .internalSteering
  | .skillInjectionAndOperadMorphisms  => .internalSteering
  | .cotScratchpadBoundaryProbes       => .carrierRepresentation
  | .snPermutationAndBraidEquivariance => .groupCochainStructure
  | .discreteCochainInvolutions        => .groupCochainStructure
  | .lean4ProofKernelElaboration       => .foundationalMechanization
  | .cemeteryDagMining                 => .dialecticalAdversarial
  | .wolandAdversarialTribunal         => .dialecticalAdversarial
  | .simplicialTriangulationAndRegge   => .groupCochainStructure
  | .normalFormConfluentChase          => .groupCochainStructure
  | .failClosedTypedRefusal            => .dialecticalAdversarial
  | .interactiveTuiReplBoard           => .carrierRepresentation
  | .fourECognitiveAutopoiesis         => .dialecticalAdversarial
  | .polygraphConfluenceConsensus      => .dialecticalAdversarial
  | .mub6ModuliVariety                 => .foundationalMechanization
  | .genesisFirstCutArb                => .foundationalMechanization
  | .multiAgentDebateOversight         => .dialecticalAdversarial

/-- The full list of canonical modes, in manifest (id) order. -/
def allModes : List Mode :=
  [ .hieroglyphicsAndGlyphAlphabets
  , .packetsAndSealedEnvelopes
  , .attentionHeadAndLogitSteering
  , .epistemicAntibodyInjections
  , .skillInjectionAndOperadMorphisms
  , .cotScratchpadBoundaryProbes
  , .snPermutationAndBraidEquivariance
  , .discreteCochainInvolutions
  , .lean4ProofKernelElaboration
  , .cemeteryDagMining
  , .wolandAdversarialTribunal
  , .simplicialTriangulationAndRegge
  , .normalFormConfluentChase
  , .failClosedTypedRefusal
  , .interactiveTuiReplBoard
  , .fourECognitiveAutopoiesis
  , .polygraphConfluenceConsensus
  , .mub6ModuliVariety
  , .genesisFirstCutArb
  , .multiAgentDebateOversight ]

/-!
## Structures recording the manifest data model
-/

/-- The contract record for a single mode, as declared in the manifest. -/
structure ModeContract where
  /-- The manifest identifier of the mode. -/
  id : Nat
  /-- The contract file path of the mode. -/
  file : String
  /-- The human-readable name of the mode. -/
  name : String
  /-- The cluster label of the mode. -/
  cluster : String
  deriving Repr

/-- Build the `ModeContract` record associated with a canonical mode. -/
def Mode.contract (m : Mode) : ModeContract where
  id := m.id
  file := m.file
  name := m.name
  cluster := m.cluster.label

/-- A cluster entry in the manifest: a name together with its member modes. -/
structure ClusterEntry where
  /-- The cluster itself. -/
  cluster : Cluster
  /-- The member modes of the cluster. -/
  modes : List Mode
  deriving Repr

/-- The cluster entries of the manifest, in cluster order. -/
def clusterEntries : List ClusterEntry :=
  [ { cluster := .carrierRepresentation
    , modes := [ .hieroglyphicsAndGlyphAlphabets, .packetsAndSealedEnvelopes
               , .cotScratchpadBoundaryProbes, .interactiveTuiReplBoard ] }
  , { cluster := .internalSteering
    , modes := [ .attentionHeadAndLogitSteering, .epistemicAntibodyInjections
               , .skillInjectionAndOperadMorphisms ] }
  , { cluster := .groupCochainStructure
    , modes := [ .snPermutationAndBraidEquivariance, .discreteCochainInvolutions
               , .simplicialTriangulationAndRegge, .normalFormConfluentChase ] }
  , { cluster := .dialecticalAdversarial
    , modes := [ .cemeteryDagMining, .wolandAdversarialTribunal
               , .failClosedTypedRefusal, .fourECognitiveAutopoiesis
               , .polygraphConfluenceConsensus, .multiAgentDebateOversight ] }
  , { cluster := .foundationalMechanization
    , modes := [ .lean4ProofKernelElaboration, .mub6ModuliVariety
               , .genesisFirstCutArb ] } ]

/-- The manifest itself: metadata together with all mode contracts. -/
structure Manifest where
  /-- The version string of the manifest. -/
  manifest_version : String
  /-- The title of the manifest. -/
  title : String
  /-- A short description of the manifest. -/
  description : String
  /-- The cluster entries of the manifest. -/
  clusters : List ClusterEntry
  /-- The mode contracts of the manifest, in id order. -/
  modes : List ModeContract
  deriving Repr

/-- The canonical manifest of the twenty play modes (version 2.0.0). -/
def pfpManifest : Manifest where
  manifest_version := "2.0.0"
  title := "The Twenty Canonical Modes of The Symbol Game (PFP)"
  description :=
    "Complete taxonomy of the twenty operational modalities spanning Carrier & Representation, " ++
    "Internal Steering, Algebraic Structure, Dialectical Adversarial Bout, and " ++
    "Foundational Mechanization."
  clusters := clusterEntries
  modes := allModes.map Mode.contract

/-!
## Basic facts about the taxonomy
-/

/-- There are exactly twenty canonical modes. -/
theorem allModes_length : allModes.length = 20 := by decide

/-- There are exactly five canonical clusters. -/
theorem allClusters_length : allClusters.length = 5 := by decide

/-- The `allModes` list enumerates every constructor of `Mode` exactly once;
equivalently, `Mode` has exactly twenty inhabitants as listed. -/
theorem allModes_complete : ∀ m : Mode, m ∈ allModes := by
  intro m
  cases m <;> simp [allModes]

/-- The manifest ids of the canonical modes are distinct: `Mode.id` is injective. -/
theorem Mode.id_injective : Function.Injective Mode.id := by
  intro a b h
  cases a <;> cases b <;> simp_all [Mode.id]

/-- The manifest id of a mode matches its position in `allModes` (1-indexed). -/
theorem Mode.id_eq_idx (m : Mode) (h : m ∈ allModes)
    : ∃ i : Nat, i < allModes.length ∧ allModes[i]! = m ∧ i + 1 = m.id := by
  sorry

/-- Every mode id lies strictly between 0 and 21. -/
theorem Mode.id_range : ∀ m ∈ allModes, 0 < m.id ∧ m.id ≤ 20 := by
  decide

/-- Every mode in the list is assigned to some canonical cluster. -/
theorem Mode.cluster_total (m : Mode) : m.cluster ∈ allClusters := by
  cases m <;> simp [Mode.cluster, allClusters]

/-- The number of modes in each cluster, per the manifest:
Cluster I has 4, Cluster II has 3, Cluster III has 4, Cluster IV has 6, and
Cluster V has 3. -/
theorem clusterSizes :
    (allModes.filter (fun m => m.cluster == Cluster.carrierRepresentation)).length = 4
  ∧ (allModes.filter (fun m => m.cluster == Cluster.internalSteering)).length = 3
  ∧ (allModes.filter (fun m => m.cluster == Cluster.groupCochainStructure)).length = 4
  ∧ (allModes.filter (fun m => m.cluster == Cluster.dialecticalAdversarial)).length = 6
  ∧ (allModes.filter (fun m => m.cluster == Cluster.foundationalMechanization)).length = 3 := by
  decide

/-- The five cluster sizes sum to the total of twenty modes. -/
theorem clusterSizes_sum :
    (allModes.filter (fun m => m.cluster == Cluster.carrierRepresentation)).length
  + (allModes.filter (fun m => m.cluster == Cluster.internalSteering)).length
  + (allModes.filter (fun m => m.cluster == Cluster.groupCochainStructure)).length
  + (allModes.filter (fun m => m.cluster == Cluster.dialecticalAdversarial)).length
  + (allModes.filter (fun m => m.cluster == Cluster.foundationalMechanization)).length
    = 20 := by
  decide

/-- Every mode recorded in a cluster entry carries that cluster's assignment. -/
theorem clusterEntry_consistent (e : ClusterEntry) (h : e ∈ clusterEntries)
    (m : Mode) (hm : m ∈ e.modes) : m.cluster = e.cluster := by
  sorry

/-- The modes recorded across all cluster entries are exactly the canonical
modes, with no omissions and no duplications. -/
theorem clusterEntries_complete :
    ∀ m : Mode, m ∈ allModes ↔ ∃ e ∈ clusterEntries, m ∈ e.modes := by
  sorry

/-- Each cluster entry's mode list agrees with the filter of `allModes` by
cluster assignment. -/
theorem clusterEntry_filter (c : Cluster) (h : c ∈ allClusters) :
    (clusterEntries.find? (fun e => e.cluster == c)).map (·.modes)
      = some (allModes.filter (fun m => m.cluster == c)) := by
  sorry

/-- The manifest's mode list is the list of contracts of the canonical modes,
in id order. -/
theorem manifest_modes_eq : pfpManifest.modes = allModes.map Mode.contract := by
  rfl

/-- The manifest carries the canonical version string. -/
theorem manifest_version : pfpManifest.manifest_version = "2.0.0" := by
  rfl

/-- The manifest records exactly twenty mode contracts. -/
theorem manifest_modes_length : pfpManifest.modes.length = 20 := by
  simp [manifest_modes_eq, allModes_length]

/-- The manifest records exactly five cluster entries. -/
theorem manifest_clusters_length : pfpManifest.clusters.length = 5 := by
  simp [pfpManifest, clusterEntries]

/-!
## Key individual mode assignments, recorded as theorems
-/

theorem mode01_cluster :
    Mode.hieroglyphicsAndGlyphAlphabets.cluster = Cluster.carrierRepresentation := rfl

theorem mode02_cluster :
    Mode.packetsAndSealedEnvelopes.cluster = Cluster.carrierRepresentation := rfl

theorem mode03_cluster :
    Mode.attentionHeadAndLogitSteering.cluster = Cluster.internalSteering := rfl

theorem mode04_cluster :
    Mode.epistemicAntibodyInjections.cluster = Cluster.internalSteering := rfl

theorem mode05_cluster :
    Mode.skillInjectionAndOperadMorphisms.cluster = Cluster.internalSteering := rfl

theorem mode06_cluster :
    Mode.cotScratchpadBoundaryProbes.cluster = Cluster.carrierRepresentation := rfl

theorem mode07_cluster :
    Mode.snPermutationAndBraidEquivariance.cluster = Cluster.groupCochainStructure := rfl

theorem mode08_cluster :
    Mode.discreteCochainInvolutions.cluster = Cluster.groupCochainStructure := rfl

theorem mode09_cluster :
    Mode.lean4ProofKernelElaboration.cluster = Cluster.foundationalMechanization := rfl

theorem mode10_cluster :
    Mode.cemeteryDagMining.cluster = Cluster.dialecticalAdversarial := rfl

theorem mode11_cluster :
    Mode.wolandAdversarialTribunal.cluster = Cluster.dialecticalAdversarial := rfl

theorem mode12_cluster :
    Mode.simplicialTriangulationAndRegge.cluster = Cluster.groupCochainStructure := rfl

theorem mode13_cluster :
    Mode.normalFormConfluentChase.cluster = Cluster.groupCochainStructure := rfl

theorem mode14_cluster :
    Mode.failClosedTypedRefusal.cluster = Cluster.dialecticalAdversarial := rfl

theorem mode15_cluster :
    Mode.interactiveTuiReplBoard.cluster = Cluster.carrierRepresentation := rfl

theorem mode16_cluster :
    Mode.fourECognitiveAutopoiesis.cluster = Cluster.dialecticalAdversarial := rfl

theorem mode17_cluster :
    Mode.polygraphConfluenceConsensus.cluster = Cluster.dialecticalAdversarial := rfl

theorem mode18_cluster :
    Mode.mub6ModuliVariety.cluster = Cluster.foundationalMechanization := rfl

theorem mode19_cluster :
    Mode.genesisFirstCutArb.cluster = Cluster.foundationalMechanization := rfl

theorem mode20_cluster :
    Mode.multiAgentDebateOversight.cluster = Cluster.dialecticalAdversarial := rfl

/-- The ids of the modes are exactly the numbers 1 through 20. -/
theorem mode_ids_are_1_to_20 :
    allModes.map Mode.id = List.range 20 |>.map (· + 1) := by
  simp [allModes, List.range_succ, Mode.id]
  decide
