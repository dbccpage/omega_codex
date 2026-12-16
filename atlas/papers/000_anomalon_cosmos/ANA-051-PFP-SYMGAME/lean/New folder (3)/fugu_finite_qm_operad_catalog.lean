/-!
  Finite quantum-mechanics operad reference catalog, projected from the pinned
  source collections recorded in `omega.pfp.operad-reference-catalog.v1`.
  This file records the catalog's kinds, signatures, coverage counts, source
  pins, claim hygiene, and binding/witness structure as Lean declarations.
  Unproved statements are recorded with `sorry`.
-/

namespace Omega.PFP.FiniteQMOperadCatalog

/-! ## Schema and revision pins -/

def schemaId : String := "omega.pfp.operad-reference-catalog.v1"

def sourceRevision : String :=
  "39ffdbb2709001c6607b3f0d94f0af3236dfb905"

def companionSourceRevision : String :=
  "b72fad2cb34e183ef0c58aba4f252424cd3c18c9"

inductive AuthorityEffect where
  | none
  deriving Repr, BEq

def authorityEffect : AuthorityEffect := AuthorityEffect.none

theorem authority_effect_is_none : authorityEffect = AuthorityEffect.none := rfl

/-! ## Entry kinds, evidence, residual effects -/

inductive EntryKind where
  | hostGuard
  | hostOperation
  | identity
  | literature
  | nativeType
  | qmBinding
  | qmPromptFamily
  | runtimeOperation
  | skillOperation
  | templateFamily
  deriving Repr, BEq

def kindName : EntryKind → String
  | .hostGuard => "host_guard"
  | .hostOperation => "host_operation"
  | .identity => "identity"
  | .literature => "literature"
  | .nativeType => "native_type"
  | .qmBinding => "qm_binding"
  | .qmPromptFamily => "qm_prompt_family"
  | .runtimeOperation => "runtime_operation"
  | .skillOperation => "skill_operation"
  | .templateFamily => "template_family"

inductive QmStage where
  | adsCft | authorization | causalQft | computation | constructorTheory
  | continuumInterface | dressingField | engineCustody | fermionSign
  | finiteGauge | finiteHilbert | finiteObstruction | finiteQcd | finiteQed
  | finiteQg | finiteQmCore | finiteQmDynamics | finiteQmStructure
  | finiteTopological | genesis | genesisToHigher | implementation
  | implementationCore | implementationSibling | l1Emergence | l1ToL2
  | loopQuantumGravity | majorana | mssnSn | mutuallyUnbiasedBases
  | observerPresheaf | pregenesis | tensorComposition | wdp
  deriving Repr, BEq

def qmStages : List QmStage :=
  [.adsCft, .authorization, .causalQft, .computation, .constructorTheory,
   .continuumInterface, .dressingField, .engineCustody, .fermionSign,
   .finiteGauge, .finiteHilbert, .finiteObstruction, .finiteQcd, .finiteQed,
   .finiteQg, .finiteQmCore, .finiteQmDynamics, .finiteQmStructure,
   .finiteTopological, .genesis, .genesisToHigher, .implementation,
   .implementationCore, .implementationSibling, .l1Emergence, .l1ToL2,
   .loopQuantumGravity, .majorana, .mssnSn, .mutuallyUnbiasedBases,
   .observerPresheaf, .pregenesis, .tensorComposition, .wdp]

/-! ## Pinned sources -/

structure SourcePin where
  path : String
  byteLength : Nat
  sha256 : String

def pinnedSources : List SourcePin :=
  [ { path := "omega_engine/crates_rs/omega_operad_theory/src/geometric/little_disks.rs"
    , byteLength := 5328
    , sha256 := "c53824719e69a512fe253ba84e44c60181f202889e08642eb18697993bacb50c" }
  , { path := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs"
    , byteLength := 6997
    , sha256 := "b7dcabbf311c71d949103c83c397c1b3b32977435497cb1e7496ebe8462ed3a0" }
  , { path := "omega_engine/crates_rs/omega_symbol_game_runtime/src/cochain.rs"
    , byteLength := 41017
    , sha256 := "c324dc40d52818d23c350f65d7713acab9e81db6593ffcd6dd904086069807bd" }
  , { path := "omega_engine_operads/skill_operad/json/capability_catalog.v1.json"
    , byteLength := 340653
    , sha256 := "c93a39b40f4a6c64947effc27c3eec38629dc4f50b3f244a864213cc71bea43a" }
  , { path := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , byteLength := 94651
    , sha256 := "1c70ca420b8aee9623a8d28e07964aa7b58cfdd10f9b2897f39ab55b33a09b9c" }
  , { path := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , byteLength := 7690
    , sha256 := "e21b692dbd6f190c0623b21d5112f3247568aea757713d5e407fb1e16def1bee" }
  , { path := "omega_engine_pfp/fixtures/finite_qm_workflow/source_snapshot/b72fad2cb34e183ef0c58aba4f252424cd3c18c9/dag/derivation_dag.json"
    , byteLength := 4923533
    , sha256 := "ae5ba1f871ed68cc2fd95a78f8061934c00c4b1d6835e6c1aa2acd3cfff3f326" }
  , { path := "omega_engine_pfp/fixtures/finite_qm_workflow/source_snapshot/b72fad2cb34e183ef0c58aba4f252424cd3c18c9/dag/derivation_dag_operads.binding.yaml"
    , byteLength := 26597
    , sha256 := "3c48635fc3426e5282af271dd52e160f97f64cf8ed1b41f83c1bee7835e51d59" }
  , { path := "omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_categorical.yaml"
    , byteLength := 6965
    , sha256 := "92b4f0e6b683a556f926b9ea64472000d53c68df72148a94d638982333c5e7ee" }
  , { path := "omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml"
    , byteLength := 9202
    , sha256 := "8606c60b81d9c044a7742c3281faa93532f1583d3a56828631cb680c26c1a115" }
  , { path := "omega_engine_pfp/tests/demo_004/finite_qm_derivation_pfp/operad_mining/miner.py"
    , byteLength := 76855
    , sha256 := "2aa37d5f52503d0a8a9ca13d500e3687601f5d67d78bc067df7a31c712c3252a" }
  , { path := "omega_engine_pfp/tests/demo_004/finite_qm_derivation_pfp/operad_mining/remaining_142_specs.py"
    , byteLength := 27653
    , sha256 := "5eb39a55cafd0fa5b689c66fee8ee631b378cc1c86b38652f0c19c9fab09c712" } ]

/-! ## Catalog entries -/

structure CatalogEntry where
  id : String
  name : String
  kind : EntryKind
  evidence : String
  source : String
  arity : Nat := 0
  inputs : List String := []
  output : String := ""
  binding : String := ""
  residualEffect : String := ""

/-- The eight declared host guards. -/
def hostGuardEntries : List CatalogEntry :=
  [ { id := "host_guard:ara.refuse_undeclared_omission"
    , name := "ara.refuse_undeclared_omission"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["State"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_ara_omissions" }
  , { id := "host_guard:ara.refuse_unrecomputed_hash"
    , name := "ara.refuse_unrecomputed_hash"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Ledger.source_hashes"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_ara_mutated" }
  , { id := "host_guard:glossa.refuse_missing_claim_envelope"
    , name := "glossa.refuse_missing_claim_envelope"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Paper"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_claim_envelope_missing" }
  , { id := "host_guard:gti.refuse_duplicate_test_basename"
    , name := "gti.refuse_duplicate_test_basename"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["State"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_gti_collision" }
  , { id := "host_guard:gti.refuse_sys_path_hack"
    , name := "gti.refuse_sys_path_hack"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_gti_path_hack" }
  , { id := "host_guard:sfh.refuse_bare_except"
    , name := "sfh.refuse_bare_except"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_fires_on" }
  , { id := "host_guard:sfh.refuse_pass_handler"
    , name := "sfh.refuse_pass_handler"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_fires_on" }
  , { id := "host_guard:sfh.refuse_rust_unwrap"
    , name := "sfh.refuse_rust_unwrap"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_fires_on" } ]

/-- The fifteen host-bound operations. -/
def hostOperationEntries : List CatalogEntry :=
  [ { id := "host_operation:ara.bind_source_hashes", name := "ara.bind_source_hashes"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["State"], output := "Ledger.source_hashes"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_ara_bind" }
  , { id := "host_operation:ara.receipt", name := "ara.receipt"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Audit.verdict"], output := "Receipt"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_ara_receipt" }
  , { id := "host_operation:ara.refute", name := "ara.refute"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 2, inputs := ["Ledger.source_hashes", "Audit"], output := "Audit.verdict"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_ara_refute" }
  , { id := "host_operation:glossa.merge_hits", name := "glossa.merge_hits"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 2, inputs := ["Audit.hype_hits", "Audit.hype_hits"], output := "Audit.hype_hits"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_glossa_merge" }
  , { id := "host_operation:glossa.propose_replacements", name := "glossa.propose_replacements"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Audit.hype_hits"], output := "Audit.lint_diff"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_glossa_replacements" }
  , { id := "host_operation:glossa.report", name := "glossa.report"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Audit.lint_diff"], output := "Audit"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_glossa_report" }
  , { id := "host_operation:glossa.scan_hype_code", name := "glossa.scan_hype_code"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "Audit.hype_hits"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_glossa_code" }
  , { id := "host_operation:glossa.scan_hype_prose", name := "glossa.scan_hype_prose"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Paper"], output := "Audit.hype_hits"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_glossa_prose" }
  , { id := "host_operation:gti.layout_check", name := "gti.layout_check"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["State"], output := "Audit.layout_findings"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_gti_layout" }
  , { id := "host_operation:gti.receipt", name := "gti.receipt"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 2, inputs := ["Audit.shadow_violations", "Audit.layout_findings"], output := "Receipt"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_gti_receipt" }
  , { id := "host_operation:gti.shadow_scan", name := "gti.shadow_scan"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "Audit.shadow_violations"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_gti_shadow" }
  , { id := "host_operation:mnc.gate", name := "mnc.gate"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 2, inputs := ["Code.purged", "Audit"], output := "Code"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_mnc_gate" }
  , { id := "host_operation:mnc.purge", name := "mnc.purge"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "Code.purged"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_mnc_purge" }
  , { id := "host_operation:sfh.report", name := "sfh.report"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Audit.sfh_findings"], output := "Audit"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_report" }
  , { id := "host_operation:sfh.scan", name := "sfh.scan"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "Audit.sfh_findings"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_scan" } ]

/-- The ten registry identity operations. -/
def identityEntries : List CatalogEntry :=
  [ { id := "identity:id_audit", name := "id_audit", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Audit"], output := "Audit"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_code", name := "id_code", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Code"], output := "Code"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_contract", name := "id_contract", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Contract"], output := "Contract"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_diagram", name := "id_diagram", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Diagram"], output := "Diagram"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_ledger", name := "id_ledger", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Ledger"], output := "Ledger"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_paper", name := "id_paper", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Paper"], output := "Paper"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_post", name := "id_post", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Post"], output := "Post"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_proof", name := "id_proof", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Proof"], output := "Proof"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_receipt", name := "id_receipt", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Receipt"], output := "Receipt"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_state", name := "id_state", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["State"], output := "State"
    , residualEffect := "residual_unknown" } ]

/-- The twelve native operad-related type declarations. -/
def nativeTypeEntries : List CatalogEntry :=
  [ { id := "native_type:AlgebraModule", name := "AlgebraModule", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:BarCobarResolution", name := "BarCobarResolution", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:ColouredCooperad", name := "ColouredCooperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:ExactIntervalOperad", name := "ExactIntervalOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/geometric/little_disks.rs" }
  , { id := "native_type:KoszulDualBuilder", name := "KoszulDualBuilder", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:LittleDisksConfiguration", name := "LittleDisksConfiguration", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:MonoidalOperad", name := "MonoidalOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:OEASWorkflowOperad", name := "OEASWorkflowOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:OperadicModule", name := "OperadicModule", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:PlanarColoredOperad", name := "PlanarColoredOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:QuadraticOperad", name := "QuadraticOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:SymmetricColoredOperad", name := "SymmetricColoredOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" } ]

/-- The single native runtime operation (separate execution receipt required). -/
def runtimeEntries : List CatalogEntry :=
  [ { id := "runtime_operation:cochain_evaluate", name := "cochain_evaluate"
    , kind := .runtimeOperation
    , evidence := "SOURCE_DECLARED_NATIVE_ACTION_SEPARATE_EXECUTION_RECEIPT_REQUIRED"
    , source := "omega_engine/crates_rs/omega_symbol_game_runtime/src/cochain.rs"
    , arity := 4
    , inputs := ["PromptCellComplex", "EdgeCochain", "PrimalPotential", "DualWitness"]
    , output := "CochainDisposition" } ]

/-- The two prompt template families. -/
def templateEntries : List CatalogEntry :=
  [ { id := "template_family:template_operad_categorical/categorical_operad_family"
    , name := "template_operad_categorical/categorical_operad_family"
    , kind := .templateFamily, evidence := "TEMPLATE_DECLARATION"
    , source := "omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_categorical.yaml" }
  , { id := "template_family:template_operad_compressed/compressed_operad_family"
    , name := "template_operad_compressed/compressed_operad_family"
    , kind := .templateFamily, evidence := "TEMPLATE_DECLARATION"
    , source := "omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml" } ]

/-- Bounded literature references: published operad-type names, not executable. -/
def literatureSourceArxivTypes : String := "https://arxiv.org/abs/1101.0267v1"

def literatureNames : List String :=
  [ "2Pois", "2as", "2as-dual", "A-infinity", "Akivis", "Alternative", "As", "As-2"
  , "As-compatible-2", "BV", "Brace", "C-infinity", "CTD", "CTD-dual", "Com", "ComMag"
  , "ComMag-dual", "ComTrias", "Dend", "Dend-infinity", "DiPreLie", "Dias", "Dipt"
  , "Dipt-dual", "DoubleLie", "Dup", "Dup-dual", "GenMag", "Gerst", "HyperCom"
  , "Interchange", "Jordan-triples", "L-dend", "L-infinity", "Leib", "Lie"
  , "Lie-Yamaguti", "Lie-admissible", "Lie-triple-system", "Mag", "MagFine", "Malcev"
  , "Moufang", "Multibrace", "NAP", "Nil2", "Novikov", "P-infinity", "Param1rel"
  , "Perm", "Pois", "PostLie", "PreLie", "PreLiePerm", "Quadri", "Quadri-dual"
  , "Sabinin", "Trias", "Tridend", "Xi-plus-minus", "Zinb"
  , "coloured-star-operads", "partially-associative-ternary", "self-dual-none"
  , "totally-associative-ternary" ]

def literatureEntries : List CatalogEntry :=
  literatureNames.map (fun n =>
    { id := "literature:" ++ n, name := n, kind := .literature
      , evidence := "LITERATURE_REFERENCE_NOT_EXECUTABLE"
      , source := literatureSourceArxivTypes : CatalogEntry })

/-! ## QM bindings (language anchors declared, not re-executed) -/

structure QmBinding where
  name : String
  codeWitness : String
  proofAnchor : String
  nodes : List String

def codeAnchorPrefix : String :=
  "external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4"

def fullCodeAnchor (b : QmBinding) : String :=
  codeAnchorPrefix ++ "::" ++ b.codeWitness

def dagClosurePrefix : String :=
  "lean4/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure."

def qmBindings : List QmBinding :=
  [ { name := "DS_QM_DYNAMICS_STRUCTURE_MAJORANA"
    , codeWitness := "verify_ds_qm_dynamics_structure_and_majorana_witness"
    , proofAnchor := dagClosurePrefix ++ "qm081_stochastic_l1_contraction"
    , nodes := [ "DS-QM021-IDEMPOTENT-CONDITIONING", "DS-QM030-UNGRADED-OVERCOUNT"
               , "DS-QM032-FINITE-FEYNMAN-SHADOW", "DS-QM040-GAUSSINT-LAMBDA-COMMUTATOR-WITNESS"
               , "DS-QM061-BUILDABILITY-SET-S", "DS-QM064-074-083-ANNEX-REDIRECT-ROWS"
               , "DS-QM080-IMPORT-FREE-TRACE-NORM-CORE", "DS-QM081-CPTP-MONOTONE-NOT-SELECTING"
               , "DS-QM081-STOCHASTIC-L1-CONTRACTION", "DS-QM082-STOCHASTIC-KERNEL-CPTP-DIAGONAL"
               , "DS-QM090-092-AUTHORITY-FIREWALL", "DS-QM093-QUANTUM-COCHAIN-D1D0-ZERO"
               , "DS-QM110-111-LQG-GR-KINEMATICAL-SHADOWS", "DS-QM212-MAJORANA-PROBLEM"
               , "FQ-IMPL-WDP-AMPLITUDE-BRIDGE", "FQ-IMPL-REALIFICATION-ADAPTER"
               , "FQ-IMPL-PAIRING-AUDIT" ] }
  , { name := "FQ_CORE_AND_K23_DUALITY"
    , codeWitness := "verify_fq_core_and_k23_duality_witness"
    , proofAnchor := dagClosurePrefix ++ "k23_uncentered_zero_duality_gap"
    , nodes := [ "FQ-PRIM-TO-QM-SELECTION-OPEN", "FQ-POWER-RULE-P2-SELECTION"
               , "FQ-CABELLO-FRAME-POLYTOPE-146", "FQ-TRACE-NORM-FROM-CPTP-MONOTONICITY"
               , "FQ-TRACE-ZERO-DUALITY-K23", "GP-GAP-EXACT-DUALITY" ] }
  , { name := "IMPL_NF002_THYMUS_LGGR"
    , codeWitness := "verify_impl_nf002_thymus_and_lggr_witness"
    , proofAnchor := "lean4/LggrFiniteResults.lean::LggrFiniteResults.totalSatWeight3_le_two_mul_mass"
    , nodes := [ "IMPL-FSP-SWITCHING-NORMAL-FORM-NF002", "IMPL-THYMUS-SCREENING-SOUNDNESS"
               , "IMPL-LGGR-FINITE-RESULTS-LEAN" ] }
  , { name := "L1_SECTOR_WEIGHTS_AND_DENSITY_LIFT"
    , codeWitness := "verify_l1_sector_weights_and_density_lift_witness"
    , proofAnchor := dagClosurePrefix ++ "sector_weights_sum_to_phi1"
    , nodes := [ "L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED", "L1-DENSITY-LIFT-SIGNED-SQRT-PUB009" ] }
  , { name := "L1_TO_L2_BRIDGES_AND_LADDER"
    , codeWitness := "verify_l1_to_l2_bridges_and_ladder_witness"
    , proofAnchor := dagClosurePrefix ++ "qm121_ladder_rungs_2_to_6_certificate"
    , nodes := [ "L1-QM020-THM4-HILBERT-LIFT-REDUNDANCY", "L1-QM020-THM6-P1-SCOPE-FENCE"
               , "L1-QM020-THM7-REPRESENTATION-CAPACITY", "L1-QM003-C17-COMPOSABLE-FACTORIZATION"
               , "L1-QM121-LADDER-RUNGS-2-6" ] }
  , { name := "PG_GEN_REWRITING_AND_SAMENESS"
    , codeWitness := "verify_genesis_rewriting_and_sameness_witness"
    , proofAnchor := "atlas/papers/finite_obstruction_calculus/genesis_ongoing/lean4/Second/Rename.lean::Seed.Second.obstruction_persists_reach"
    , nodes := [ "PG-GEN-REWRITING-COMMUTATION", "PG-GEN-SAMENESS-REFINEMENTS" ] }
  , { name := "PG_GEN_SUPPLY_ERASURE"
    , codeWitness := "verify_genesis_supply_erasure_witness"
    , proofAnchor := "education/genesis_primitives/primitives/lean4/SupplyErasure.lean::GenesisPrimitives.SupplyErasure.replayE_filter_supply"
    , nodes := [ "PG-GEN-SUPPLY-ERASURE" ] }
  , { name := "PG_PREGEN_CONSTRUCTIVE_SUMMARY"
    , codeWitness := "verify_pregenesis_constructive_summary_witness"
    , proofAnchor := "external:sha256:dd07f28f989eee33fbccd3ee213fab1eda3d533df2f96b5089975ae046fb7fcc::PreMssnListed.listed_history_report_criterion"
    , nodes := [ "PG-PREGEN-CONSTRUCTIVE-SUMMARY" ] }
  , { name := "PG_SN_OFF_IMAGE_REFUSAL"
    , codeWitness := "verify_sn_off_image_refusal_witness"
    , proofAnchor := "education/symmetric_group_presentations/lean4/SnOffImage.lean::SnOffImage.nonDescent_iff_off_image"
    , nodes := [ "PG-SN-OFF-IMAGE-REFUSAL" ] }
  , { name := "PG_WDP_OBLIGATIONS_AND_GROWTH"
    , codeWitness := "verify_wdp_obligations_and_growth_witness"
    , proofAnchor := dagClosurePrefix ++ "traceObligation_append"
    , nodes := [ "PG-OBLIGATION-MONOID", "PG-WDP-GENESIS-BRIDGE-OBLIGATIONS"
               , "PG-WDP-GROWTH-NO-REPAIR", "PG-WDP-QUOTIENT-EXACT-SEQUENCE" ] }
  , { name := "TRANCHE10_CHSH_TSIRELSON_PR_BOX_TIER3_UNIQUENESS_EDGEWISE_L1_AND_IMPORTS"
    , codeWitness := "verify_tranche10_chsh_tsirelson_pr_box_tier3_uniqueness_edgewise_l1_and_import_boundaries_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm073_bell_chsh_pythagorean_tsirelson_vs_pr_box_and_local_bound"
    , nodes := [ "DS-QM073-BELL-THEOREM-OBSTRUCTED", "DS-QM073-FINITE-CHSH-AND-PR-BOX"
               , "DS-QM090-093-QM-UNIQUENESS-TIER3", "L1-GS000-EDGEWISE-L1"
               , "L1-QM020-THM2B-MINKOWSKI", "L1-IMP-SQRT-FIELD"
               , "L1-IMP-HAAR-INDEPENDENT-PHASES", "FQ-POSITIVE-WEIGHTS-ADMITTED"
               , "FQ-DECLARED-QUANTUM-INTERFACE", "GP-IMPORT-CONTINUUM-HILBERT"
               , "DS-QM033-064-074-083-QHELD-CONTINUUM", "DS-QM043-DECOHERENCE-FUNCTIONAL-IMPORT" ] }
  , { name := "TRANCHE11_ADMITTED_PRIMITIVES_DEFINITIONS_AND_IMPORTED_ASSUMPTIONS"
    , codeWitness := "verify_tranche11_admitted_primitives_definitions_and_imported_assumptions_witness"
    , proofAnchor := dagClosurePrefix ++ "gp_and_l1_imported_field_circle_dilation_and_time_interpolation_boundaries"
    , nodes := [ "PG-ROOT-DIFF-STRUCTURE", "PG-INERT-DIAMOND", "PG-SIX-OPERATIONS"
               , "PG-PRIMDIFF-AXIOMS", "PG-MSS0-ONLY-DIAMOND", "PG-GEN-REGIME-EVENTS"
               , "L1-OBSERVER-AXIOMS-H1-H5", "L1-CHAIN-D1D0-AXIOM"
               , "L1-WDP-WINDOW-PHI1-GAMMA2", "L1-WDP-WITNESS-MASS"
               , "L1-WDP-REALIFICATION-J", "L1-IMP-COMPLEX-FIELD"
               , "GP-IMPORT-CIRCLE-U1", "GP-IMPORT-CPTP-CLASS"
               , "GP-IMPORT-CONTINUOUS-TIME", "DS-CPTP-COMPLETE-POSITIVITY-IMPORT"
               , "DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY", "FQ-IMPL-F64-GATING"
               , "DS-QM103-SHOW-THE-PACKET-PROTOCOL" ] }
  , { name := "TRANCHE12_PG_L1_FQ_GP_SECOND_WITNESS_CERTIFICATES"
    , codeWitness := "verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_power_p2_cabello_146_and_weyl_commutant_irreducibility"
    , nodes := [ "PG-COLLAPSE-BARRIER", "PG-WDP-PROTECTED-QUESTIONS"
               , "L1-QM002-O022A-PHI1-QUOTIENT", "L1-FRAMEWORK-KKT-CERT"
               , "L1-OPERATOR-LIFT-TRACE-EMBED-013", "L1-QM020-THM5-PHASE-AVERAGED-SHADOW"
               , "L1-QM020-THM7-REPRESENTATION-CAPACITY", "L1-QM121-LADDER-RUNGS-2-6"
               , "FQ-POWER-RULE-P2-SELECTION", "FQ-CABELLO-FRAME-POLYTOPE-146"
               , "FQ-WEYL-FINITE-SCHRODINGER-IRREDUCIBILITY", "FQ-IMPL-WDP-AMPLITUDE-BRIDGE"
               , "FQ-IMPL-REALIFICATION-ADAPTER", "FQ-IMPL-PAIRING-AUDIT"
               , "GP-FIN-GAUSS-MATRIX-ALGEBRA" ] }
  , { name := "TRANCHE13_DS_QM_FINAL_16_SECOND_WITNESS_CLOSURE"
    , codeWitness := "verify_tranche13_ds_qm_final_16_second_witness_closure_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm102_110_111_212_syndrome_hamming_lqg_wilson_and_majorana_braid"
    , nodes := [ "DS-QM030-GRADED-PATHSUM", "DS-QM030-UNGRADED-OVERCOUNT"
               , "DS-QM030-TRANSFER-OPERATOR-SHADOW", "DS-QM032-FINITE-FEYNMAN-SHADOW"
               , "DS-QM040-GAUSSINT-LAMBDA-COMMUTATOR-WITNESS", "DS-QM041-HEISENBERG-PICTURE-FINITE"
               , "DS-QM043-OFFDIAG-GLOBAL-WEIGHT-IDENTITY", "DS-QM021-IDEMPOTENT-CONDITIONING"
               , "DS-QM081-STOCHASTIC-L1-CONTRACTION", "DS-QM082-STOCHASTIC-KERNEL-CPTP-DIAGONAL"
               , "DS-QM090-092-AUTHORITY-FIREWALL", "DS-QM093-SURVIVAL-THEOREM"
               , "DS-QM093-QUANTUM-COCHAIN-D1D0-ZERO", "DS-QM102-SYNDROME-CAPACITY-BOUND"
               , "DS-QM110-111-LQG-GR-KINEMATICAL-SHADOWS", "DS-QM212-MAJORANA-PROBLEM" ] }
  , { name := "TRANCHE14_CROSS_STAGE_ROUTE_COMPOSITION_AND_SORKIN_HIERARCHY"
    , codeWitness := "verify_tranche14_cross_stage_route_composition_and_sorkin_hierarchy_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_core_phase_sorkin_gleason_busch_tsirelson_dynamics_route_composition"
    , nodes := [ "PG-ADMISSION-FLOOR", "PG-HISTORY-REPORT-CRITERION", "PG-DEMAND-ACCOUNTING"
               , "PG-REFINE-SEPARATES", "PG-OLD-IMAGE-INJECTIVE", "PG-SN-CARRIER"
               , "PG-FREE-MONOID-NONISO", "PG-CHAIN-RETRACTION"
               , "PG-WDP-DIAGNOSTIC-NOT-ROUTING", "L1-QM020-THM1-DIRECT-NORMALIZATION"
               , "L1-QM020-THM2A-L1-ADDITIVITY-DEFECT", "L1-QM122-PHASE-BLIND-FIBER-INTERFERENCE"
               , "L1-QM122-CIRCLE-SELECTOR-BOUNDARY", "L1-QM122-BORN-PAIRING-NONUNIQUE"
               , "GP-DROP-ONE-CENSUS", "FQ-FIVE-IMPORT-PROXY-SEPARATION"
               , "FQ-PRIMDIFF-QUOTIENT-KERNEL", "FQ-PHASE-FIBER-QUOTIENT"
               , "FQ-BORN-NORMALIZATION-REDUNDANCY", "FQ-SORKIN-READOUT-CLASS-QM208"
               , "FQ-BUSCH-EFFECT-FRAME", "FQ-TSIRELSON-SOS-Q-SQRT2"
               , "FQ-DISCRETE-DYNAMICS-DICHOTOMY", "FQ-DISCRETE-TIME-STONE-AMBIGUITY"
               , "FQ-EVERETT-RATIONAL-SECTOR-BOUNDARY" ] }
  , { name := "TRANCHE15_GAP_NONDERIVATION_COUNTERMODELS_AND_CONDITIONAL_ROUTE_BRIDGES"
    , codeWitness := "verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness"
    , proofAnchor := dagClosurePrefix ++ "l1_gap_u1_inner_product_orthogonal_additivity_and_isometric_dynamics_countermodels"
    , nodes := [ "L1-IMP-U1-PHASES", "L1-IMP-HILBERT-INNER-PRODUCT"
               , "L1-IMP-ORTHOGONAL-ADDITIVITY", "L1-IMP-LINEAR-ISOMETRIC-DYNAMICS"
               , "GP-IMPORT-COMPLEX-FIELD", "GP-IMPORT-GLEASON", "GP-IMPORT-TENSOR-PRODUCT"
               , "DS-QM030-PROJECTION-POSTULATE-AND-BORN-PAIRING-IMPORT"
               , "DS-CONTINUOUS-TIME-EXP-GENERATOR", "DS-QM061-BUILDABILITY-SET-S"
               , "DS-QM062-U1-RESIDUES-IMPORT", "PG-WDP-DEGREE1-WINDOW"
               , "FQ-CPTP-CLASS-DEFINITION", "FQ-CARRIER-CONTRACT-V2"
               , "FQ-GLEASON-D2-RATIONAL-PLANE-OBSTRUCTION", "FQ-CABELLO-NO-INTEGER-FRAME"
               , "FQ-TENSOR-LU-RIVAL-EXCLUSION", "FQ-CONTEXTUALITY-CECH-F2"
               , "FQ-COMMUTATOR-TRACE-OBSTRUCTION", "DS-QM080-IMPORT-FREE-TRACE-NORM-CORE"
               , "DS-QM081-CPTP-MONOTONE-NOT-SELECTING" ] }
  , { name := "TRANCHE16_MASTER_177_NODE_172_ROUTE_DAG_COMPLETENESS_AND_OPERAD_AUDIT"
    , codeWitness := "verify_tranche16_master_177_node_172_route_dag_completeness_and_operad_audit_witness"
    , proofAnchor := dagClosurePrefix ++ "master_operad_25_family_composition_and_end_to_end_chain_closure"
    , nodes := [ "PG-ROOT-DIFF-STRUCTURE", "PG-GEN-REGIME-EVENTS", "PG-SN-CARRIER"
               , "PG-WDP-QUOTIENT-EXACT-SEQUENCE", "L1-GS000-EDGEWISE-L1"
               , "L1-QM121-LADDER-RUNGS-2-6", "FQ-CARRIER-CONTRACT-V2"
               , "DS-QM030-GRADED-PATHSUM", "DS-QM090-092-AUTHORITY-FIREWALL"
               , "IMPL-LGGR-FINITE-RESULTS-LEAN" ] }
  , { name := "TRANCHE17_L1_EMERGENCE_GS000_GS001_REPLICA_AND_C10_BRANCH_CLOSURE"
    , codeWitness := "verify_tranche17_l1_emergence_gs000_gs001_replica_and_c10_branch_closure_witness"
    , proofAnchor := dagClosurePrefix ++ "gs001_maximal_symmetry_direction_independence_and_gauge_proportionality"
    , nodes := [ "L1-OBSERVER-AXIOMS-H1-H5", "L1-GS000-EDGEWISE-L1", "L1-GS001-GAUGE-L1"
               , "L1-WDP-CH08-C01-REPLICA-L1", "L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED"
               , "L1-QM020-C10-BRANCH-LOCALIZATION" ] }
  , { name := "TRANCHE18_DS_QM063_072_073_090_HOLONOMY_BIT_SHADOW_CHSH_AND_O022_CLOSURE"
    , codeWitness := "verify_tranche18_ds_qm063_072_073_090_holonomy_bit_shadow_chsh_and_o022_closure_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm063_tree_gauge_triviality_vertex_repair_and_l1_non_factorization"
    , nodes := [ "DS-QM061-L1-CANNOT-COMPUTE-INTERFERENCE", "DS-QM063-HOLONOMY-COHERENT-INTENSITY"
               , "DS-QM070-PRODUCT-NONFACTORIZATION", "DS-QM072-QUBIT-SUPERPOSITION-OBSTRUCTED"
               , "DS-QM073-FINITE-CHSH-AND-PR-BOX", "DS-QM073-BELL-THEOREM-OBSTRUCTED"
               , "DS-QM090-093-O022-REGISTRY-RELATIVE-MINIMALITY", "DS-QM090-093-QM-UNIQUENESS-TIER3" ] }
  , { name := "TRANCHE19_DS_QM062_094_101_206_U1_SELECTOR_EVERETT_THRESHOLD_AND_BOUNDARY_SYNTHESIS"
    , codeWitness := "verify_tranche19_ds_qm062_094_101_206_u1_selector_everett_threshold_and_boundary_synthesis_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm062_and_l1_u1_selector_frob_exclusions_and_gaussian_ring_injectivity"
    , nodes := [ "L1-U1-SELECTOR-OTHER-SEGMENT", "DS-QM062-U1-SELECTOR-LAYERS"
               , "DS-QM094-EVERETT-RELATIVE-STATE-CONTACT"
               , "DS-QM101-THRESHOLD-AS-CONDITIONAL-REPAIR-CERTIFICATE"
               , "DS-QM206-BOUNDARY-SYNTHESIS" ] }
  , { name := "TRANCHE20_DS_QM032_033_073_090_207_FEYNMAN_SCHRODINGER_EXCHANGE_AND_FIVE_IMPORT_CASCADE"
    , codeWitness := "verify_tranche20_ds_qm032_033_073_090_207_feynman_schrodinger_exchange_and_five_import_cascade_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm033_hermitian_graph_schrodinger_mass_conservation_and_lggr_holonomy"
    , nodes := [ "DS-QM032-CONTINUUM-LIMIT-CONDITIONAL", "DS-QM033-SCHRODINGER-DISCRETE-COCHAIN"
               , "DS-QM073-BELL-THEOREM-OBSTRUCTED", "DS-QM090-093-QM-UNIQUENESS-TIER3"
               , "DS-QM207-211-FIVE-IMPORT-CASCADE" ] }
  , { name := "TRANCHE21_PG_WDP_BRIDGE_SECTOR_WEIGHTS_QM122_FINISH_EMBEDDING_AND_BAKER"
    , codeWitness := "verify_tranche21_pg_wdp_bridge_sector_weights_qm122_finish_embedding_and_baker_witness"
    , proofAnchor := dagClosurePrefix ++ "pg_wdp_genesis_bridge_o01_o05_observer_completion_and_diamond_curl"
    , nodes := [ "PG-WDP-GENESIS-BRIDGE-OBLIGATIONS", "L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED"
               , "L1-QM122-LEFTOVER-MNC-NOT-RECOVERED", "FQ-GAP-REAL-EMBEDDING-CHOICE"
               , "FQ-ENTROPY-DICHOTOMY-BAKER" ] }
  , { name := "TRANCHE2_ROW_SPARSITY_BELL_TORSION_STRUCTURE"
    , codeWitness := "verify_tranche2_row_sparsity_bell_torsion_and_structure_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_phase_blind_descent_general_n_row_sparsity"
    , nodes := [ "FQ-PHASE-BLIND-DESCENT-ZERO-RETAINED", "L1-QM020-THM3-ROW-SPARSITY"
               , "FQ-BELL-CLASSICAL-JOINT-EXTENSION", "FQ-BELL-RATIONAL-VIOLATION-14-5"
               , "FQ-U1-TRANSPORT-N-TORSION", "FQ-GAP-U1-CIRCLE"
               , "DS-QM060-SUPERPOSITION-QUOTIENT-FIBER", "DS-QM061-L1-CANNOT-COMPUTE-INTERFERENCE"
               , "DS-QM070-PRODUCT-NONFACTORIZATION", "DS-QM071-ENTANGLEMENT-WITNESS-SOUNDNESS"
               , "DS-QM120-MERMIN-PERES-F2-OBSTRUCTION", "FQ-QM207-231-FINITE-MAP-CONTROLS"
               , "DS-QM072-QUBIT-SUPERPOSITION-OBSTRUCTED", "DS-QM073-BELL-THEOREM-OBSTRUCTED"
               , "DS-QM090-093-QM-UNIQUENESS-TIER3", "FQ-GAP-CONTINUUM-HILBERT-LIFT"
               , "FQ-GAP-BORN-UNIQUENESS-GLEASON", "FQ-GAP-TENSOR-UNIQUENESS"
               , "L1-QM122-LEFTOVER-MNC-NOT-RECOVERED" ] }
  , { name := "TRANCHE3_EMERGENCE_DYNAMICS_HEISENBERG_QEC"
    , codeWitness := "verify_tranche3_emergence_dynamics_heisenberg_and_qec_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm030_032_033_041_043_dynamics_and_heisenberg_duality"
    , nodes := [ "L1-GS001-GAUGE-L1", "L1-WDP-CH08-C01-REPLICA-L1"
               , "L1-QM002-O022A-PHI1-QUOTIENT", "L1-QM020-THM5-PHASE-AVERAGED-SHADOW"
               , "L1-QM020-C10-BRANCH-LOCALIZATION", "FQ-GAP-STONE-CONTINUOUS-TIME"
               , "FQ-GAP-REAL-EMBEDDING-CHOICE", "DS-QM030-GRADED-PATHSUM"
               , "DS-QM030-TRANSFER-OPERATOR-SHADOW", "DS-QM032-CONTINUUM-LIMIT-CONDITIONAL"
               , "DS-QM033-SCHRODINGER-DISCRETE-COCHAIN", "DS-QM041-HEISENBERG-PICTURE-FINITE"
               , "DS-QM043-OFFDIAG-GLOBAL-WEIGHT-IDENTITY"
               , "DS-QM080-081-TRACE-NORM-CONDITIONAL-SELECTION"
               , "DS-QM090-093-O022-REGISTRY-RELATIVE-MINIMALITY", "DS-QM093-SURVIVAL-THEOREM"
               , "DS-QM094-EVERETT-RELATIVE-STATE-CONTACT"
               , "DS-QM101-THRESHOLD-AS-CONDITIONAL-REPAIR-CERTIFICATE"
               , "DS-QM102-SYNDROME-CAPACITY-BOUND", "DS-QM206-BOUNDARY-SYNTHESIS"
               , "DS-QM207-211-FIVE-IMPORT-CASCADE" ] }
  , { name := "TRANCHE4_EDGEWISE_L1_U1_HOLONOMY_CHSH_CAYLEY"
    , codeWitness := "verify_tranche4_edgewise_l1_u1_holonomy_chsh_and_cayley_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm063_holonomy_coherent_intensity_and_gauge_invariance"
    , nodes := [ "L1-GS000-EDGEWISE-L1", "L1-U1-SELECTOR-OTHER-SEGMENT"
               , "DS-QM062-U1-SELECTOR-LAYERS", "DS-QM063-HOLONOMY-COHERENT-INTENSITY"
               , "DS-QM073-FINITE-CHSH-AND-PR-BOX", "DS-QM074-NO-SIGNALING-MARGINAL"
               , "FQ-ENTROPY-DICHOTOMY-BAKER", "DS-QM034-035-050-051-095-RESERVED-STUBS" ] }
  , { name := "TRANCHE5_FULL_DAG_177_NODE_COVERAGE"
    , codeWitness := "verify_tranche5_full_dag_177_node_coverage_witness"
    , proofAnchor := dagClosurePrefix ++ "l1_minkowski_sqrt_decoherence_and_scoped_custody_witness"
    , nodes := [ "PG-SIX-OPERATIONS", "PG-PRIMDIFF-AXIOMS", "L1-WDP-WITNESS-MASS"
               , "L1-CHAIN-D1D0-AXIOM", "L1-QM020-THM2B-MINKOWSKI", "L1-IMP-SQRT-FIELD"
               , "L1-IMP-HAAR-INDEPENDENT-PHASES", "FQ-POSITIVE-WEIGHTS-ADMITTED"
               , "FQ-DECLARED-QUANTUM-INTERFACE", "FQ-IMPL-F64-GATING"
               , "GP-IMPORT-CONTINUUM-HILBERT", "DS-QM033-064-074-083-QHELD-CONTINUUM"
               , "DS-QM043-DECOHERENCE-FUNCTIONAL-IMPORT", "FQ-GAP-CUSTODY-AND-RECEIPTS"
               , "FQ-GAP-CORPUS-REWRITE", "FQ-GAP-C500-ORIGINAL-TARGETS" ] }
  , { name := "TRANCHE6_CONDITIONAL_AND_OPEN_BOUNDARY_CERTIFICATES"
    , codeWitness := "verify_tranche6_conditional_and_open_boundary_certificates_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm206_207_211_non_full_non_faithful_descent_and_five_import_independence"
    , nodes := [ "DS-QM033-SCHRODINGER-DISCRETE-COCHAIN"
               , "DS-QM090-093-O022-REGISTRY-RELATIVE-MINIMALITY"
               , "DS-QM094-EVERETT-RELATIVE-STATE-CONTACT"
               , "DS-QM101-THRESHOLD-AS-CONDITIONAL-REPAIR-CERTIFICATE"
               , "DS-QM206-BOUNDARY-SYNTHESIS", "DS-QM207-211-FIVE-IMPORT-CASCADE"
               , "FQ-GAP-CUSTODY-AND-RECEIPTS", "FQ-GAP-CORPUS-REWRITE"
               , "FQ-GAP-C500-ORIGINAL-TARGETS" ] }
  , { name := "TRANCHE7_WDP_BRIDGE_O03_O05_SECTOR_ORBIT_AND_GLEASON_RIVAL"
    , codeWitness := "verify_tranche7_wdp_bridge_o03_o05_sector_orbit_and_gleason_rival_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_gleason_d3_orthogonal_frame_additivity_eliminates_quartic_rival"
    , nodes := [ "PG-WDP-GENESIS-BRIDGE-OBLIGATIONS", "L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED"
               , "L1-GS001-GAUGE-L1", "L1-WDP-CH08-C01-REPLICA-L1"
               , "FQ-GAP-BORN-UNIQUENESS-GLEASON" ] }
  , { name := "TRANCHE8_TENSOR_STONE_CONTINUUM_EMBEDDING_AND_LEFTOVER_MNC"
    , codeWitness := "verify_tranche8_tensor_stone_continuum_embedding_and_leftover_mnc_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_gap_tensor_uniqueness_min_vs_max_tensor_and_covariance"
    , nodes := [ "FQ-GAP-TENSOR-UNIQUENESS", "FQ-GAP-STONE-CONTINUOUS-TIME"
               , "FQ-GAP-CONTINUUM-HILBERT-LIFT", "FQ-GAP-REAL-EMBEDDING-CHOICE"
               , "FQ-ENTROPY-DICHOTOMY-BAKER", "L1-QM122-LEFTOVER-MNC-NOT-RECOVERED" ] }
  , { name := "TRANCHE9_BLOCH_GAP_CAYLEY_U1_HADAMARD_COHERENCE_AND_DESTRUCTIVE_INTERFERENCE"
    , codeWitness := "verify_tranche9_bloch_gap_cayley_u1_hadamard_coherence_and_destructive_interference_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_u1_selector_split_real_zero_divisors_and_cayley_unit_circle"
    , nodes := [ "FQ-PRIM-TO-QM-SELECTION-OPEN", "FQ-GAP-U1-CIRCLE"
               , "L1-U1-SELECTOR-OTHER-SEGMENT", "DS-QM062-U1-SELECTOR-LAYERS"
               , "L1-QM020-C10-BRANCH-LOCALIZATION", "DS-QM072-QUBIT-SUPERPOSITION-OBSTRUCTED"
               , "DS-QM063-HOLONOMY-COHERENT-INTENSITY", "DS-QM032-CONTINUUM-LIMIT-CONDITIONAL"
               , "DS-QM034-035-050-051-095-RESERVED-STUBS" ] } ]

def qmBindingCatalogEntries : List CatalogEntry :=
  qmBindings.map (fun b =>
    { id := "qm_binding:" ++ b.name, name := b.name, kind := .qmBinding
      , evidence := "LANGUAGE_ANCHORS_DECLARED_NOT_REEXECUTED"
      , source := "omega_engine_pfp/fixtures/finite_qm_workflow/source_snapshot/b72fad2cb34e183ef0c58aba4f252424cd3c18c9/dag/derivation_dag_operads.binding.yaml"
      , arity := 2, inputs := ["Code", "Proof"], output := "Audit"
      , binding := fullCodeAnchor b : CatalogEntry })

/-! ## QM prompt families (arithmetic shadow declarations, not domain proofs) -/

structure QmPromptFamily where
  name : String
  node : String
  stage : QmStage
  source : String

def remainingSpecsSource : String :=
  "omega_engine_pfp/tests/demo_004/finite_qm_derivation_pfp/operad_mining/remaining_142_specs.py"

def minerSource : String :=
  "omega_engine_pfp/tests/demo_004/finite_qm_derivation_pfp/operad_mining/miner.py"

def qmPromptFamilySamples : List QmPromptFamily :=
  [ { name := "OP-AUTHORIZATION-TFQ-0327", node := "TFQ-0327", stage := .authorization
    , source := remainingSpecsSource }
  , { name := "OP-ENGINE_CUSTODY-TFQ-0200", node := "TFQ-0200", stage := .engineCustody
    , source := remainingSpecsSource }
  , { name := "OP-FINITE_QM_CORE-FQ-CABELLO-FRAME-POLYTOPE-146"
    , node := "FQ-CABELLO-FRAME-POLYTOPE-146", stage := .finiteQmCore
    , source := remainingSpecsSource }
  , { name := "OP-FINITE_QM_DYNAMICS-DS-QM030-GRADED-PATHSUM"
    , node := "DS-QM030-GRADED-PATHSUM", stage := .finiteQmDynamics
    , source := remainingSpecsSource }
  , { name := "OP-FINITE_QM_STRUCTURE-DS-QM073-BELL-THEOREM-OBSTRUCTED"
    , node := "DS-QM073-BELL-THEOREM-OBSTRUCTED", stage := .finiteQmStructure
    , source := remainingSpecsSource }
  , { name := "OP-GENESIS-PG-GEN-SUPPLY-ERASURE", node := "PG-GEN-SUPPLY-ERASURE"
    , stage := .genesis, source := remainingSpecsSource }
  , { name := "OP-L1_EMERGENCE-L1-GS000-EDGEWISE-L1", node := "L1-GS000-EDGEWISE-L1"
    , stage := .l1Emergence, source := remainingSpecsSource }
  , { name := "OP-L1_TO_L2-L1-QM121-LADDER-RUNGS-2-6", node := "L1-QM121-LADDER-RUNGS-2-6"
    , stage := .l1ToL2, source := remainingSpecsSource }
  , { name := "OP-MAJORANA-MAJ-TRICHOTOMY-EXHAUSTIVE", node := "MAJ-TRICHOTOMY-EXHAUSTIVE"
    , stage := .majorana, source := remainingSpecsSource }
  , { name := "OP-MUTUALLY_UNBIASED_BASES-MUB6-MAX-MUB-SIX-EQUALS-THREE"
    , node := "MUB6-MAX-MUB-SIX-EQUALS-THREE", stage := .mutuallyUnbiasedBases
    , source := remainingSpecsSource }
  , { name := "OP-PREGENESIS-PG-PRIMDIFF-AXIOMS", node := "PG-PRIMDIFF-AXIOMS"
    , stage := .pregenesis, source := remainingSpecsSource }
  , { name := "OP-WDP-PG-WDP-QUOTIENT-EXACT-SEQUENCE"
    , node := "PG-WDP-QUOTIENT-EXACT-SEQUENCE", stage := .wdp
    , source := remainingSpecsSource }
  , { name := "OP-FQ-C500-SCOPE-REDUCTION", node := "FQ-GAP-C500-ORIGINAL-TARGETS"
    , stage := .finiteQmCore, source := minerSource }
  , { name := "OP-GP-CONTINUUM-HILBERT-COMPLETION", node := "GP-IMPORT-CONTINUUM-HILBERT"
    , stage := .l1ToL2, source := minerSource }
  , { name := "OP-DS-BORN-LP-RIVAL-BOUNDARY", node := "DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY"
    , stage := .finiteQmStructure, source := minerSource } ]

def qmPromptFamilySampleEntries : List CatalogEntry :=
  qmPromptFamilySamples.map (fun p =>
    { id := "qm_prompt_family:" ++ p.name, name := p.name, kind := .qmPromptFamily
      , evidence := "ARITHMETIC_SHADOW_DECLARATION_NOT_DOMAIN_PROOF"
      , source := p.source : CatalogEntry })

/-! ## Skill operations (registry declaration; representative sample recorded) -/

def skillOperationSampleNames : List String :=
  [ "adversarial-receipt-audit", "auto-anti-pattern-lint", "auto-code-anti-pattern-hunter"
  , "auto-learn", "auto-obstruction-hunter", "auto-review-agents", "auto-review-skills"
  , "declared-vs-actual-gate", "glossa-claim-hygiene-linter", "governance-clean-arch"
  , "governance-exact-solvers", "governance-pipeline-attestation", "governance-wdp"
  , "lean4-axiom-audit", "meta-goo-proof-to-audit-verifier", "meta-operad-verifier"
  , "omega-prompt", "operad-quotient-verifier", "panep-math-and-physics-prof"
  , "session", "github", "ooutwire", "silent-failure-hunter"
  , "techne-code-lean4-anti-patterns", "techne-silent-failure-hunter"
  , "thanatos-nemesis", "woland", "woland-claim-audit" ]

def skillSampleEntries : List CatalogEntry :=
  skillOperationSampleNames.map (fun n =>
    { id := "skill_operation:" ++ n, name := n, kind := .skillOperation
      , evidence := "REGISTRY_DECLARATION"
      , source := "omega_engine_operads/skill_operad/json/operad_signature.json" : CatalogEntry })

def capabilityCatalogSource : String :=
  "omega_engine_operads/skill_operad/json/capability_catalog.v1.json"

/-! ## Assembled catalog -/

def catalogEntries : List CatalogEntry :=
  hostGuardEntries ++ hostOperationEntries ++ identityEntries ++ nativeTypeEntries
    ++ literatureEntries ++ qmBindingCatalogEntries ++ qmPromptFamilySampleEntries
    ++ runtimeEntries ++ skillSampleEntries ++ templateEntries

def nonLiteratureEntries : List CatalogEntry :=
  catalogEntries.filter (fun e => e.kind != EntryKind.literature)

/-! ## Coverage counts -/

def countHostGuard : Nat := 8
def countHostOperation : Nat := 15
def countIdentity : Nat := 10
def countLiterature : Nat := 65
def countNativeType : Nat := 12
def countQmBinding : Nat := 30
def countQmPromptFamily : Nat := 938
def countRuntimeOperation : Nat := 1
def countSkillOperation : Nat := 237
def countTemplateFamily : Nat := 2

def totalEntryCount : Nat :=
  countHostGuard + countHostOperation + countIdentity + countLiterature
    + countNativeType + countQmBinding + countQmPromptFamily + countRuntimeOperation
    + countSkillOperation + countTemplateFamily

def qmNodes : Nat := 938
def qmRoutes : Nat := 946

def coverageClaim : String :=
  "Complete projection of the enumerated input collections, not a global operad census"

def coverageAllPossibleOperads : Bool := false

def coverageScope : String :=
  "Listed registries, companion DAG/bindings, prompt manifests/templates/top-level monographs, selected native operad-related type declarations and bounded literature references"

theorem host_guard_list_count : hostGuardEntries.length = countHostGuard := by decide

theorem host_operation_list_count : hostOperationEntries.length = countHostOperation := by decide

theorem identity_list_count : identityEntries.length = countIdentity := by decide

theorem native_type_list_count : nativeTypeEntries.length = countNativeType := by decide

theorem literature_list_count : literatureEntries.length = countLiterature := by decide

theorem qm_binding_list_count : qmBindings.length = countQmBinding := by decide

theorem runtime_list_count : runtimeEntries.length = countRuntimeOperation := by decide

theorem template_list_count : templateEntries.length = countTemplateFamily := by decide

theorem catalog_counts_total : totalEntryCount = 1318 := by decide

theorem qm_nodes_declared : countQmPromptFamily = qmNodes := by decide

theorem qm_routes_exceed_nodes_by_eight : qmRoutes = qmNodes + 8 := by decide

theorem coverage_is_not_a_global_census : coverageAllPossibleOperads = false := rfl

/-! ## Claim hygiene -/

structure ClaimHygiene where
  supports : String
  doesNotSupport : String
  narrowestDefensibleClaim : String
  nextTest : String

def claimHygiene : ClaimHygiene :=
  { supports := "Traceable discovery inventory over named source collections."
  , doesNotSupport :=
      "Invocation licensing, theorem truth, prompt optimality or executed campaign results."
  , narrowestDefensibleClaim :=
      "These names and declarations occur in these pinned sources."
  , nextTest :=
      "Validate each selected signature against its semantic checker before use." }

/-- The narrowest defensible claim: every non-literature entry's source path
    is one of the pinned source collections. -/
def NamesOccurInPinnedSources : Prop :=
  ∀ e ∈ nonLiteratureEntries, ∃ s, s ∈ pinnedSources ∧ s.path = e.source

theorem names_occur_in_pinned_sources : NamesOccurInPinnedSources := by
  sorry

/-- Literature entries are references, never executable registry operations. -/
def LiteratureIsReferenceOnly : Prop :=
  ∀ e ∈ catalogEntries, e.kind = EntryKind.literature →
    e.evidence = "LITERATURE_REFERENCE_NOT_EXECUTABLE"

theorem literature_is_reference_only : LiteratureIsReferenceOnly := by
  sorry

/-- Identity operations are unary endomaps on their carrier type. -/
def IdentitiesAreUnaryEndomaps : Prop :=
  ∀ e ∈ identityEntries, e.arity = 1 ∧ e.inputs = [e.output]

theorem identities_are_unary_endomaps : IdentitiesAreUnaryEndomaps := by
  sorry

/-- QM prompt families are declared arithmetic shadows, not domain proofs. -/
def PromptFamiliesAreShadowDeclarations : Prop :=
  ∀ e ∈ qmPromptFamilySampleEntries, e.evidence = "ARITHMETIC_SHADOW_DECLARATION_NOT_DOMAIN_PROOF"

theorem prompt_families_are_shadow_declarations : PromptFamiliesAreShadowDeclarations := by
  sorry

/-- The recorded samples are a strict subset of the 938-entry prompt family registry. -/
def SamplesAreStrictSubsetOfRegistry : Prop :=
  qmPromptFamilySamples.length < countQmPromptFamily

theorem samples_are_strict_subset_of_registry : SamplesAreStrictSubsetOfRegistry := by
  decide

/-- QM bindings declare language anchors but do not re-execute them. -/
def BindingsAreDeclaredNotReexecuted : Prop :=
  ∀ e ∈ qmBindingCatalogEntries, e.evidence = "LANGUAGE_ANCHORS_DECLARED_NOT_REEXECUTED"

theorem bindings_are_declared_not_reexecuted : BindingsAreDeclaredNotReexecuted := by
  sorry

/-- The catalog claims only traceable discovery over the pinned sources;
    it supports neither invocation licensing nor theorem truth. -/
theorem narrowest_claim_does_not_support_licensing_or_truth :
    claimHygiene.narrowestDefensibleClaim =
      "These names and declarations occur in these pinned sources." ∧
    authorityEffect = AuthorityEffect.none := by
  constructor
  · rfl
  · rfl

end Omega.PFP.FiniteQMOperadCatalog
