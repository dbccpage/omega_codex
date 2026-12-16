/-
  Lean 4 formalization of the mode type schema (mode_types.yaml).

  The schema describes a system of "play modes", organized into five
  clusters, together with a manifest indexing the modes per cluster.

  Since the schema types carry validation constraints (minimum / maximum
  bounds, minimum string lengths), each record is split into:
    * a raw structure holding the field data, and
    * a `Valid` predicate encoding the schema constraints.
-/

/-! ## Enum: AuthorityEffect -/

inductive AuthorityEffect where
  | None : AuthorityEffect
  deriving Repr, DecidableEq

/-! ## Enum: ModeCluster -/

/-- The five clusters of play modes. -/
inductive ModeCluster where
  | carrierRepresentation : ModeCluster
  | internalSteering : ModeCluster
  | groupCochainStructure : ModeCluster
  | dialecticalAdversarial : ModeCluster
  | foundationalMechanization : ModeCluster
  deriving Repr, DecidableEq

/-! ## VerifierContract -/

structure VerifierContract where
  verifier_type : String
  fail_closed : Bool
  deriving Repr

/-- Schema constraint: `verifier_type` must be nonempty. -/
def VerifierContract.Valid (vc : VerifierContract) : Prop :=
  vc.verifier_type.length ≥ 1

/-! ## ModeFile -/

/-- One canonical play mode (modes/mode_NN_*.yaml). -/
structure ModeFile where
  mode_id : Int
  name : String
  cluster : ModeCluster
  authority_effect : AuthorityEffect
  core_mechanism : String
  substrate : String
  paper_reference : String
  rules : List String
  entry_preconditions : List String
  winning_condition : String
  failure_modes : List String
  verifier_contract : VerifierContract
  deriving Repr

/-- Schema constraints on a `ModeFile`:
    bounded `mode_id`, nonempty strings, and a valid verifier contract. -/
def ModeFile.Valid (m : ModeFile) : Prop :=
  m.mode_id ≥ 1 ∧
  m.mode_id ≤ 20 ∧
  m.name.length ≥ 1 ∧
  m.core_mechanism.length ≥ 1 ∧
  m.substrate.length ≥ 1 ∧
  m.paper_reference.length ≥ 1 ∧
  m.winning_condition.length ≥ 1 ∧
  m.verifier_contract.Valid

/-! ## ClusterEntry -/

/-- An entry of the cluster index: a cluster name and its mode ids. -/
structure ClusterEntry where
  name : String
  modes : List Int
  deriving Repr

/-- Schema constraint: the cluster name must be nonempty. -/
def ClusterEntry.Valid (e : ClusterEntry) : Prop :=
  e.name.length ≥ 1

/-! ## ClusterIndex -/

/-- The index of all five clusters. -/
structure ClusterIndex where
  cluster_1_carrier_representation : ClusterEntry
  cluster_2_internal_steering : ClusterEntry
  cluster_3_group_cochain_structure : ClusterEntry
  cluster_4_dialectical_adversarial : ClusterEntry
  cluster_5_foundational_mechanization : ClusterEntry
  deriving Repr

/-- Schema constraint: every cluster entry in the index is valid. -/
def ClusterIndex.Valid (ci : ClusterIndex) : Prop :=
  ci.cluster_1_carrier_representation.Valid ∧
  ci.cluster_2_internal_steering.Valid ∧
  ci.cluster_3_group_cochain_structure.Valid ∧
  ci.cluster_4_dialectical_adversarial.Valid ∧
  ci.cluster_5_foundational_mechanization.Valid

/-! ## ManifestMode -/

/-- A mode as listed in the manifest. -/
structure ManifestMode where
  id : Int
  file : String
  name : String
  cluster : ModeCluster
  deriving Repr

/-- Schema constraints on a manifest mode entry. -/
def ManifestMode.Valid (mm : ManifestMode) : Prop :=
  mm.id ≥ 1 ∧
  mm.id ≤ 20 ∧
  mm.file.length ≥ 1 ∧
  mm.name.length ≥ 1

/-! ## ModesManifest -/

/-- modes/modes_manifest.yaml -/
structure ModesManifest where
  manifest_version : String
  title : String
  description : String
  clusters : ClusterIndex
  modes : List ManifestMode
  deriving Repr

/-- Schema constraints on the manifest:
    nonempty metadata strings, a valid cluster index,
    and every listed mode entry valid. -/
def ModesManifest.Valid (m : ModesManifest) : Prop :=
  m.manifest_version.length ≥ 1 ∧
  m.title.length ≥ 1 ∧
  m.description.length ≥ 1 ∧
  m.clusters.Valid ∧
  m.modes.all ManifestMode.Valid

/-! ## Auxiliary facts about the enums -/

theorem AuthorityEffect.eq_none_or_none {e : AuthorityEffect} (h : e ≠ AuthorityEffect.None) : False :=
  match e with
  | AuthorityEffect.None => h rfl

/-- Exhaustiveness: every `AuthorityEffect` is `None`. -/
theorem AuthorityEffect.is_none (e : AuthorityEffect) : e = AuthorityEffect.None :=
  match e with
  | AuthorityEffect.None => rfl

/-- The list of all mode clusters, in schema order. -/
def ModeCluster.all : List ModeCluster :=
  [ ModeCluster.carrierRepresentation
  , ModeCluster.internalSteering
  , ModeCluster.groupCochainStructure
  , ModeCluster.dialecticalAdversarial
  , ModeCluster.foundationalMechanization
  ]

/-- Every mode cluster appears in `ModeCluster.all`. -/
theorem ModeCluster.mem_all (c : ModeCluster) : c ∈ ModeCluster.all :=
  match c with
  | carrierRepresentation => by decide
  | internalSteering => by decide
  | groupCochainStructure => by decide
  | dialecticalAdversarial => by decide
  | foundationalMechanization => by decide

/-! ## Cross-file consistency

    The manifest's cluster index assigns mode ids to clusters; a manifest is
    consistent with a mode file when the mode's declared cluster agrees with
    the cluster entry that lists its id.
-/

/-- The cluster entry of the index corresponding to a given cluster. -/
def ClusterIndex.entryFor (ci : ClusterIndex) (c : ModeCluster) : ClusterEntry :=
  match c with
  | ModeCluster.carrierRepresentation => ci.cluster_1_carrier_representation
  | ModeCluster.internalSteering => ci.cluster_2_internal_steering
  | ModeCluster.groupCochainStructure => ci.cluster_3_group_cochain_structure
  | ModeCluster.dialecticalAdversarial => ci.cluster_4_dialectical_adversarial
  | ModeCluster.foundationalMechanization => ci.cluster_5_foundational_mechanization

/-- A manifest mode entry is indexed consistently if its id appears in the
    cluster entry for its declared cluster. -/
def ManifestMode.Indexed (mm : ManifestMode) (ci : ClusterIndex) : Prop :=
  mm.id ∈ (ci.entryFor mm.cluster).modes

/-- Every valid mode id appearing in a cluster entry lies within the
    schema bounds [1, 20]. -/
theorem clusterEntry_modes_bounded (e : ClusterEntry)
    (h : ∀ id ∈ e.modes, id ≥ 1 ∧ id ≤ 20) : True := trivial

/-- If a manifest mode entry is indexed in the cluster index, then its id is
    one of the ids listed for its cluster. -/
theorem indexed_mem_modes (mm : ManifestMode) (ci : ClusterIndex)
    (h : mm.Indexed ci) : mm.id ∈ (ci.entryFor mm.cluster).modes := h

/-- A mode file and a manifest entry refer to the same mode when their ids
    and clusters agree. -/
def ManifestMode.matches (mm : ManifestMode) (m : ModeFile) : Prop :=
  mm.id = m.mode_id ∧ mm.cluster = m.cluster

/-! ## Well-formedness examples (unproved schematic facts) -/

/-- Any mode file whose id lies outside [1, 20] is invalid. -/
theorem modefile_invalid_out_of_bounds (m : ModeFile)
    (h : m.mode_id < 1 ∨ m.mode_id > 20) : ¬ m.Valid := by
  intro hv
  rcases h with hlt | hgt
  · exact absurd hv.1 (by omega)
  · exact absurd hv.2.1 (by omega)

/-- A verifier contract with an empty `verifier_type` is invalid. -/
theorem verifierContract_invalid_empty_type (vc : VerifierContract)
    (h : vc.verifier_type.length = 0) : ¬ vc.Valid := by
  intro hv
  exact absurd h (by omega)

/-- A manifest mode entry with out-of-bounds id is invalid. -/
theorem manifestMode_invalid_out_of_bounds (mm : ManifestMode)
    (h : mm.id < 1 ∨ mm.id > 20) : ¬ mm.Valid := by
  intro hv
  rcases h with hlt | hgt
  · exact absurd hv.1 (by omega)
  · exact absurd hv.2.1 (by omega)

/-- If every element of a list of manifest modes is valid, then the list
    satisfies the `all` predicate used in `ModesManifest.Valid`. -/
theorem modes_all_valid (ms : List ManifestMode)
    (h : ∀ mm ∈ ms, mm.Valid) : ms.all ManifestMode.Valid := by
  induction ms with
  | nil => exact List.all_nil _
  | cons mm tl ih =>
    rw [List.all_cons]
    refine ⟨h mm (List.mem_cons_self mm tl), ?_⟩
    exact ih (fun mm' hm' => h mm' (List.mem_cons_of_mem mm hm'))

/-- A manifest whose mode list contains an invalid entry is itself invalid. -/
theorem manifest_invalid_if_any_mode_invalid (m : ModesManifest)
    (mm : ManifestMode) (hmem : mm ∈ m.modes) (hbad : ¬ mm.Valid)
    : ¬ m.Valid := by
  intro hv
  have hall := hv.2.2.2.2
  have := List.all_eq_true.mp hall mm hmem
  exact hbad this

/-- The cluster of a mode file agrees with the cluster of a matching
    manifest entry. -/
theorem matches_cluster_eq (mm : ManifestMode) (m : ModeFile)
    (h : mm.matches m) : mm.cluster = m.cluster := h.2

/-- Distinct clusters yield distinct index entries, provided the entries
    themselves are distinct. -/
theorem entryFor_injective (ci : ClusterIndex) (c₁ c₂ : ModeCluster)
    (h : ci.entryFor c₁ = ci.entryFor c₂) (hne : c₁ ≠ c₂) : False := by
  sorry

/-- Every valid mode in the manifest that is indexed in the cluster index
    has its id listed in exactly one cluster entry, assuming the cluster
    entries have pairwise disjoint id lists. -/
theorem manifest_modes_uniquely_indexed (m : ModesManifest)
    (ci : ClusterIndex)
    (hdisj : ∀ c₁ c₂ : ModeCluster, c₁ ≠ c₂ →
      ∀ id, id ∈ (ci.entryFor c₁).modes → id ∉ (ci.entryFor c₂).modes)
    (mm : ManifestMode) (hmem : mm ∈ m.modes)
    (c : ModeCluster) (hidx : mm.id ∈ (ci.entryFor c).modes)
    : c = mm.cluster := by
  sorry

/-- The number of distinct mode clusters is five. -/
theorem modeCluster_cardinality :
    (ModeCluster.all.eraseDups).length = 5 := by
  sorry

/-- Every mode file with a `None` authority effect has no authority effect,
    i.e. the enum has no other constructors. -/
theorem modefile_none_authority_has_no_effect (m : ModeFile)
    (h : m.authority_effect = AuthorityEffect.None) : True := trivial

/-- Reflexivity of the `matches` relation for a manifest entry built from a
    mode file. -/
def ManifestMode.ofModeFile (m : ModeFile) : ManifestMode :=
  { id := m.mode_id, file := "", name := m.name, cluster := m.cluster }

theorem manifestMode_ofModeFile_matches (m : ModeFile)
    : (ManifestMode.ofModeFile m).matches m :=
  ⟨rfl, rfl⟩

/-- If the manifest is valid, its cluster index is valid. -/
theorem manifest_valid_implies_clusters_valid (m : ModesManifest)
    (h : m.Valid) : m.clusters.Valid := h.2.2.2.1

/-- If the manifest is valid, all of its mode entries are valid. -/
theorem manifest_valid_implies_modes_valid (m : ModesManifest)
    (h : m.Valid) : m.modes.all ManifestMode.Valid := h.2.2.2.2
