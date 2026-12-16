def schemaVersion : String := "omega.symbol-game.packet-envelope.v2"

inductive FramingMode where
  | strict
  | extraction

inductive AuthorityEffect where
  | none

inductive CanonicalNode where
  | null
  | bool (b : Bool)
  | int (canonical : String)
  | string (value : String)
  | floatHex (canonical : String)
  | fraction (numerator : String) (denominator : String)
  | bytes (hex : String)
  | enum (enumType enumName payloadName : String) (value : CanonicalNode)
  | field (name : String) (value : CanonicalNode)
  | entry (key : String) (value : CanonicalNode)
  | dataclass (className moduleName : String) (fields : List CanonicalNode)
  | mapping (entries : List CanonicalNode)
  | list (items : List CanonicalNode)
  | tuple (items : List CanonicalNode)
  | set (items : List CanonicalNode)
  | frozenset (items : List CanonicalNode)

def IsNonEmpty (s : String) : Prop :=
  s ≠ ""

def IsHexDigit (c : Char) : Prop :=
  c = '0' ∨ c = '1' ∨ c = '2' ∨ c = '3' ∨
  c = '4' ∨ c = '5' ∨ c = '6' ∨ c = '7' ∨
  c = '8' ∨ c = '9' ∨ c = 'a' ∨ c = 'b' ∨
  c = 'c' ∨ c = 'd' ∨ c = 'e' ∨ c = 'f'

def IsDecimalDigit (c : Char) : Prop :=
  c = '0' ∨ c = '1' ∨ c = '2' ∨ c = '3' ∨ c = '4' ∨
  c = '5' ∨ c = '6' ∨ c = '7' ∨ c = '8' ∨ c = '9'

def IsHex64 (s : String) : Prop :=
  s.length = 64 ∧ ∀ c, c ∈ s.toList → IsHexDigit c

def IsCanonicalIntString (s : String) : Prop :=
  s = "0" ∨
    (s ≠ "" ∧ s ≠ "-" ∧ ∀ c, c ∈ s.toList → (IsDecimalDigit c ∨ c = '-'))

def IsCanonicalPositiveIntString (s : String) : Prop :=
  s ≠ "" ∧ s ≠ "0" ∧ ∀ c, c ∈ s.toList → IsDecimalDigit c

def IsCanonicalFloatHexString (s : String) : Prop :=
  s ≠ ""

def IsCanonicalBytesHexString (s : String) : Prop :=
  s.length % 2 = 0 ∧ ∀ c, c ∈ s.toList → IsHexDigit c

inductive NodeWellFormed : CanonicalNode → Prop where
  | null :
      NodeWellFormed CanonicalNode.null
  | bool (b : Bool) :
      NodeWellFormed (CanonicalNode.bool b)
  | int {s : String} :
      IsCanonicalIntString s →
      NodeWellFormed (CanonicalNode.int s)
  | string (s : String) :
      NodeWellFormed (CanonicalNode.string s)
  | floatHex {s : String} :
      IsCanonicalFloatHexString s →
      NodeWellFormed (CanonicalNode.floatHex s)
  | fraction {numerator denominator : String} :
      IsCanonicalIntString numerator →
      IsCanonicalPositiveIntString denominator →
      NodeWellFormed (CanonicalNode.fraction numerator denominator)
  | bytes {hex : String} :
      IsCanonicalBytesHexString hex →
      NodeWellFormed (CanonicalNode.bytes hex)
  | enum {enumType enumName payloadName : String} {value : CanonicalNode} :
      IsNonEmpty enumType →
      IsNonEmpty enumName →
      IsNonEmpty payloadName →
      NodeWellFormed value →
      NodeWellFormed (CanonicalNode.enum enumType enumName payloadName value)
  | field {name : String} {value : CanonicalNode} :
      IsNonEmpty name →
      NodeWellFormed value →
      NodeWellFormed (CanonicalNode.field name value)
  | entry {key : String} {value : CanonicalNode} :
      NodeWellFormed value →
      NodeWellFormed (CanonicalNode.entry key value)
  | dataclass {className moduleName : String} {fields : List CanonicalNode} :
      IsNonEmpty className →
      IsNonEmpty moduleName →
      (∀ field, field ∈ fields → NodeWellFormed field) →
      List.Nodup fields →
      NodeWellFormed (CanonicalNode.dataclass className moduleName fields)
  | mapping {entries : List CanonicalNode} :
      (∀ entry, entry ∈ entries → NodeWellFormed entry) →
      List.Nodup entries →
      NodeWellFormed (CanonicalNode.mapping entries)
  | list {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      NodeWellFormed (CanonicalNode.list items)
  | tuple {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      NodeWellFormed (CanonicalNode.tuple items)
  | set {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      List.Nodup items →
      NodeWellFormed (CanonicalNode.set items)
  | frozenset {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      List.Nodup items →
      NodeWellFormed (CanonicalNode.frozenset items)

def CanonicalStringNode (_ : String) : Prop :=
  True

def CanonicalNonEmptyStringNode (s : String) : Prop :=
  IsNonEmpty s

def CanonicalIntegerNode (s : String) : Prop :=
  IsCanonicalIntString s

def CanonicalPositiveIntegerNode (s : String) : Prop :=
  IsCanonicalPositiveIntString s

def CanonicalFloatHexNode (s : String) : Prop :=
  IsCanonicalFloatHexString s

def CanonicalBytesHexNode (s : String) : Prop :=
  IsCanonicalBytesHexString s

def CanonicalFieldNode (name : String) (value : CanonicalNode) : Prop :=
  IsNonEmpty name ∧ NodeWellFormed value

def CanonicalEntryNode (_key : String) (value : CanonicalNode) : Prop :=
  NodeWellFormed value

structure PacketEnvelopeV2 where
  schema_version : String
  packet_id : String
  packet_kind : String
  framing_mode : FramingMode
  task_id : String
  packet_family : String
  carrier_id : String
  initial_state_hash : String
  payload : CanonicalNode
  constraints : List String
  protected_boundaries : List String
  terminal_target : String
  evidence_ceiling : String
  oracle_policy : String
  allowed_transforms : List String
  step_budget : Nat
  parent_event_id : Option String := Option.none
  source_digest : Option String := Option.none
  authority_effect : AuthorityEffect := AuthorityEffect.none

def ValidOptionalHex64 : Option String → Prop
  | Option.none => True
  | Option.some s => IsHex64 s

def PacketEnvelopeV2.WellFormed (e : PacketEnvelopeV2) : Prop :=
  e.schema_version = schemaVersion ∧
  IsHex64 e.packet_id ∧
  IsNonEmpty e.packet_kind ∧
  IsNonEmpty e.task_id ∧
  IsNonEmpty e.packet_family ∧
  IsNonEmpty e.carrier_id ∧
  IsHex64 e.initial_state_hash ∧
  NodeWellFormed e.payload ∧
  IsNonEmpty e.terminal_target ∧
  IsNonEmpty e.evidence_ceiling ∧
  IsNonEmpty e.oracle_policy ∧
  1 ≤ e.step_budget ∧
  ValidOptionalHex64 e.parent_event_id ∧
  ValidOptionalHex64 e.source_digest ∧
  e.authority_effect = AuthorityEffect.none

theorem authority_effect_unique (a : AuthorityEffect) :
    a = AuthorityEffect.none := by
  cases a
  rfl

theorem framing_mode_cases (m : FramingMode) :
    m = FramingMode.strict ∨ m = FramingMode.extraction := by
  cases m
  · left
    rfl
  · right
    rfl

theorem wellFormed_framing_mode_cases (e : PacketEnvelopeV2)
    (_h : e.WellFormed) :
    e.framing_mode = FramingMode.strict ∨
      e.framing_mode = FramingMode.extraction :=
  framing_mode_cases e.framing_mode

theorem wellFormed_schema_version (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    e.schema_version = schemaVersion := by
  sorry

theorem wellFormed_packet_id (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    IsHex64 e.packet_id := by
  sorry

theorem wellFormed_initial_state_hash (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    IsHex64 e.initial_state_hash := by
  sorry

theorem wellFormed_payload (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    NodeWellFormed e.payload := by
  sorry

theorem wellFormed_required_strings_nonempty (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    IsNonEmpty e.packet_kind ∧
    IsNonEmpty e.task_id ∧
    IsNonEmpty e.packet_family ∧
    IsNonEmpty e.carrier_id ∧
    IsNonEmpty e.terminal_target ∧
    IsNonEmpty e.evidence_ceiling ∧
    IsNonEmpty e.oracle_policy := by
  sorry

theorem wellFormed_step_budget_positive (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    1 ≤ e.step_budget := by
  sorry

theorem wellFormed_parent_event_id (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    ValidOptionalHex64 e.parent_event_id := by
  sorry

theorem wellFormed_source_digest (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    ValidOptionalHex64 e.source_digest := by
  sorry

theorem wellFormed_parent_event_id_hex64 (e : PacketEnvelopeV2)
    (h : e.WellFormed) {s : String}
    (hs : e.parent_event_id = Option.some s) :
    IsHex64 s := by
  sorry

theorem wellFormed_source_digest_hex64 (e : PacketEnvelopeV2)
    (h : e.WellFormed) {s : String}
    (hs : e.source_digest = Option.some s) :
    IsHex64 s := by
  sorry

theorem wellFormed_authority_effect_none (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    e.authority_effect = AuthorityEffect.none := by
  sorry

theorem nodeWellFormed_field_name_nonempty {name : String}
    {value : CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.field name value)) :
    IsNonEmpty name := by
  cases h with
  | field hn _hv => exact hn

theorem nodeWellFormed_dataclass_fields {className moduleName : String}
    {fields : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.dataclass className moduleName fields)) :
    ∀ field, field ∈ fields → NodeWellFormed field := by
  cases h with
  | dataclass _hc _hm hf _hu => exact hf

theorem nodeWellFormed_mapping_entries {entries : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.mapping entries)) :
    ∀ entry, entry ∈ entries → NodeWellFormed entry := by
  cases h with
  | mapping he _hu => exact he

theorem nodeWellFormed_list_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.list items)) :
    ∀ item, item ∈ items → NodeWellFormed item := by
  cases h with
  | list hi => exact hi

theorem nodeWellFormed_tuple_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.tuple items)) :
    ∀ item, item ∈ items → NodeWellFormed item := by
  cases h with
  | tuple hi => exact hi

theorem nodeWellFormed_set_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.set items)) :
    (∀ item, item ∈ items → NodeWellFormed item) ∧ List.Nodup items := by
  cases h with
  | set hi hu => exact ⟨hi, hu⟩

theorem nodeWellFormed_frozenset_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.frozenset items)) :
    (∀ item, item ∈ items → NodeWellFormed item) ∧ List.Nodup items := by
  cases h with
  | frozenset hi hu => exact ⟨hi, hu⟩
