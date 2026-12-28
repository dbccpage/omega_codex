import Aleph.«0.2.5.0.14.RosterPreparation»
import Aleph.«0.2.5.0.5.EncounterAlignment»
import Aleph.«1.2.0.0.39.ReaderCorpusReuse»
import Aleph.«1.2.0.0.74.EncounterVocabulary»
import Aleph.«0.2.5.0.7.FixedCueResponse»

/-!
# Aleph.«0.2.5.0.3.ContextProgram»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/ContextProgram.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# U1 Genesis

Start with a supplied regime and a passage instrument. Read its compiled
contexts at one registered position. The final two results change the
question from identifying that position to identifying who answered here.
-/
namespace OmegaCodex.Genesis.Genesis

open Derivation PrimitivePassage DiffInterface
open OmegaCodex.Genesis.GenesisReadings OmegaCodex.Genesis.GenesisPassage
open OmegaCodex.Genesis.GenesisRealization OmegaCodex.Cosmos.EncounterPerformance

/-- The instrument returned by the archive's event interpreter, read at a
position registered by the regime. The initial physical interpretation is supplied. -/
def compiledView (r : Regime) (s : PState) : Fin r.data → Option (List Bool) :=
  positionView (replayP (columnEvents (contextColumns r)) s)

theorem compiled_same_iff (r : Regime) {s : PState} (terms : Prepared r.data s)
    (empty : s.obs = some []) (i j : Fin r.data) :
    compiledView r s i = compiledView r s j ↔ collapsed r i.val j.val := by
  obtain ⟨cols, obs, kernel⟩ := realize_regime r terms empty
  simp only [compiledView, positionView, obs, Option.map_some, Option.some.injEq]
  exact (zero_iff_reading cols i j).symm.trans (kernel i j)

/-- A party with the returned instrument can warrant exactly the claims that
hold throughout this position's original class. -/
theorem compiled_warrant_iff (r : Regime) {s : PState} (terms : Prepared r.data s)
    (empty : s.obs = some []) (claim : Fin r.data → Prop) (here : Fin r.data) :
    WarrantsAt (compiledView r s) claim here ↔
      ∀ k : Fin r.data, collapsed r k.val here.val → claim k := by
  rw [warrantsAt_iff]
  constructor
  · intro sound k same
    exact sound k ((compiled_same_iff r terms empty k here).mpr same)
  · intro sound k same
    exact sound k ((compiled_same_iff r terms empty k here).mp same)

/-- One event list, starting from the archive's empty stores. Roster creation,
all directed demands, the empty observer, and funding are supplied instructions. -/
def program (r : Regime) : List PEvent :=
  GenesisRoster.prepareEvents r.data ++ columnEvents (contextColumns r)

theorem from_genesis (r : Regime) :
    ∃ cols, (replayP (program r) genesisP).obs = some cols ∧
      ∀ i j : Fin r.data, (zeroP cols i j = true ↔ collapsed r i.val j.val) := by
  obtain ⟨ready, empty⟩ := GenesisRoster.prepare_from_genesis r.data
  simpa only [program, replay_append] using realize_regime r ready empty

/-- Equality of the actual readings after replay is the original contextual relation. -/
theorem same_from_genesis (r : Regime) (i j : Fin r.data) :
    positionView (replayP (program r) genesisP) i = positionView (replayP (program r) genesisP) j ↔
      collapsed r i.val j.val := by
  obtain ⟨ready, empty⟩ := GenesisRoster.prepare_from_genesis r.data
  simpa only [program, replay_append, compiledView] using compiled_same_iff r ready empty i j

theorem warrant_from_genesis (r : Regime) (claim : Fin r.data → Prop) (here : Fin r.data) :
    WarrantsAt (positionView (replayP (program r) genesisP)) claim here ↔
      ∀ k : Fin r.data, collapsed r k.val here.val → claim k := by
  obtain ⟨ready, empty⟩ := GenesisRoster.prepare_from_genesis r.data
  simpa only [program, replay_append, compiledView] using compiled_warrant_iff r ready empty claim here

/-- One fixed Boolean question about the original datum has a unique reader
on the compiled quotient. The same reader works for every claim and history. -/
theorem compiled_fixed_reader (r : Regime) {s : PState} (terms : Prepared r.data s)
    (empty : s.obs = some []) (bit : Fin r.data → Bool)
    (constant : ∀ i j : Fin r.data, collapsed r i.val j.val → bit i = bit j) :
    let O := kernelObs (compiledView r s)
    ∃ reader : ObsQuotient O → Bool,
      (∀ i, reader (ObsQuotient.mk O i) = bit i) ∧
      (∀ other : ObsQuotient O → Bool,
        (∀ i, other (ObsQuotient.mk O i) = bit i) → other = reader) ∧
      (∀ (claim : Fin r.data → Prop) (here : Fin r.data),
        ReaderWarrantsAt id (fun i => bit i = true) claim here ↔
        ReaderWarrantsAt (ObsQuotient.mk O) (fun q => reader q = true) claim here) :=
  OmegaCodex.Cosmos.ReaderCorpusReuse.quotient_reader _ bit fun i j same =>
    constant i j ((compiled_same_iff r terms empty i j).mp same)

/-- Each speaker has its own view, encounter index and act. Across the
histories indistinguishable to either speaker, the matched pair and both
acts must survive. Each act predicate specifies what performance is at issue. -/
theorem reciprocal_iff {H L R V W : Type} (left : H → V) (right : H → W)
    (leftIndex : H → L) (rightIndex : H → R) (pairing : L → R → Prop)
    (leftAct rightAct : H → Prop) (here : H) :
    let aligned := fun k => Eschaton.Encounter.RecognizedAt pairing (leftIndex k) (rightIndex k)
    (OmegaCodex.Cosmos.PrimitiveVocabulary.Witness left leftAct (fun k => aligned k ∧ rightAct k) here ∧
     OmegaCodex.Cosmos.PrimitiveVocabulary.Witness right rightAct (fun k => aligned k ∧ leftAct k) here) ↔
    ∀ k, left k = left here ∨ right k = right here → aligned k ∧ leftAct k ∧ rightAct k := by
  dsimp only
  rw [OmegaCodex.Cosmos.PrimitiveVocabulary.witness_iff,
      OmegaCodex.Cosmos.PrimitiveVocabulary.witness_iff]
  constructor
  · rintro ⟨l, r⟩ k (same | same)
    · obtain ⟨mine, aligned, yours⟩ := l k same
      exact ⟨aligned, mine, yours⟩
    · obtain ⟨mine, aligned, yours⟩ := r k same
      exact ⟨aligned, yours, mine⟩
  · intro both
    constructor
    · intro k same
      obtain ⟨aligned, mine, yours⟩ := both k (Or.inl same)
      exact ⟨mine, aligned, yours⟩
    · intro k same
      obtain ⟨aligned, yours, mine⟩ := both k (Or.inr same)
      exact ⟨mine, aligned, yours⟩

/-- Each person receives their own compiled reading on a position supplied for this
history. Even different rosters and rules can be used. Either person's contextual
collapse must preserve recognition and both performances at the selected encounter. -/
theorem reciprocal_from_genesis_iff {H L R : Type} (l r : Regime)
    (leftPos : H → Fin l.data) (rightPos : H → Fin r.data)
    (leftIndex : H → L) (rightIndex : H → R) (pairing : L → R → Prop)
    (leftAct rightAct : H → Prop) (here : H) :
    let left := fun k => positionView (replayP (program l) genesisP) (leftPos k)
    let right := fun k => positionView (replayP (program r) genesisP) (rightPos k)
    let aligned := fun k => Eschaton.Encounter.RecognizedAt pairing (leftIndex k) (rightIndex k)
    (OmegaCodex.Cosmos.PrimitiveVocabulary.Witness left leftAct (fun k => aligned k ∧ rightAct k) here ∧
     OmegaCodex.Cosmos.PrimitiveVocabulary.Witness right rightAct (fun k => aligned k ∧ leftAct k) here) ↔
    ∀ k, collapsed l (leftPos k).val (leftPos here).val ∨ collapsed r (rightPos k).val (rightPos here).val →
      aligned k ∧ leftAct k ∧ rightAct k := by
  apply (reciprocal_iff _ _ leftIndex rightIndex pairing leftAct rightAct here).trans
  simp only [same_from_genesis]

open OmegaCodex.Genesis.LocalContactWarrant OmegaCodex.Genesis.FixedCueResponse

/-- Even giving the recorder both complete grip records, every deterministic
event encoding, passage replay and readout preserves the live/servo collision. -/
theorem replay_cannot_identify_sender {V : Type} (receiver tester : Port) (cue slot : Bool)
    (encode : (Grip Bool × Grip Bool) × (Grip Bool × Grip Bool) → List PEvent)
    (read : PState → V) :
    ¬ WarrantsAt (fun run => read (replayP (encode (pool tester cue run)) genesisP))
      (fun run => driverAtPeer receiver (inSlot run slot) = .person) (genuine cue) :=
  (source_limits receiver tester cue slot (fun record => read (replayP (encode record) genesisP))).2

namespace Example

/-- Two occurrence labels and both directed formal demands, delivered by events. -/
def setup : List PEvent := [.admitOcc 7, .admitOcc 11,
  .assertWit 0 1, .admitWit 0 1, .protect 0 1,
  .assertWit 1 0, .admitWit 1 0, .protect 1 0, .declareObs]

theorem preparedTwo : Prepared 2 (replayP setup genesisP) where
  roster := rfl
  live := rfl
  license := rfl
  pairs := by decide

/-- A unary context accepts datum 0. Its column distinguishes the two positions. -/
def unary : Regime := ⟨2, [1], [(0, [0])], [], []⟩

theorem unary_run :
    unary.wf ∧ contextColumns unary = [[0]] ∧
    (separatingContext unary (0 : Fin 2) (1 : Fin 2)).isSome = true ∧
    compiledView unary (replayP setup genesisP) (0 : Fin 2) = some [true] ∧
    compiledView unary (replayP setup genesisP) (1 : Fin 2) = some [false] := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp [unary, Regime.wf]

/-- Both people have accurate own-contact readings. Pooling resolves both
contacts at live; individually Left also sees Left-only and Right sees Right-only. -/
theorem pool_only :
    WarrantsAt (fun c : Contacts => (ownContact .left c, ownContact .right c)) bothClosed live ∧
    ¬ WarrantsAt (ownContact .left) bothClosed live ∧
    ¬ WarrantsAt (ownContact .right) bothClosed live := by
  refine ⟨(warrantsAt_iff _ _ _).mpr (fun _ h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩), ?_, ?_⟩
  · intro yes
    exact Bool.noConfusion (((warrantsAt_iff _ _ _).mp yes (alone .left) rfl).2)
  · intro yes
    exact Bool.noConfusion (((warrantsAt_iff _ _ _).mp yes (alone .right) rfl).1)

end Example
end OmegaCodex.Genesis.Genesis
