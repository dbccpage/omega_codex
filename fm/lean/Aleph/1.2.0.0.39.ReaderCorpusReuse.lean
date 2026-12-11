import Aleph.«1.2.0.0.26.FixedReader»
import Aleph.«1.2.0.0.8.ObsDescent»
import Aleph.«1.2.0.0.7.BinaryCoordinates»

/-!
# Aleph.«1.2.0.0.39.ReaderCorpusReuse»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/ReaderCorpusReuse.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.39.ReaderCorpusReuse` is a filing address.
-/


/-!
This replay imports the pinned Genesis and external sources listed in the
first joint checkpoint. Each theorem starts after the party supplies a view
and a rule for accepting it.
-/

set_option autoImplicit false

namespace OmegaCodex.Cosmos.ReaderCorpusReuse

open OmegaCodex.Cosmos.EncounterPerformance
open OAI.BinPackingGames.Integration.BinaryCoordinates
open DiffInterface

universe u v w

/-- Packing the bits of a view preserves even a reader that uses every bit. -/
theorem packed_reader_iff {H : Type u} {n : Nat} (view : H → Coordinates n)
    (read : Coordinates n → Prop) (claim : H → Prop) (here : H) :
    ReaderWarrantsAt view read claim here ↔
      ReaderWarrantsAt (pack ∘ view) (read ∘ unpack) claim here := by
  apply readerWarrantsAt_congr
  intro k
  change read (view k) ↔ read (unpack (pack (view k)))
  rw [unpack_pack]

/-- A Boolean verdict constant on the observer's zero-classes has a unique
quotient readout. It preserves the reader's warrant for every claim and history. -/
theorem quotient_reader {X R : Type} (O : DiffObs X R) (bit : X → Bool)
    (respects : ObsDescent.ClassConstant O bit) :
    ∃ reader : ObsQuotient O → Bool,
      (∀ x, reader (ObsQuotient.mk O x) = bit x) ∧
      (∀ other : ObsQuotient O → Bool,
        (∀ x, other (ObsQuotient.mk O x) = bit x) → other = reader) ∧
      (∀ (claim : X → Prop) (here : X),
        ReaderWarrantsAt id (fun x => bit x = true) claim here ↔
          ReaderWarrantsAt (ObsQuotient.mk O) (fun q => reader q = true) claim here) := by
  obtain ⟨reader, computes⟩ := (ObsDescent.descend_exists_iff O bit).mpr respects
  refine ⟨reader, computes, ?_, ?_⟩
  · intro other agrees
    exact ObsDescent.descend_unique O bit other reader agrees computes
  · intro claim here
    apply readerWarrantsAt_congr
    intro k
    change bit k = true ↔ reader (ObsQuotient.mk O k) = true
    rw [computes]

/-- For arbitrary report types, agreement on acceptance is exactly what
preserves every pointed warrant. Testing the always-true claim recovers each
reader's acceptance at a specified history. -/
theorem all_warrants_iff_readers_agree {H : Type u} {V : Type v} {W : Type w}
    (view : H → V) (read : V → Prop) (report : H → W) (readReport : W → Prop) :
    (∀ (claim : H → Prop) (here : H),
      ReaderWarrantsAt view read claim here ↔ ReaderWarrantsAt report readReport claim here) ↔
      ∀ k, read (view k) ↔ readReport (report k) := by
  constructor
  · intro same k
    have atTrue := same (fun _ => True) k
    exact ⟨fun h => (atTrue.mp ⟨h, fun _ _ => True.intro⟩).1,
      fun h => (atTrue.mpr ⟨h, fun _ _ => True.intro⟩).1⟩
  · intro agree claim here
    exact readerWarrantsAt_congr claim here agree

/-- When only the first bit survives, its own verdict descends. The second
bit has opposite verdicts at two histories with the same surviving report. -/
theorem first_bit_control :
    (∀ (claim : Bool × Bool → Prop) (here : Bool × Bool),
      ReaderWarrantsAt id (fun x : Bool × Bool => x.1 = true) claim here ↔
        ReaderWarrantsAt Prod.fst (fun b => b = true) claim here) ∧
    ¬ ∃ read : Bool → Prop, ∀ (claim : Bool × Bool → Prop) (here : Bool × Bool),
      ReaderWarrantsAt id (fun x : Bool × Bool => x.2 = true) claim here ↔
        ReaderWarrantsAt Prod.fst read claim here := by
  constructor
  · intro claim here
    exact readerWarrantsAt_congr claim here (fun _ => Iff.rfl)
  · rintro ⟨read, preserves⟩
    have agree := (all_warrants_iff_readers_agree id
      (fun x : Bool × Bool => x.2 = true) Prod.fst read).mp preserves
    have yes : read false := (agree (false, true)).mp rfl
    exact Bool.noConfusion ((agree (false, false)).mpr yes)

end OmegaCodex.Cosmos.ReaderCorpusReuse
