import Aleph.«1.2.0.0.51.WarrantHistories»

/-!
# Aleph.«1.2.0.0.26.FixedReader»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/FixedReader.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.26.FixedReader` is a filing address.
-/


/-!
# Keeping a party's reader fixed

A party supplies a view, the rule it uses to accept that view, and a claim.
Keeping that rule across more possible histories requires it to stay sound
wherever it accepts. The rule is given here as a predicate. Whether the party
can execute it and what links its verdict to an act are separate terms.
-/

set_option autoImplicit false

namespace OmegaCodex.Cosmos.EncounterPerformance

universe u v w
variable {H : Type u} {V : Type v} {E : Type w}

/-- This particular reader accepts here and is sound at every allowed history. -/
def ReaderWarrantsAt (view : H → V) (accepts : V → Prop) (claim : H → Prop) (here : H) : Prop :=
  accepts (view here) ∧ ∀ k, accepts (view k) → claim k

theorem ReaderWarrantsAt.warrantsAt {view : H → V} {accepts : V → Prop}
    {claim : H → Prop} {here : H} (w : ReaderWarrantsAt view accepts claim here) :
    WarrantsAt view claim here :=
  ⟨accepts, w⟩

/-- The logical reader accepting exactly the current view suffices whenever any reader does. -/
theorem warrantsAt_iff_current_reader (view : H → V) (claim : H → Prop) (here : H) :
    WarrantsAt view claim here ↔ ReaderWarrantsAt view (fun v => v = view here) claim here :=
  ⟨fun w => ⟨rfl, (warrantsAt_iff view claim here).mp w⟩, ReaderWarrantsAt.warrantsAt⟩

/-- Every added history accepted by this same reader must support the claim. -/
theorem readerWarrantsAt_sum_iff (view : H ⊕ E → V) (accepts : V → Prop)
    (claim : H ⊕ E → Prop) (here : H) :
    ReaderWarrantsAt view accepts claim (.inl here) ↔
      ReaderWarrantsAt (view ∘ Sum.inl) accepts (claim ∘ Sum.inl) here ∧
      ∀ e, accepts (view (.inr e)) → claim (.inr e) := by
  constructor
  · rintro ⟨accepted, sound⟩
    exact ⟨⟨accepted, fun h => sound (.inl h)⟩, fun e => sound (.inr e)⟩
  · rintro ⟨⟨accepted, old⟩, added⟩
    refine ⟨accepted, ?_⟩
    intro k
    cases k with
    | inl h => exact old h
    | inr e => exact added e

/-- A change of representation preserves the warrant when the two readers agree
on each allowed history. This can also apply to a reader of a lossy report. -/
theorem readerWarrantsAt_congr {W : Type w} {view : H → V} {read : V → Prop}
    {view' : H → W} {read' : W → Prop} (claim : H → Prop) (here : H)
    (agree : ∀ k, read (view k) ↔ read' (view' k)) :
    ReaderWarrantsAt view read claim here ↔ ReaderWarrantsAt view' read' claim here := by
  constructor
  · rintro ⟨accepted, sound⟩
    exact ⟨(agree here).mp accepted, fun k yes => sound k ((agree k).mpr yes)⟩
  · rintro ⟨accepted, sound⟩
    exact ⟨(agree here).mpr accepted, fun k yes => sound k ((agree k).mp yes)⟩

/-- The added history has a different visible bit. It defeats an always-accept
reader. Reading only the original bit still warrants the claim at the old history. -/
theorem extension_can_defeat_fixed_reader :
    let view : Unit ⊕ Unit → Bool := Sum.elim (fun _ => false) (fun _ => true)
    let claim : Unit ⊕ Unit → Prop := Sum.elim (fun _ => True) (fun _ => False)
    let acceptsAll := fun _ : Bool => True
    ReaderWarrantsAt (view ∘ Sum.inl) acceptsAll (claim ∘ Sum.inl) () ∧
      ¬ ReaderWarrantsAt view acceptsAll claim (.inl ()) ∧
      WarrantsAt view claim (.inl ()) := by
  refine ⟨⟨True.intro, fun _ _ => True.intro⟩, ?_, ?_⟩
  · intro fixed
    exact fixed.2 (.inr ()) True.intro
  · refine ⟨fun b => b = false, rfl, ?_⟩
    intro k same
    cases k with
    | inl _ => exact True.intro
    | inr _ => exact Bool.noConfusion same

end OmegaCodex.Cosmos.EncounterPerformance
