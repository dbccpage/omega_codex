import Aleph.«0.0.2.5.0.UnnamedStructure»
import Aleph.«0.0.1.2.0.Apartness»
import WitnessedDifference.TwonessSupply

/-!
# Apartness-first presentation and non-tight fibres

AuthorityEffect: None.

Absorbs `0.0.2.5.2.ApartnessFibres.lean` (same namespace `Unnamed.ApartFirst`).
External root note: `WitnessedDifference.TwonessSupply` lives at
`fm/lean/Math/WitnessedDifference/TwonessSupply.lean`.
-/

namespace Unnamed.ApartFirst

open WitnessedDifference.ApartnessSchemaPrices (Cotrans WLEM obsApart DiffObs)
open WitnessedDifference.Beginning (Forced beginningBill HasThird oneOcc oneOcc_no_third bill_leaves_open)

/-- The object-level signature supplies apartness, including its own loop law. -/
structure Signature (X : Type) where
  apart : X → X → Prop
  irrefl : ∀ x, ¬ apart x x
  symm : ∀ x y, apart x y → apart y x

def Same {X : Type} (S : Signature X) (x y : X) : Prop := ¬ S.apart x y

structure Pair (X : Type) extends Signature X where
  swap : X → X
  returnSame : ∀ x, Same toSignature (swap (swap x)) x
  apartSwap : ∀ x, apart x (swap x)
  oneOrbit : ∃ a, ∀ x, Same toSignature x a ∨ Same toSignature x (swap a)

theorem same_equivalence {X : Type} (S : Signature X) (co : Cotrans S.apart) :
    Equivalence (Same S) :=
  Aleph.Apartness.IsApart.not_apart_equivalence ⟨S.irrefl, S.symm, co⟩

theorem same_can_fail_transitivity :
    ∃ S : Signature (Bool × Bool), ¬ (∀ x y z, Same S x y → Same S y z → Same S x z) := by
  let S : Signature (Bool × Bool) :=
    ⟨fun x y => x.1 = y.1 ∧ y.2 = !x.2,
      fun ⟨_, b⟩ h => WitnessedDifference.PointingFloor.not_ne_self b h.2.symm,
      by
        rintro ⟨a, b⟩ ⟨c, d⟩ ⟨hc, hd⟩
        change d = !b at hd
        subst d
        cases b <;> exact ⟨hc.symm, rfl⟩⟩
  refine ⟨S, fun ht => ht (false, false) (true, false) (false, true) ?_ ?_ ?_⟩
  · exact fun h => Bool.noConfusion h.1
  · exact fun h => Bool.noConfusion h.1
  · exact ⟨rfl, rfl⟩

/-- Reflection of object-level sameness into host equality is an extra law. -/
def Tight {X : Type} (P : Pair X) : Prop :=
  ∀ x y, Same P.toSignature x y → x = y

theorem tight_pair_gives_ends {X : Type} (P : Pair X) (tight : Tight P) :
    Nonempty (Ends X) := by
  refine ⟨⟨P.swap, fun x => tight _ _ (P.returnSame x), ?_, ?_⟩⟩
  · intro x e
    have h := P.apartSwap x
    rw [e] at h
    exact P.irrefl x h
  · obtain ⟨a, cover⟩ := P.oneOrbit
    exact ⟨a, fun x => (cover x).imp (tight _ _) (tight _ _)⟩

def Unpointed.apartSignature (p : Unnamed.Unpointed) : Signature p.H :=
  ⟨fun x y => y = p.ends.swap x,
    fun x h => p.ends.free x h.symm,
    fun x _ h => by rw [h, p.ends.invol]⟩

/-- A covered partner graph gives an apartness-first presentation, including
cotransitivity and tightness. Case analysis here produces propositions. -/
theorem single_orbit_apart (p : Unnamed.Unpointed) :
    Cotrans (Unpointed.apartSignature p).apart ∧
    ∃ P : Pair p.H, P.toSignature = Unpointed.apartSignature p ∧ Tight P := by
  have cover (x z : p.H) : z = x ∨ z = p.ends.swap x := Ends.coverAt p.ends x z
  have tight (x y : p.H) (h : Same (Unpointed.apartSignature p) x y) : x = y :=
    (cover x y).elim Eq.symm (fun e => False.elim (h e))
  refine ⟨?_, ?_⟩
  · intro x y h z
    change y = p.ends.swap x at h
    rcases cover x z with e | e
    · subst z
      exact Or.inr h
    · exact Or.inl e
  · refine ⟨⟨Unpointed.apartSignature p, p.ends.swap, ?_, fun _ => rfl, ?_⟩, rfl, tight⟩
    · intro x
      change ¬ (x = p.ends.swap (p.ends.swap (p.ends.swap x)))
      rw [p.ends.invol]
      exact (p.ends.free x).symm
    · obtain ⟨a, ha⟩ := p.ends.oneOrbit
      refine ⟨a, fun x => (ha x).imp ?_ ?_⟩
      · intro e
        rw [e]
        exact (Unpointed.apartSignature p).irrefl a
      · intro e
        rw [e]
        exact (Unpointed.apartSignature p).irrefl (p.ends.swap a)

theorem observer_cotransitivity_price :
    (∀ (X R : Type) (O : DiffObs X R), Cotrans (obsApart O)) ↔ WLEM :=
  WitnessedDifference.ApartnessSchemaPrices.cotrans_schema_iff_wlem

structure Catalog (M : Type u) where
  Index : Type
  object : Index → M

def ForcedOn {M : Type u} (C : Catalog M) (bill fact : M → Prop) : Prop :=
  ∀ i : C.Index, bill (C.object i) → fact (C.object i)

/-- Single-object catalog witness: trivially stronger than unrestricted
forcing whenever a property holds of `oneOcc` but not all models. -/
def oneOccCatalog : Catalog Aleph.PointedRelations.PtdRel :=
  ⟨Unit, fun _ => oneOcc⟩

theorem restricted_forcing_can_be_stronger :
    ForcedOn oneOccCatalog beginningBill (fun P => ¬ HasThird P) ∧
      ¬ Forced beginningBill (fun P => ¬ HasThird P) := by
  refine ⟨fun _ _ => oneOcc_no_third, fun hall => ?_⟩
  obtain ⟨P, hb, ht⟩ := bill_leaves_open.2
  exact hall P hb ht

def HasUniqueMapsOn (C : Catalog Unpointed) (p : Unpointed) : Prop :=
  ∀ i : C.Index, ∃ f : MapClass p (C.object i), ∀ g, g = f

theorem relative_unique_map_class (C : Catalog Unpointed) (p : Unpointed) [DecidableEq p.H] :
    HasUniqueMapsOn C p :=
  fun i => unique_map_class p (C.object i)

/-- An extra type of input at the next universe level. The two objects already
appear as distinct in DER-401. This just isolates their two-point support. -/
def TypePair : Type 1 := { X : Type // X = Unit ∨ X = Empty }

theorem distinction_at_type_level :
    ∃ a b : TypePair, a ≠ b ∧ ∀ x, x = a ∨ x = b := by
  refine ⟨⟨Unit, Or.inl rfl⟩, ⟨Empty, Or.inr rfl⟩,
    fun e => WitnessedDifference.TwonessSupply.unit_ne_empty (congrArg Subtype.val e), ?_⟩
  intro x
  exact x.property.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

/-- Two sameness classes of two points each. The second coordinate
distinguishes points in the host and is invisible to apartness.
(Merged from `0.0.2.5.2.ApartnessFibres.lean`.) -/
def nonTightPair : Pair (Bool × Bool) where
  apart x y := x.1 ≠ y.1
  irrefl _ different := different rfl
  symm _ _ := Ne.symm
  swap x := (!x.1, x.2)
  returnSame := by rintro ⟨a, _⟩ h; cases a <;> exact h rfl
  apartSwap := by rintro ⟨a, _⟩; change a ≠ !a; exact (WitnessedDifference.PointingFloor.not_ne_self a).symm
  oneOrbit := by
    refine ⟨(false, false), ?_⟩
    rintro ⟨a, _⟩
    cases a
    · exact Or.inl (fun h => h rfl)
    · exact Or.inr (fun h => h rfl)

theorem cotransitive_pair_can_fail_tightness :
    Cotrans nonTightPair.apart ∧ ¬ Tight nonTightPair := by
  constructor
  · intro x y h z
    change x.1 ≠ y.1 at h
    change x.1 ≠ z.1 ∨ z.1 ≠ y.1
    if e : x.1 = z.1 then
      exact Or.inr (fun f => h (e.trans f))
    else
      exact Or.inl e
  · intro tight
    have e := tight (false, false) (false, true) (fun h => h rfl)
    exact Bool.noConfusion (congrArg Prod.snd e)

end Unnamed.ApartFirst

#print axioms Unnamed.ApartFirst.same_equivalence
#print axioms Unnamed.ApartFirst.same_can_fail_transitivity
#print axioms Unnamed.ApartFirst.tight_pair_gives_ends
#print axioms Unnamed.ApartFirst.single_orbit_apart
#print axioms Unnamed.ApartFirst.observer_cotransitivity_price
#print axioms Unnamed.ApartFirst.restricted_forcing_can_be_stronger
#print axioms Unnamed.ApartFirst.relative_unique_map_class
#print axioms Unnamed.ApartFirst.distinction_at_type_level
#print axioms Unnamed.ApartFirst.cotransitive_pair_can_fail_tightness
