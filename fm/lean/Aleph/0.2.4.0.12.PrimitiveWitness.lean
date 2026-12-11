import Aleph.«0.0.2.1.1.ZeroEquivalence»

/-!
# Aleph.«0.2.4.0.12.PrimitiveWitness»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/PrimitiveWitness.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-! Relation evidence, irreflexivity and the extra laws required for an apartness partition. -/
set_option autoImplicit false
namespace OmegaCodexEschaton.PrimitiveWitness

open OmegaCodex.PrimitiveDifference (Irrefl S2)
open OmegaCodex.ZeroEquivalence (Three isolatedEdge)
universe u v
variable {X : Type u} {Y : Type v}

def WitnessedIrrefl (r : X → X → Prop) (a b : X) : Prop := r a b ∧ Irrefl r

/-- Store this supplied pair and its diagonal law in the core witness type. -/
def toWitnessed {r : X → X → Prop} {a b : X} (h : WitnessedIrrefl r a b) :
    Aleph.Relation.Witnessed X :=
  ⟨r, h.2, a, b, h.1⟩

theorem toWitnessed_endpoints {r : X → X → Prop} {a b : X} (h : WitnessedIrrefl r a b) :
    (toWitnessed h).left = a ∧ (toWitnessed h).right = b := ⟨rfl, rfl⟩

theorem irrefl_witness_ne {r : X → X → Prop} {a b : X} (hi : Irrefl r) (h : r a b) :
    a ≠ b := OmegaCodex.PrimitiveDifference.irrefl_witness_ne hi h

theorem selfdiff_consistent : ∃ r : Unit → Unit → Prop, r () () :=
  ⟨fun _ _ => True, trivial⟩

theorem meta_diff_without_assertion :
    ∃ r : Bool → Bool → Prop, ¬ r false true ∧ false ≠ true :=
  ⟨fun _ _ => False, id, Bool.noConfusion⟩

def D2 (x y : Bool) : Prop := x = false ∧ y = true

def CollapseCollision (r : X → X → Prop) (c : X → Y) : Prop :=
  ∃ x y, r x y ∧ c x = c y

theorem D2_S2_collapse_equiv (c : Bool → Y) :
    CollapseCollision D2 c ↔ CollapseCollision S2 c := by
  constructor
  · rintro ⟨u, v, huv, hc⟩
    exact ⟨u, v, (OmegaCodex.PrimitiveDifference.S2_legacy_reading u v).mpr (Or.inl huv), hc⟩
  · rintro ⟨u, v, huv, hc⟩
    cases (OmegaCodex.PrimitiveDifference.S2_legacy_reading u v).mp huv with
    | inl h => exact ⟨u, v, h, hc⟩
    | inr h => exact ⟨v, u, h, hc.symm⟩

theorem apart_complement_equivalence (r : X → X → Prop) (hi : Irrefl r)
    (hs : ∀ x y, r x y → r y x) (hc : ∀ x y, r x y → ∀ z, r x z ∨ r z y) :
    Equivalence (fun x y => ¬ r x y) where
  refl := hi
  symm := fun h hr => h (hs _ _ hr)
  trans := fun hxy hyz hxz => (hc _ _ hxz _).elim hxy hyz

theorem isolated_edge_boundary :
    Irrefl isolatedEdge ∧ (∀ x y, isolatedEdge x y → isolatedEdge y x) ∧
      isolatedEdge .zero .one ∧
      ¬ ∃ S : Setoid Three, ∀ x y, isolatedEdge x y ↔ ¬ S.r x y :=
  ⟨OmegaCodex.ZeroEquivalence.isolatedEdge_irrefl, OmegaCodex.ZeroEquivalence.isolatedEdge_symm,
   OmegaCodex.ZeroEquivalence.isolatedEdge_witness,
   OmegaCodex.ZeroEquivalence.isolatedEdge_not_equivalence_complement⟩

def triSymRel (x y : Fin 3) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

theorem nontransitive_complement :
    ¬ triSymRel 0 2 ∧ ¬ triSymRel 2 1 ∧ ¬ ¬ triSymRel 0 1 := by
  unfold triSymRel
  decide

def finLabel : Three → Fin 3
  | .zero => 0
  | .one => 1
  | .two => 2

theorem isolated_edge_iff (x y : Three) : isolatedEdge x y ↔ triSymRel (finLabel x) (finLabel y) := by
  unfold isolatedEdge triSymRel
  cases x <;> cases y <;> decide

#print axioms WitnessedIrrefl
#print axioms irrefl_witness_ne
#print axioms selfdiff_consistent
#print axioms meta_diff_without_assertion
#print axioms D2
#print axioms CollapseCollision
#print axioms D2_S2_collapse_equiv
#print axioms apart_complement_equivalence
#print axioms isolated_edge_boundary
#print axioms triSymRel
#print axioms nontransitive_complement
#print axioms finLabel
#print axioms isolated_edge_iff

end OmegaCodexEschaton.PrimitiveWitness
