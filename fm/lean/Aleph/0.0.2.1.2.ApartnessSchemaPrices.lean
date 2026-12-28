import Aleph.«0.0.2.1.1.ZeroEquivalence»

/-!
# ApartnessSchemaPrices: logical prices of observer-apartness schemas

AuthorityEffect: None.

Source: 19L57G1 @217130a, `lean4/Derivation/ContactBridge.lean`
(`cotrans_schema_iff_wlem`, `stability_schema_iff_dne`,
`located_schema_implies_wlem`), `lean4/Derivation/PrimitiveCore.lean`
(`Cotrans`, `Located`, `located_of_decidable`) and
`lean4/Derivation/DiffInterface.lean` (`DiffObs`, `ZeroRel`).
Reconstructed minimally on Lean 4.33 core; the legacy ObsDescent /
PrimitivePassage stack is not imported.  The pricing observers are
rebuilt as kernel observers of a `Prop`-valued view compared by `↔`
(`viewObs`), replacing the legacy five-disjunct `wlemZero`.

Layer: formal distinction.  The module states what each apartness law,
asked of *every* observer over *every* `Type`, costs in propositional
logic:

* cotransitivity of every observer apartness is equivalent to the weak
  law of excluded middle (`cotrans_schema_iff_wlem`);
* stability of every observer zero relation is equivalent to
  double-negation elimination (`stability_schema_iff_dne`);
* locatedness of every observer apartness implies the weak law
  (`located_schema_implies_wlem`).

`WLEM` and `DNE` are the *price* of the schema: they occur only as one
side of an equivalence or as the conclusion of an implication, never as
a hypothesis used in a proof step.  At a single observer nothing is
paid when the zero relation is pointwise decidable
(`obsApart_cotrans_of_decidable`, `located_of_decidable`); the concrete
`Bool` fixture `boolObs` has cotransitive, located apartness by
`decide` (`boolObs_cotrans`, `boolObs_located`), so the costly part is
the unrestricted quantification, not the law.  The law itself is not
vacuous: an oriented one-edge relation on three points is not
cotransitive (`oriented_not_cotrans`, explicit witness `t2`).

OPEN (observer schema only — reconciled with `PrimitiveCore`):
- Whether `WLEM → ∀ X R (O : DiffObs X R), Located (obsApart O)` holds without
  a function-comprehension/choice principle remains open here; no finite
  decidable fixture separates locatedness from the other laws.
- By contrast, the four `Setting` cells `(A, Bs, Bc, F → Bl)` in
  `Aleph.«0.0.2.3.1.PrimitiveCore»` are NOT open: they are refuted choice-free
  at full `LEM` (`em_of_uniform_{a,bs,bc,f}_bl`) and proved classically
  (`imp_*_bl_classical`). Do not conflate the `WLEM` observer question with
  the `Setting`-level `Bl` cells.

Admissions: none.  No hypothesis of any theorem is an admitted
principle; `WLEM` and `DNE` are definitions that appear only inside the
stated equivalences.  Metatheory: Lean 4.33 core, propositional logic,
case analysis, `decide` on finite carriers.  No choice, no excluded
middle; allowed axioms {propext}.
-/

namespace WitnessedDifference.ApartnessSchemaPrices

/-- Canonical difference observer (alias of `Aleph.Relation.DiffObs`). -/
abbrev DiffObs (X R : Type) := Aleph.Relation.DiffObs X R

/-- The observer's zero relation (alias of `Aleph.Relation.ZeroRel`). -/
abbrev ZeroRel {X R : Type} (O : DiffObs X R) (x y : X) : Prop :=
  Aleph.Relation.ZeroRel O x y

/-- Observer apartness: the difference value is not zero. -/
def obsApart {X R : Type} (O : DiffObs X R) (x y : X) : Prop :=
  ¬ ZeroRel O x y

/-- Cotransitivity of a relation. -/
def Cotrans {X : Type} (r : X → X → Prop) : Prop :=
  ∀ x y, r x y → ∀ z, r x z ∨ r z y

/-- Stability of an observer: not-apart points are zero-related. -/
def Stable {X R : Type} (O : DiffObs X R) : Prop :=
  ∀ x y, ¬ obsApart O x y → ZeroRel O x y

/-- Locatedness: a Boolean function realizes the relation. -/
def Located {X : Type} (r : X → X → Prop) : Prop :=
  ∃ f : X → X → Bool, ∀ x y, r x y ↔ f x y = true

/-- The weak law of excluded middle, as a schema over `Prop`. -/
def WLEM : Prop := ∀ P : Prop, ¬ P ∨ ¬ ¬ P

/-- Double-negation elimination, as a schema over `Prop`. -/
def DNE : Prop := ∀ P : Prop, ¬ ¬ P → P

/-- Kernel observer of a `Prop`-valued view, compared by `↔`; its
equivalence laws are those of `Iff`. -/
def viewObs {X : Type} (v : X → Prop) : DiffObs X (Prop × Prop) where
  delta x y := (v x, v y)
  Zero p := p.1 ↔ p.2
  zero_refl _ := Iff.rfl
  zero_symm h := h.symm
  zero_trans h1 h2 := h1.trans h2

/-- Three points. -/
inductive Tri where
  | t0
  | t1
  | t2
deriving DecidableEq

/-- The weak-law pricing view: `t0 ↦ P`, `t1 ↦ ¬ P`, `t2 ↦ True`. -/
def wlemView (P : Prop) : Tri → Prop
  | .t0 => P
  | .t1 => ¬ P
  | .t2 => True

/-- The two-point pricing view: `false ↦ True`, `true ↦ P`. -/
def pairView (P : Prop) : Bool → Prop
  | false => True
  | true => P

/-- **The cotransitivity schema is exactly the weak law.**  Forward:
`t0` and `t1` are apart under `wlemView P` (`P ↔ ¬ P` is absurd), and
cotransitivity against `t2` yields `¬ P ∨ ¬ ¬ P`.  Backward: the weak
law at `ZeroRel O x z`; the doubly negated branch pushes apartness to
`(z, y)` through the transitivity law. -/
theorem cotrans_schema_iff_wlem :
    (∀ (X R : Type) (O : DiffObs X R), Cotrans (obsApart O)) ↔ WLEM := by
  constructor
  · intro hs P
    have hap : obsApart (viewObs (wlemView P)) Tri.t0 Tri.t1 := by
      intro h
      have h' : P ↔ ¬ P := h
      have hnP : ¬ P := fun hP => h'.mp hP hP
      exact hnP (h'.mpr hnP)
    rcases hs Tri (Prop × Prop) (viewObs (wlemView P)) Tri.t0 Tri.t1 hap
        Tri.t2 with hl | hr
    · exact Or.inl fun hP => hl (show P ↔ True from ⟨fun _ => trivial, fun _ => hP⟩)
    · exact Or.inr fun hnP =>
        hr (show True ↔ ¬ P from ⟨fun _ => hnP, fun _ => trivial⟩)
  · intro hw X R O x y hxy z
    exact (hw (ZeroRel O x z)).elim Or.inl fun hnn =>
      Or.inr fun hzy => hnn fun hxz => hxy (O.zero_trans hxz hzy)

/-- **The stability schema is exactly double-negation elimination.**
Forward: under `pairView P`, `¬ ¬ P` makes `false` and `true` not
apart, and stability returns `True ↔ P`.  Backward: elimination at the
zero proposition. -/
theorem stability_schema_iff_dne :
    (∀ (X R : Type) (O : DiffObs X R), Stable O) ↔ DNE := by
  constructor
  · intro hs P hnnP
    have hz : True ↔ P :=
      hs Bool (Prop × Prop) (viewObs (pairView P)) false true
        (fun hap => hnnP fun hP =>
          hap (show True ↔ P from ⟨fun _ => hP, fun _ => trivial⟩))
    exact hz.mp trivial
  · exact fun hd X R O x y h => hd (ZeroRel O x y) h

/-- **The locatedness schema implies the weak law**: the locating
Boolean of `pairView P` at `(false, true)` decides `¬ P ∨ ¬ ¬ P` by a
`Bool` case split.  The converse is OPEN (module docstring). -/
theorem located_schema_implies_wlem :
    (∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) → WLEM := by
  intro hs P
  obtain ⟨f, hf⟩ := hs Bool (Prop × Prop) (viewObs (pairView P))
  have hiff : (True ↔ P) ↔ P := ⟨fun h => h.mp trivial, fun hP => ⟨fun _ => hP, fun _ => trivial⟩⟩
  cases hb : f false true with
  | true =>
      exact Or.inl fun hP => (hf false true).mpr hb (hiff.mpr hP)
  | false =>
      refine Or.inr fun hnP => ?_
      have hnap : ¬ obsApart (viewObs (pairView P)) false true := fun hap => by
        have h := (hf false true).mp hap
        rw [hb] at h
        exact Bool.noConfusion h
      exact hnap fun hz => hnP (hiff.mp hz)

/-- Every pointwise-decidable relation is located: `decide` realizes
it.  Hence no finite decidable fixture can separate locatedness from
the other laws. -/
theorem located_of_decidable {X : Type} (r : X → X → Prop)
    [inst : ∀ x y, Decidable (r x y)] : Located r :=
  ⟨fun x y => decide (r x y), fun _ _ =>
    ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩⟩

/-- At a single observer the price is not paid when the zero relation
is pointwise decidable. -/
theorem obsApart_cotrans_of_decidable {X R : Type} (O : DiffObs X R)
    [inst : ∀ x y, Decidable (ZeroRel O x y)] : Cotrans (obsApart O) :=
  fun x _y hxy z =>
    match inst x z with
    | isFalse hn => Or.inl hn
    | isTrue hxz => Or.inr fun hzy => hxy (O.zero_trans hxz hzy)

/-- Concrete fixture: the identity kernel observer on `Bool`. -/
def boolObs : DiffObs Bool (Bool × Bool) where
  delta x y := (x, y)
  Zero p := p.1 = p.2
  zero_refl _ := rfl
  zero_symm h := h.symm
  zero_trans h1 h2 := h1.trans h2

/-- The fixture's apartness is cotransitive, decided by `decide`. -/
theorem boolObs_cotrans : Cotrans (obsApart boolObs) := by
  unfold Cotrans obsApart ZeroRel Aleph.Relation.ZeroRel boolObs
  decide

/-- The fixture's apartness is located, decided by `decide`. -/
theorem boolObs_located : Located (obsApart boolObs) :=
  ⟨fun x y => x != y, by unfold obsApart ZeroRel Aleph.Relation.ZeroRel boolObs; decide⟩

/-- Cotransitivity is not vacuous: the oriented single edge
`t0 → t1` fails it at `t2` (explicit witness; each disjunct dies by
constructor discrimination). -/
theorem oriented_not_cotrans :
    ¬ Cotrans (fun x y : Tri => x = Tri.t0 ∧ y = Tri.t1) := by
  intro h
  rcases h Tri.t0 Tri.t1 ⟨rfl, rfl⟩ Tri.t2 with ⟨_, h2⟩ | ⟨h1, _⟩
  · cases h2
  · cases h1

/-- Changing the record interface carries both the comparison values and the three supplied laws. -/
def DiffObs.toKernel {X R : Type} (O : DiffObs X R) : OmegaCodex.ZeroEquivalence.Kernel X R where
  δ := O.delta
  Zero := O.Zero
  zero_refl := O.zero_refl
  zero_symm _ _ := O.zero_symm
  zero_trans _ _ _ := O.zero_trans

def DiffObs.ofKernel {X R : Type} (K : OmegaCodex.ZeroEquivalence.Kernel X R) : DiffObs X R where
  delta := K.δ
  Zero := K.Zero
  zero_refl := K.zero_refl
  zero_symm := K.zero_symm _ _
  zero_trans := K.zero_trans _ _ _

theorem DiffObs.of_toKernel {X R : Type} (O : DiffObs X R) :
    DiffObs.ofKernel O.toKernel = O := rfl

theorem DiffObs.to_ofKernel {X R : Type} (K : OmegaCodex.ZeroEquivalence.Kernel X R) :
    (DiffObs.ofKernel K).toKernel = K := rfl

theorem obsApart_iff_nonzero {X R : Type} (O : DiffObs X R) (x y : X) :
    obsApart O x y ↔ OmegaCodex.ZeroEquivalence.Nonzero O.toKernel x y := Iff.rfl

#print axioms cotrans_schema_iff_wlem
#print axioms stability_schema_iff_dne
#print axioms located_schema_implies_wlem
#print axioms located_of_decidable
#print axioms obsApart_cotrans_of_decidable
#print axioms boolObs_cotrans
#print axioms boolObs_located
#print axioms oriented_not_cotrans

end WitnessedDifference.ApartnessSchemaPrices
