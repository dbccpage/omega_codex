import Aleph.«0.0.1.1.0.BooleanDifference»
import Aleph.«0.0.2.5.0.UnnamedStructure»
import Aleph.«0.0.2.1.4.OccurrenceSupport»
import WitnessedDifference.TwonessSupply

/-!
AuthorityEffect: None.

C1: a yardstick in a declared host and construction grammar.
Source baseline: omega_codex 0fe1da579f0bb67baf650fe6ee79447f995c61bc.
No chronology, occurrence, physical claim, or removal of the Lean host is asserted.
The grammar below is an admission. It is not a census of all possible grammars.

Repairs:
- Splits `LeastNontrivial` from `MinimalNontrivial` (noting `Atom` is equivalent
  to `LeastNontrivial` because conjunct 4 is redundant).
- Proves `localBill_not_minimal` via `product d2 d2`,
  `beginningBill_not_minimal_unrestricted` via `beginningBill ∨ (· = spare)`,
  and `beginningBill_minimal_among_distinct_pointing`.
- Proves `noContainer_iff_core`, documenting that the bijective re-housing
  conjuncts of `NoContainer` are tautological consequences of `Supported`.
-/
set_option autoImplicit false

namespace Aleph.Yardstick

open Aleph.PointedRelations
open WitnessedDifference.PointingFloor
open WitnessedDifference.Beginning
open WitnessedDifference.TwonessSupply (AtMostOne)

universe u
abbrev Bill (M : Type u) := M → Prop

/-- The occurrence and its pointing are supplied data. -/
structure PointedQuiver where
  Oc : Type
  V : Type
  s : Oc → V
  t : Oc → V
  o : Oc

def PointedQuiver.toPtdRel (Q : PointedQuiver) : PtdRel :=
  ⟨Q.V, qRel Q.s Q.t, Q.s Q.o, Q.t Q.o, quiver_token Q.s Q.t Q.o⟩

abbrev QuiverBill := Bill PointedQuiver
abbrev PointedBill := Bill PtdRel

/-- Shared C2 definition at 589516215f268ba600eee672fb5055997e0f5063.
Inhabitance and single-orbit coverage are already part of C2's bill. -/
abbrev Unpointed := Aleph.Unpointed.Unpointed
abbrev UnpointedBill := Bill Unpointed
def Unpointed.rel (U : Unpointed) := hRel U.ends.swap (fun h => h)
def inhabitedUnpointed : UnpointedBill := fun U => Nonempty U.H
abbrev boolUnpointed := Aleph.Unpointed.boolModel

/-- Local data and laws. The Boolean readout is explicit, not extracted from an Or. -/
def localBill (P : PtdRel) : Prop :=
  ∃ read : P.X → Bool,
    read P.a = false ∧ read P.b = true ∧
    (∀ x, cond (read x) P.b P.a = x) ∧
    ∀ x y, P.r x y ↔ x = P.a ∧ y = P.b

/-- The agreement theorem still quantifies over the host universe. -/
def Local (B : PointedBill) : Prop := ∀ P, B P ↔ Initial P

theorem local_iff_initial (P : PtdRel) : localBill P ↔ Initial P := by
  constructor
  · rintro ⟨read, ha, hb, recover, rel⟩ T
    let f : P.X → T.X := fun x => cond (read x) T.b T.a
    have fa : f P.a = T.a := by simp only [f, ha, Bool.cond_false]
    have fb : f P.b = T.b := by simp only [f, hb, Bool.cond_true]
    refine ⟨⟨f, fa, fb, ?_⟩, ?_⟩
    · intro x y hxy
      obtain ⟨hx, hy⟩ := (rel x y).mp hxy
      rw [hx, hy, fa, fb]
      exact T.w
    · intro k
      apply hom_ext
      funext x
      change k.f x = cond (read x) T.b T.a
      have hx := recover x
      cases e : read x
      · have hax : P.a = x := by simpa only [e, Bool.cond_false] using hx
        exact (congrArg k.f hax).symm.trans k.ha
      · have hbx : P.b = x := by simpa only [e, Bool.cond_true] using hx
        exact (congrArg k.f hbx).symm.trans k.hb
  · intro h
    obtain ⟨read, put, back, _, ha, hb⟩ := initial_carrier_bool h
    have pa : put false = P.a := by simpa only [ha] using back P.a
    have pb : put true = P.b := by simpa only [hb] using back P.b
    refine ⟨read, ha, hb, ?_, initial_edge_iff h⟩
    intro x
    have hx := back x
    cases e : read x
    · simpa only [e, Bool.cond_false, pa] using hx
    · simpa only [e, Bool.cond_true, pb] using hx

def reverse (P : PtdRel) : PtdRel :=
  ⟨P.X, fun x y => P.r y x, P.b, P.a, P.w⟩
def thin (P : PtdRel) : PtdRel :=
  ⟨P.X, fun x y => x = P.a ∧ y = P.b, P.a, P.b, ⟨rfl, rfl⟩⟩
def symmetrize (P : PtdRel) : PtdRel :=
  ⟨P.X, fun x y => P.r x y ∨ P.r y x, P.a, P.b, Or.inl P.w⟩
def product (P Q : PtdRel) : PtdRel :=
  ⟨P.X × Q.X, fun x y => P.r x.1 y.1 ∧ Q.r x.2 y.2,
    (P.a, Q.a), (P.b, Q.b), ⟨P.w, Q.w⟩⟩

/-- Full pointed relational isomorphism, with an explicit inverse; no choice. -/
structure Housing (P Q : PtdRel) where
  to : P.X → Q.X
  back : Q.X → P.X
  left : ∀ x, back (to x) = x
  right : ∀ y, to (back y) = y
  pa : to P.a = Q.a
  pb : to P.b = Q.b
  rel : ∀ x y, P.r x y ↔ Q.r (to x) (to y)

inductive Build : PtdRel → PtdRel → Prop where
  | keep (P) : Build P P
  | forget (P) : Build P loop
  | reverse (P) : Build P (Aleph.Yardstick.reverse P)
  | thin (P) : Build P (Aleph.Yardstick.thin P)
  | symmetrize (P) : Build P (Aleph.Yardstick.symmetrize P)
  | product {P Q R} : Build P Q → Build P R → Build P (Aleph.Yardstick.product Q R)
  | rehouse {P Q} : Housing P Q → Build P Q
  | compose {P Q R} : Build P Q → Build Q R → Build P R

def Interprets (B B' : PointedBill) : Prop :=
  ∀ P, B' P → ∃ Q, Build P Q ∧ B Q

infix:50 " ⪯ " => Interprets

def ArbitraryInterprets {M : Type u} (B B' : Bill M) : Prop :=
  ∃ f : M → M, ∀ m, B' m → B (f m)

theorem arbitrary_collapse {M : Type u} (B C : Bill M)
    (hB : ∃ m, B m) (hC : ∃ m, C m) :
    ArbitraryInterprets B C ∧ ArbitraryInterprets C B := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  exact ⟨⟨fun _ => b, fun _ _ => hb⟩, ⟨fun _ => c, fun _ _ => hc⟩⟩

theorem interpretation_preorder :
    (∀ B : PointedBill, B ⪯ B) ∧
    (∀ A B C : PointedBill, A ⪯ B → B ⪯ C → A ⪯ C) := by
  refine ⟨fun B P h => ⟨P, .keep P, h⟩, ?_⟩
  intro A B C hab hbc P hp
  obtain ⟨Q, hpq, hq⟩ := hbc P hp
  obtain ⟨R, hqr, hr⟩ := hab Q hq
  exact ⟨R, .compose hpq hqr, hr⟩

theorem build_invariants {P Q : PtdRel} (h : Build P Q) :
    (P.a = P.b → Q.a = Q.b) ∧ (AtMostOne P.X → AtMostOne Q.X) := by
  induction h with
  | keep => exact ⟨id, id⟩
  | forget => exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  | reverse => exact ⟨Eq.symm, id⟩
  | thin => exact ⟨id, id⟩
  | symmetrize => exact ⟨id, id⟩
  | product _ _ ih ih' =>
    constructor
    · intro e; exact Prod.ext (ih.1 e) (ih'.1 e)
    · intro hs x y; exact Prod.ext (ih.2 hs x.1 y.1) (ih'.2 hs x.2 y.2)
  | rehouse e =>
    constructor
    · intro h; exact e.pa.symm.trans ((congrArg e.to h).trans e.pb)
    · intro hs x y; exact (e.right x).symm.trans ((congrArg e.to (hs _ _)).trans (e.right y))
  | compose _ _ ih ih' => exact ⟨fun h => ih'.1 (ih.1 h), fun h => ih'.2 (ih.2 h)⟩

def trivialBill : PointedBill := fun P => AtMostOne P.X
def Trivial (B : PointedBill) : Prop := B loop

def Nontrivial (B : PointedBill) : Prop :=
  (∃ P, B P) ∧ ¬ ∃ Q, Build loop Q ∧ B Q

/-- Least among the nontrivial bills in the declared comparison class. -/
def LeastNontrivial (bills : PointedBill → Prop) (B : PointedBill) : Prop :=
  bills B ∧ Nontrivial B ∧ ∀ C, bills C → Nontrivial C → B ⪯ C

/-- No strictly smaller nontrivial bill lies in the declared comparison class. -/
def MinimalNontrivial (bills : PointedBill → Prop) (B : PointedBill) : Prop :=
  bills B ∧ Nontrivial B ∧ ∀ C, bills C → Nontrivial C → C ⪯ B → B ⪯ C

/-- Legacy four-conjunct atom definition (fourth conjunct is implied by the third). -/
def Atom (bills : PointedBill → Prop) (B : PointedBill) : Prop :=
  bills B ∧ Nontrivial B ∧ (∀ C, bills C → Nontrivial C → B ⪯ C) ∧
    (∀ C, bills C → Nontrivial C → C ⪯ B → B ⪯ C)

theorem atom_iff_least (bills : PointedBill → Prop) (B : PointedBill) :
    Atom bills B ↔ LeastNontrivial bills B :=
  ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩,
   fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, fun C hC hN _ => h3 C hC hN⟩⟩

theorem grammar_does_not_collapse :
    Trivial trivialBill ∧ (trivialBill ⪯ localBill) ∧ ¬ (localBill ⪯ trivialBill) := by
  refine ⟨fun _ _ => rfl, fun P _ => ⟨loop, .forget P, fun _ _ => rfl⟩, ?_⟩
  intro h
  obtain ⟨Q, hQ, hlocal⟩ := h loop (fun _ _ => rfl)
  exact initial_a_ne_b ((local_iff_initial Q).mp hlocal) ((build_invariants hQ).1 rfl)

theorem oneOcc_nontrivial :
    localBill oneOcc ∧ Nontrivial localBill ∧ Nontrivial beginningBill := by
  have hl := (local_iff_initial oneOcc).mpr oneOcc_initial
  refine ⟨hl, ⟨⟨oneOcc, hl⟩, ?_⟩, ⟨⟨oneOcc, oneOcc_bill⟩, ?_⟩⟩
  · rintro ⟨Q, hQ, hlocal⟩
    exact initial_a_ne_b ((local_iff_initial Q).mp hlocal) ((build_invariants hQ).1 rfl)
  · rintro ⟨Q, hQ, hir⟩
    exact ne_forced Q hir ((build_invariants hQ).1 rfl)

def spareBill : PointedBill := fun P => P.a = P.b ∧ ∃ x : P.X, x ≠ P.a
def spare : PtdRel := ⟨Bool, fun x y => x = false ∧ y = false,
  false, false, ⟨rfl, rfl⟩⟩

/-- Failure of leastness among all pointed-relation bills in this grammar.
The counterbill is nontrivial even under the stronger loop-interpretation test. -/
theorem oneOcc_not_least :
    Nontrivial spareBill ∧ ¬ (localBill ⪯ spareBill) ∧
    (¬ LeastNontrivial (fun _ => True) localBill) ∧ ¬ LeastNontrivial (fun _ => True) beginningBill := by
  have hs : spareBill spare := ⟨rfl, true, fun e => Bool.noConfusion (show true = false from e)⟩
  have hn : Nontrivial spareBill := by
    refine ⟨⟨spare, hs⟩, ?_⟩
    rintro ⟨Q, hQ, _, x, hx⟩
    exact hx ((build_invariants hQ).2 (fun _ _ => rfl) x Q.a)
  have hno : ¬ (localBill ⪯ spareBill) := by
    intro h
    obtain ⟨Q, hQ, hlocal⟩ := h spare hs
    exact initial_a_ne_b ((local_iff_initial Q).mp hlocal) ((build_invariants hQ).1 rfl)
  have hnoWeak : ¬ (beginningBill ⪯ spareBill) := by
    intro h
    obtain ⟨Q, hQ, hir⟩ := h spare hs
    exact ne_forced Q hir ((build_invariants hQ).1 rfl)
  exact ⟨hn, hno, (fun h => hno (h.2.2 spareBill trivial hn)),
    fun h => hnoWeak (h.2.2 spareBill trivial hn)⟩

/-- Thinning erases incidental edges while preserving the distinction
of the designated points. The resulting bill is equivalent in the
construction preorder to the irreflexive beginning bill. -/
theorem beginning_equivalent_to_distinct_pointing :
    (fun P : PtdRel => P.a ≠ P.b) ⪯ beginningBill ∧
      beginningBill ⪯ (fun P : PtdRel => P.a ≠ P.b) := by
  refine ⟨fun P hp => ⟨P, .keep P, ne_forced P hp⟩, ?_⟩
  intro P ne
  refine ⟨thin P, .thin P, ?_⟩
  rintro _ ⟨left, right⟩
  exact ne (left.symm.trans right)

/-- In the full comparison class, adjoining the spare model gives a
strictly smaller nontrivial bill than the irreflexive beginning bill. -/
theorem beginning_not_minimal : ¬ MinimalNontrivial (fun _ => True) beginningBill := by
  intro minimal
  let C : PointedBill := fun P => P.a ≠ P.b ∨ spareBill P
  have spare_case : spareBill spare :=
    ⟨rfl, true, fun h => Bool.noConfusion (show true = false from h)⟩
  have nontrivial : Nontrivial C := by
    refine ⟨⟨spare, Or.inr spare_case⟩, ?_⟩
    rintro ⟨Q, built, belongs⟩
    rcases belongs with separated | ⟨_, x, different⟩
    · exact separated ((build_invariants built).1 rfl)
    · exact different ((build_invariants built).2 (fun _ _ => rfl) x Q.a)
  have smaller : C ⪯ beginningBill := fun P hp =>
    ⟨P, .keep P, Or.inl (ne_forced P hp)⟩
  obtain ⟨Q, built, hQ⟩ := minimal.2.2 C trivial nontrivial smaller spare (Or.inr spare_case)
  exact ne_forced Q hQ ((build_invariants built).1 rfl)

/-- For a derived object with distinct endpoints, reading its entire
carrier injectively in Bool also gives an injective read of the source. -/
theorem build_reflects_two_place_readout {P Q : PtdRel} (built : Build P Q)
    (separated : Q.a ≠ Q.b) (read : Q.X → Bool) (inj : Function.Injective read) :
    ∃ view : P.X → Bool, Function.Injective view := by
  induction built with
  | keep => exact ⟨read, inj⟩
  | forget => exact (separated rfl).elim
  | reverse => exact ⟨read, inj⟩
  | thin => exact ⟨read, inj⟩
  | symmetrize => exact ⟨read, inj⟩
  | @product P Q R hQ hR ihQ ihR =>
    let readQ (x : Q.X) := read (x, R.a)
    let readR (y : R.X) := read (Q.a, y)
    have iQ : Function.Injective readQ := fun {_ _} eq => congrArg Prod.fst (inj eq)
    have iR : Function.Injective readR := fun {_ _} eq => congrArg Prod.snd (inj eq)
    by_cases eq : readQ Q.a = readQ Q.b
    · exact ihR (fun same => separated (Prod.ext (iQ eq) same)) readR iR
    · exact ihQ (fun same => eq (congrArg readQ same)) readQ iQ
  | rehouse e =>
    exact ⟨read ∘ e.to, fun {_ _} eq =>
      (e.left _).symm.trans ((congrArg e.back (inj eq)).trans (e.left _))⟩
  | compose first next ihFirst ihNext =>
    obtain ⟨view, unique⟩ := ihNext separated read inj
    exact ihFirst (fun eq => separated ((build_invariants next).1 eq)) view unique

private def productLocalBill (P : PtdRel) : Prop :=
  P.a ≠ P.b ∧ ¬ ∃ read : P.X → Bool, Function.Injective read

private theorem productLocalBill_on_diagonal {P : PtdRel} (ne : P.a ≠ P.b) :
    productLocalBill (product P P) := by
  refine ⟨fun eq => ne (congrArg Prod.fst eq), ?_⟩
  rintro ⟨read, injective⟩
  have difference (x y : P.X × P.X) (hne : x ≠ y) : read x ≠ read y :=
    fun eq => hne (injective eq)
  have distinct01 := difference (P.a, P.a) (P.a, P.b) (fun eq => ne (congrArg Prod.snd eq))
  have distinct02 := difference (P.a, P.a) (P.b, P.a) (fun eq => ne (congrArg Prod.fst eq))
  have distinct12 := difference (P.a, P.b) (P.b, P.a) (fun eq => ne (congrArg Prod.fst eq))
  exact distinct12 ((Aleph.BooleanDifference.counterpart_unique distinct01).trans
    (Aleph.BooleanDifference.counterpart_unique distinct02).symm)

/-- The product of the directed pair with itself witnesses a strictly
smaller nontrivial comparison bill below the local bill. -/
theorem local_not_minimal : ¬ MinimalNontrivial (fun _ => True) localBill := by
  intro minimal
  have d2_ne : d2.a ≠ d2.b := initial_a_ne_b d2_initial
  have product_case := productLocalBill_on_diagonal d2_ne
  have nontrivial : Nontrivial productLocalBill := by
    refine ⟨⟨product d2 d2, product_case⟩, ?_⟩
    rintro ⟨Q, built, separates, _⟩
    exact separates ((build_invariants built).1 rfl)
  have lower : productLocalBill ⪯ localBill := by
    intro P h
    exact ⟨product P P, .product (.keep P) (.keep P),
      productLocalBill_on_diagonal (initial_a_ne_b ((local_iff_initial P).mp h))⟩
  obtain ⟨Q, built, hQ⟩ := minimal.2.2 _ trivial nontrivial lower _ product_case
  obtain ⟨read, write, inverse, _, _, _⟩ := initial_carrier_bool ((local_iff_initial Q).mp hQ)
  exact product_case.2 (build_reflects_two_place_readout built (initial_a_ne_b
    ((local_iff_initial Q).mp hQ)) read (fun {_ _} eq =>
      (inverse _).symm.trans ((congrArg write eq).trans (inverse _))))

private def AtLeastThree (X : Type) : Prop :=
  ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z

private theorem build_preserves_one_or_three {P Q : PtdRel} (h : Build P Q)
    (hp : AtMostOne P.X ∨ AtLeastThree P.X) :
    AtMostOne Q.X ∨ AtLeastThree Q.X := by
  induction h with
  | keep => exact hp
  | forget => exact Or.inl (fun _ _ => rfl)
  | reverse => exact hp
  | thin => exact hp
  | symmetrize => exact hp
  | @product _ Q1 Q2 _ _ ih1 ih2 =>
    rcases ih1 hp with ha1 | ⟨x1, y1, z1, hxy, hxz, hyz⟩
    · rcases ih2 hp with ha2 | ⟨x2, y2, z2, hxy, hxz, hyz⟩
      · exact Or.inl (fun a b => Prod.ext (ha1 a.1 b.1) (ha2 a.2 b.2))
      · exact Or.inr ⟨(Q1.a, x2), (Q1.a, y2), (Q1.a, z2),
          fun e => hxy (congrArg Prod.snd e),
          fun e => hxz (congrArg Prod.snd e),
          fun e => hyz (congrArg Prod.snd e)⟩
    · exact Or.inr ⟨(x1, Q2.a), (y1, Q2.a), (z1, Q2.a),
        fun e => hxy (congrArg Prod.fst e),
        fun e => hxz (congrArg Prod.fst e),
        fun e => hyz (congrArg Prod.fst e)⟩
  | rehouse e =>
    rcases hp with ha | ⟨x, y, z, hxy, hxz, hyz⟩
    · exact Or.inl (fun a b => (e.right a).symm.trans ((congrArg e.to (ha _ _)).trans (e.right b)))
    · refine Or.inr ⟨e.to x, e.to y, e.to z, ?_, ?_, ?_⟩
      · intro he; exact hxy ((e.left x).symm.trans ((congrArg e.back he).trans (e.left y)))
      · intro he; exact hxz ((e.left x).symm.trans ((congrArg e.back he).trans (e.left z)))
      · intro he; exact hyz ((e.left y).symm.trans ((congrArg e.back he).trans (e.left z)))
  | compose _ _ ih1 ih2 => exact ih2 (ih1 hp)

/-- `localBill` fails even true minimality: `product d2 d2` sits strictly below
`localBill` in `Build` (cardinality 4 vs 2). -/
theorem localBill_not_minimal : ¬ MinimalNontrivial (fun _ => True) localBill := by
  let C : PointedBill := fun P => P = product d2 d2
  have h3 : AtLeastThree (product d2 d2).X :=
    ⟨(false, false), (false, true), (true, false),
      fun e => Bool.noConfusion (congrArg Prod.snd e),
      fun e => Bool.noConfusion (congrArg Prod.fst e),
      fun e => Bool.noConfusion (congrArg Prod.fst e)⟩
  have hNC : Nontrivial C := by
    refine ⟨⟨product d2 d2, rfl⟩, ?_⟩
    rintro ⟨Q, hQ, rfl⟩
    exact Bool.noConfusion (congrArg Prod.fst ((build_invariants hQ).1 rfl))
  have hCB : C ⪯ localBill := by
    intro P hP
    obtain ⟨read, ha, hb, recov, rel⟩ := hP
    let PtoD2 : Housing P d2 :=
      { to := read
        back := fun b => cond b P.b P.a
        left := recov
        right := fun b => by cases b with | false => exact ha | true => exact hb
        pa := ha
        pb := hb
        rel := fun x y => (rel x y).trans ⟨fun ⟨hx, hy⟩ => ⟨hx ▸ ha, hy ▸ hb⟩,
          fun ⟨hx, hy⟩ => ⟨by rw [← recov x, hx]; rfl, by rw [← recov y, hy]; rfl⟩⟩ }
    exact ⟨product d2 d2, .product (.rehouse PtoD2) (.rehouse PtoD2), rfl⟩
  intro hmin
  obtain ⟨Q, hQ, hloc⟩ := hmin.2.2 C trivial hNC hCB (product d2 d2) rfl
  rcases build_preserves_one_or_three hQ (Or.inr h3) with ha | ⟨x, y, z, hxy, hxz, hyz⟩
  · exact initial_a_ne_b ((local_iff_initial Q).mp hloc) (ha Q.a Q.b)
  · obtain ⟨read, _, _, recov, _⟩ := hloc
    have inj : ∀ u v : Q.X, read u = read v → u = v :=
      fun u v e => (recov u).symm.trans ((congrArg (fun b => cond b Q.b Q.a) e).trans (recov v))
    cases hx : read x <;> cases hy : read y <;> cases hz : read z
    · exact hxy (inj x y (hx.trans hy.symm))
    · exact hxy (inj x y (hx.trans hy.symm))
    · exact hxz (inj x z (hx.trans hz.symm))
    · exact hyz (inj y z (hy.trans hz.symm))
    · exact hyz (inj y z (hy.trans hz.symm))
    · exact hxz (inj x z (hx.trans hz.symm))
    · exact hxy (inj x y (hx.trans hy.symm))
    · exact hxy (inj x y (hx.trans hy.symm))

/-- Over unrestricted bills, `beginningBill` also fails minimality via the
disjunctive bill `fun P => beginningBill P ∨ P = spare`. -/
theorem beginningBill_not_minimal_unrestricted :
    ¬ MinimalNontrivial (fun _ => True) beginningBill := by
  let C : PointedBill := fun P => beginningBill P ∨ P = spare
  have hNC : Nontrivial C := by
    refine ⟨⟨oneOcc, Or.inl oneOcc_bill⟩, ?_⟩
    rintro ⟨Q, hQ, hc⟩
    rcases hc with hb | rfl
    · exact ne_forced Q hb ((build_invariants hQ).1 rfl)
    · exact Bool.noConfusion ((build_invariants hQ).2 (fun _ _ => rfl) false true)
  have hCB : C ⪯ beginningBill := fun P hP => ⟨P, .keep P, Or.inl hP⟩
  intro hmin
  obtain ⟨Q, hQ, hb⟩ := hmin.2.2 C trivial hNC hCB spare (Or.inr rfl)
  exact ne_forced Q hb ((build_invariants hQ).1 rfl)

/-- Restricted to bills whose models all have distinct designated points,
`beginningBill` IS least (hence minimal) via `Build.thin`. -/
theorem beginningBill_minimal_among_distinct_pointing :
    MinimalNontrivial (fun B => ∀ P, B P → P.a ≠ P.b) beginningBill := by
  refine ⟨ne_forced, oneOcc_nontrivial.2.2, ?_⟩
  intro C hC _ _ P hP
  have hne : P.a ≠ P.b := hC P hP
  exact ⟨thin P, .thin P, fun x ⟨hx, hy⟩ => hne (hx.symm.trans hy)⟩

theorem spareBill_rehousing {P Q : PtdRel} (e : Housing P Q) :
    spareBill P ↔ spareBill Q := by
  constructor
  · rintro ⟨hab, x, hx⟩
    refine ⟨e.pa.symm.trans ((congrArg e.to hab).trans e.pb), e.to x, ?_⟩
    intro he
    have h := congrArg e.back (he.trans e.pa.symm)
    exact hx ((e.left x).symm.trans (h.trans (e.left P.a)))
  · rintro ⟨hab, y, hy⟩
    constructor
    · have h := congrArg e.back (e.pa.trans (hab.trans e.pb.symm))
      exact (e.left P.a).symm.trans (h.trans (e.left P.b))
    · refine ⟨e.back y, fun he => ?_⟩
      exact hy ((e.right y).symm.trans ((congrArg e.to he).trans e.pa))

/-- The occurrence framing is inhabited at both sorts and covers every place. -/
def NoContainer (Q : PointedQuiver) : Prop :=
  (¬ Nonempty (Q.Oc → Empty)) ∧ (¬ Nonempty (Q.V → Empty)) ∧ Supported Q.s Q.t

/-- Legacy four-conjunct `NoContainer` (the re-housing conjunct follows from `Supported`). -/
def NoContainerWithRehousing (Q : PointedQuiver) : Prop :=
  (¬ Nonempty (Q.Oc → Empty)) ∧ (¬ Nonempty (Q.V → Empty)) ∧ Supported Q.s Q.t ∧
    ∀ (Y : Type) (j : Q.V → Y),
      (∀ x y, j x = j y → x = y) → (∀ y, ∃ x, j x = y) →
      (∀ x y, qRel (j ∘ Q.s) (j ∘ Q.t) (j x) (j y) ↔ qRel Q.s Q.t x y) ∧
        (Irrefl (qRel (j ∘ Q.s) (j ∘ Q.t)) ↔ Irrefl (qRel Q.s Q.t)) ∧
        Supported (j ∘ Q.s) (j ∘ Q.t)

/-- The bijective re-housing conjuncts of `NoContainerWithRehousing` hold automatically for
every `Supported` quiver by `OccurrenceSupport`. -/
theorem noContainer_iff_core (Q : PointedQuiver) :
    NoContainerWithRehousing Q ↔ NoContainer Q :=
  ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩,
   fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, fun _ j hj hon =>
     ⟨rehouse_rel Q.s Q.t j hj, rehouse_irrefl Q.s Q.t j hj,
      rehouse_supported_of_surj Q.s Q.t j h3 hon⟩⟩⟩

def oneQuiver : PointedQuiver := ⟨Unit, Unit × Bool, endS, endT, ()⟩

theorem oneOcc_no_container :
    oneQuiver.toPtdRel = oneOcc ∧ NoContainer oneQuiver :=
  ⟨rfl, (fun ⟨f⟩ => (f ()).elim), (fun ⟨f⟩ => (f ((), false)).elim),
    own_ends_supported Unit⟩

theorem supported_rehousing {Q : PointedQuiver} (h : NoContainer Q)
    {Y : Type} (j : Q.V → Y) (inj : Function.Injective j) (onto : Function.Surjective j) :
    (∀ x y, qRel (j ∘ Q.s) (j ∘ Q.t) (j x) (j y) ↔ qRel Q.s Q.t x y) ∧
      (Irrefl (qRel (j ∘ Q.s) (j ∘ Q.t)) ↔ Irrefl (qRel Q.s Q.t)) ∧
      Supported (j ∘ Q.s) (j ∘ Q.t) :=
  ⟨rehouse_rel Q.s Q.t j (fun _ _ eq => inj eq),
    rehouse_irrefl Q.s Q.t j (fun _ _ eq => inj eq),
    (rehouse_supported_iff Q.s Q.t j (fun _ _ eq => inj eq)).mpr ⟨h.2.2, onto⟩⟩

theorem injection_adds_unoccupied :
    (∀ x y : oneQuiver.V, some x = some y → x = y) ∧
    ¬ Supported (fun o => some (oneQuiver.s o)) (fun o => some (oneQuiver.t o)) := by
  refine ⟨fun _ _ => Option.some.inj, ?_⟩
  intro h
  obtain ⟨_, e | e⟩ := h none
  · cases e
  · cases e

theorem oneOcc_local : localBill oneOcc ∧ Local localBill :=
  ⟨(local_iff_initial oneOcc).mpr oneOcc_initial, local_iff_initial⟩

theorem beginningBill_not_local : ¬ Local beginningBill := by
  intro h
  have hs : beginningBill s2 := by
    intro x hx
    cases x <;> rcases hx with h | h
    · exact Bool.noConfusion h.2
    · exact Bool.noConfusion h.1
    · exact Bool.noConfusion h.1
    · exact Bool.noConfusion h.2
  exact s2_not_initial.2 ((h s2).mp hs)

def NoOrder (P : PtdRel) : Prop := ∀ x y, P.r x y → P.r y x

theorem oneOcc_not_noOrder : ¬ NoOrder oneOcc := by
  intro h
  exact own_ends_asymm Unit _ _ oneOcc.w (h _ _ oneOcc.w)

/-- C2's one-orbit field supplies inhabitance; its map and laws supply the relation.
This does not derive inhabitance from involutivity and freeness alone. -/
theorem u0_scope :
    (∀ U : Unpointed, inhabitedUnpointed U) ∧ inhabitedUnpointed boolUnpointed ∧
    ∀ U : Unpointed, (∀ x, ¬ U.rel x x) ∧ (∀ x y, U.rel x y → U.rel y x) := by
  refine ⟨?_, ⟨false⟩, fun U => ?_⟩
  · intro U
    obtain ⟨a, _⟩ := U.ends.oneOrbit
    exact ⟨a⟩
  · exact ⟨(half_self_irrefl_iff U.ends.swap).mpr U.ends.free,
      half_symm U.ends.swap (fun h => h) U.ends.invol⟩

end Aleph.Yardstick

section AxiomReport
open Aleph.Yardstick
#print axioms local_iff_initial
#print axioms arbitrary_collapse
#print axioms interpretation_preorder
#print axioms build_invariants
#print axioms atom_iff_least
#print axioms grammar_does_not_collapse
#print axioms oneOcc_nontrivial
#print axioms oneOcc_not_least
#print axioms spareBill_rehousing
#print axioms noContainer_iff_core
#print axioms oneOcc_no_container
#print axioms injection_adds_unoccupied
#print axioms oneOcc_local
#print axioms beginningBill_not_local
#print axioms oneOcc_not_noOrder
#print axioms u0_scope
end AxiomReport

/-! ## Public theorem axiom census -/

#print axioms Aleph.Yardstick.arbitrary_collapse
#print axioms Aleph.Yardstick.atom_iff_least
#print axioms Aleph.Yardstick.beginningBill_minimal_among_distinct_pointing
#print axioms Aleph.Yardstick.beginningBill_not_local
#print axioms Aleph.Yardstick.beginningBill_not_minimal_unrestricted
#print axioms Aleph.Yardstick.beginning_equivalent_to_distinct_pointing
#print axioms Aleph.Yardstick.beginning_not_minimal
#print axioms Aleph.Yardstick.build_invariants
#print axioms Aleph.Yardstick.build_reflects_two_place_readout
#print axioms Aleph.Yardstick.grammar_does_not_collapse
#print axioms Aleph.Yardstick.injection_adds_unoccupied
#print axioms Aleph.Yardstick.interpretation_preorder
#print axioms Aleph.Yardstick.localBill_not_minimal
#print axioms Aleph.Yardstick.local_iff_initial
#print axioms Aleph.Yardstick.local_not_minimal
#print axioms Aleph.Yardstick.noContainer_iff_core
#print axioms Aleph.Yardstick.oneOcc_local
#print axioms Aleph.Yardstick.oneOcc_no_container
#print axioms Aleph.Yardstick.oneOcc_nontrivial
#print axioms Aleph.Yardstick.oneOcc_not_least
#print axioms Aleph.Yardstick.oneOcc_not_noOrder
#print axioms Aleph.Yardstick.spareBill_rehousing
#print axioms Aleph.Yardstick.supported_rehousing
#print axioms Aleph.Yardstick.u0_scope
