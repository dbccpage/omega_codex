import Init.Data.List.Perm
import Init.Data.List.Pairwise
import WitnessedDifference.PathSum

/-! LGGR I C1: finite independent-corpus composition. The G1 definitions below
retain the published definitions and proof terms (namespace relocated; the
source equivalence notation is spelled explicitly to avoid an import collision). The sum
and distributivity proofs are reused from Omega PathSum. G2 and G3 remain
separate hypotheses. Supplied finite corpora enumerate every inhabitant once;
this does not establish that a chosen operational model contains real traces. -/
namespace WitnessedDifference.LggrIKernelComposition
open PathSum

/-- Explicit type-level equivalence (bijection) between types α and β. -/
structure Equiv (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b


/-- Structural condition G1: unique intermediate boundary-slice decomposition.
    Given a state space, intermediate boundary slice, and path spaces,
    every full path decomposes uniquely into a boundary witness and a pair of
    boundary-anchored segments, and conversely every such pair concatenates to
    a full path. -/
structure G1_BoundarySliceDecomposition
    (State Boundary : Type)
    (toState : Boundary → State)
    (a c : State)
    (Path : State → State → Type) where
  concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c
  split : Path a c → (b : Boundary) × (Path (toState b) c × Path a (toState b))
  split_concat : ∀ (b : Boundary) (γ₂ : Path (toState b) c) (γ₁ : Path a (toState b)),
    split (concat γ₂ γ₁) = ⟨b, (γ₂, γ₁)⟩
  concat_split : ∀ (γ : Path a c),
    let d := split γ
    concat d.2.1 d.2.2 = γ

/-- Theorem G1: The set-isomorphism hypothesis G1 induces a certified type equivalence
    between the full path space Ω(S_a, S_c) and the dependent sum (disjoint union)
    over boundary states S_b ∈ B of the Cartesian products Ω(S_b, S_c) × Ω(S_a, S_b). -/
def g1_set_isomorphism
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path) :
    Equiv (Path a c) ((b : Boundary) × (Path (toState b) c × Path a (toState b))) where
  toFun := g1.split
  invFun := fun d => g1.concat d.2.1 d.2.2
  left_inv := fun γ => g1.concat_split γ
  right_inv := fun ⟨b, (γ₂, γ₁)⟩ => g1.split_concat b γ₂ γ₁


/-- An independently supplied complete finite enumeration, with no repetition. -/
structure Corpus (X : Type u) where
  items : List X
  nodup : items.Nodup
  complete : ∀ x, x ∈ items

def sigmaItems {B : Type} {X : B → Type} (bs : List B) (xs : (b : B) → List (X b)) :
    List ((b : B) × X b) :=
  bs.flatMap fun b => (xs b).map fun x => ⟨b, x⟩

theorem sigmaItems_nodup {B : Type} {X : B → Type}
    (bs : List B) (xs : (b : B) → List (X b))
    (hb : bs.Nodup) (hx : ∀ b, (xs b).Nodup) : (sigmaItems bs xs).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro b _
    exact (hx b).map (fun x => Sigma.mk b x) (by
      intro x y hxy heq
      cases heq
      exact hxy rfl)
  · apply hb.imp
    intro a b hab x hx' y hy' heq
    obtain ⟨xx, _, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨yy, _, rfl⟩ := List.mem_map.mp hy'
    exact hab (congrArg Sigma.fst heq)

theorem sigmaItems_complete {B : Type} {X : B → Type}
    (bs : Corpus B) (xs : (b : B) → Corpus (X b)) (p : (b : B) × X b) :
    p ∈ sigmaItems bs.items (fun b => (xs b).items) := by
  obtain ⟨b, x⟩ := p
  apply List.mem_flatMap.mpr
  exact ⟨b, bs.complete b, List.mem_map.mpr ⟨x, (xs b).complete x, rfl⟩⟩

def sigmaCorpus {B : Type} {X : B → Type}
    (bs : Corpus B) (xs : (b : B) → Corpus (X b)) : Corpus ((b : B) × X b) where
  items := sigmaItems bs.items (fun b => (xs b).items)
  nodup := sigmaItems_nodup _ _ bs.nodup (fun b => (xs b).nodup)
  complete := sigmaItems_complete bs xs

def productCorpus {X Y : Type} (xs : Corpus X) (ys : Corpus Y) : Corpus (X × Y) where
  items := xs.items.flatMap fun x => ys.items.map fun y => (x, y)
  nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      exact ys.nodup.map (fun y => (x,y)) (by
        intro a b hab heq
        exact hab (congrArg Prod.snd heq))
    · apply xs.nodup.imp
      intro a b hab x hx y hy heq
      obtain ⟨xx, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨yy, _, rfl⟩ := List.mem_map.mp hy
      exact hab (congrArg Prod.fst heq)
  complete := by
    intro (x,y)
    exact List.mem_flatMap.mpr ⟨x, xs.complete x,
      List.mem_map.mpr ⟨y, ys.complete y, rfl⟩⟩

/-- Constructive nodup extensionality, avoiding the classical core count lemma. -/
theorem nodup_same_members_perm {X : Type} [DecidableEq X]
    (xs ys : List X) (nx : xs.Nodup) (ny : ys.Nodup)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons y ys => exact False.elim (List.not_mem_nil ((same y).mpr List.mem_cons_self))
  | cons a xs ih =>
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ((same a).mp List.mem_cons_self)
    have nm : (a :: (s ++ t)).Nodup := List.perm_middle.nodup ny
    have nx' := List.nodup_cons.mp nx
    have nm' := List.nodup_cons.mp nm
    have tailSame : ∀ x, x ∈ xs ↔ x ∈ s ++ t := by
      intro x
      by_cases e : x = a
      · subst x
        simp only [nx'.1, nm'.1]
      · have he := (same x).trans List.perm_middle.mem_iff
        simpa only [List.mem_cons, e, false_or] using he
    exact ((ih (s ++ t) nx'.2 nm'.2 tailSame).cons a).trans List.perm_middle.symm

/-- Independent complete corpora have the same multiplicities. -/
theorem corpus_perm {X : Type} [DecidableEq X] (a b : Corpus X) : a.items.Perm b.items :=
  nodup_same_members_perm _ _ a.nodup b.nodup
    (fun x => ⟨fun _ => b.complete x, fun _ => a.complete x⟩)

theorem sum_perm {A X : Type} (C : AmpCarrier A) (f : X → A)
    {xs ys : List X} (h : xs.Perm ys) : sum C xs f = sum C ys f := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (C.add (f a)) ih
  | swap a b l =>
    simp only [sum]
    rw [← C.add_assoc, C.add_comm (f b) (f a), C.add_assoc]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

section Kernel
variable {State Boundary : Type} {toState : Boundary → State} {a c : State}
  {Path : State → State → Type}

abbrev PairPaths := (b : Boundary) × (Path (toState b) c × Path a (toState b))

def pairCorpus (bs : Corpus Boundary)
    (rights : (b : Boundary) → Corpus (Path (toState b) c))
    (lefts : (b : Boundary) → Corpus (Path a (toState b))) :
    Corpus (PairPaths (toState := toState) (a := a) (c := c) (Path := Path)) :=
  sigmaCorpus bs (fun b => productCorpus (rights b) (lefts b))

def generatedCorpus (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path)
    (bs : Corpus Boundary)
    (rights : (b : Boundary) → Corpus (Path (toState b) c))
    (lefts : (b : Boundary) → Corpus (Path a (toState b))) : Corpus (Path a c) where
  items := (pairCorpus bs rights lefts).items.map (g1_set_isomorphism g1).invFun
  nodup := (pairCorpus bs rights lefts).nodup.map (g1_set_isomorphism g1).invFun (by
    intro x y hxy h
    apply hxy
    have he := congrArg (g1_set_isomorphism g1).toFun h
    rw [(g1_set_isomorphism g1).right_inv, (g1_set_isomorphism g1).right_inv] at he
    exact he)
  complete := fun p => List.mem_map.mpr ⟨(g1_set_isomorphism g1).toFun p,
    (pairCorpus bs rights lefts).complete _, (g1_set_isomorphism g1).left_inv p⟩

/-- G1 and complete duplicate-free corpora derive reindexing of the independent list. -/
theorem independent_corpus_reindexing [DecidableEq (Path a c)]
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path)
    (global : Corpus (Path a c)) (bs : Corpus Boundary)
    (rights : (b : Boundary) → Corpus (Path (toState b) c))
    (lefts : (b : Boundary) → Corpus (Path a (toState b))) :
    global.items.Perm (generatedCorpus g1 bs rights lefts).items :=
  corpus_perm global (generatedCorpus g1 bs rights lefts)

def evaluated {A : Type} (C : AmpCarrier A) (e : Bool) (w : A) : A :=
  if e then w else C.zero

theorem evaluated_product {A : Type} (C : AmpCarrier A) (er el : Bool) (wr wl : A) :
    evaluated C (er && el) (C.mul wr wl) =
      C.mul (evaluated C er wr) (evaluated C el wl) := by
  cases er <;> cases el <;> simp only [Bool.and_self, Bool.false_and, Bool.true_and, evaluated, ↓reduceIte]
  · exact (C.zero_mul _).symm
  · exact (C.zero_mul _).symm
  · exact (C.mul_zero _).symm

/-- Reuses Omega's distributive finite-sum proofs on the dependent pair corpus. -/
theorem pair_sum_product {A : Type} (C : AmpCarrier A)
    (bs : Corpus Boundary)
    (rights : (b : Boundary) → Corpus (Path (toState b) c))
    (lefts : (b : Boundary) → Corpus (Path a (toState b)))
    (f : (b : Boundary) → Path (toState b) c → A)
    (g : (b : Boundary) → Path a (toState b) → A) :
    sum C (pairCorpus bs rights lefts).items (fun p => C.mul (f p.1 p.2.1) (g p.1 p.2.2)) =
      sum C bs.items (fun b => C.mul (sum C (rights b).items (f b))
        (sum C (lefts b).items (g b))) := by
  unfold pairCorpus sigmaCorpus sigmaItems
  rw [sum_flatMap]
  apply sum_congr
  intro b
  rw [sum_map]
  change sum C ((rights b).items.flatMap fun r => (lefts b).items.map fun l => (r,l)) _ = _
  rw [sum_flatMap, sum_mul]
  apply sum_congr
  intro r
  rw [sum_map, mul_sum]

/-- C1 / Theorem 1, with independent global enumeration and separate G2/G3. -/
theorem C1_evaluated_kernel_composition {A : Type} (C : AmpCarrier A)
    [DecidableEq (Path a c)]
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path)
    (global : Corpus (Path a c)) (bs : Corpus Boundary)
    (rights : (b : Boundary) → Corpus (Path (toState b) c))
    (lefts : (b : Boundary) → Corpus (Path a (toState b)))
    (wg : Path a c → A)
    (wr : (b : Boundary) → Path (toState b) c → A)
    (wl : (b : Boundary) → Path a (toState b) → A)
    (eg : Path a c → Bool)
    (er : (b : Boundary) → Path (toState b) c → Bool)
    (el : (b : Boundary) → Path a (toState b) → Bool)
    (g2 : ∀ b r l, wg (g1.concat (b := b) r l) = C.mul (wr b r) (wl b l))
    (g3 : ∀ b r l, eg (g1.concat (b := b) r l) = (er b r && el b l)) :
    sum C global.items (fun p => evaluated C (eg p) (wg p)) =
      sum C bs.items (fun b => C.mul
        (sum C (rights b).items (fun r => evaluated C (er b r) (wr b r)))
        (sum C (lefts b).items (fun l => evaluated C (el b l) (wl b l)))) := by
  rw [sum_perm C _ (independent_corpus_reindexing g1 global bs rights lefts)]
  change sum C ((pairCorpus bs rights lefts).items.map (g1_set_isomorphism g1).invFun) _ = _
  rw [sum_map]
  calc
    _ = sum C (pairCorpus bs rights lefts).items
        (fun p => C.mul (evaluated C (er p.1 p.2.1) (wr p.1 p.2.1))
          (evaluated C (el p.1 p.2.2) (wl p.1 p.2.2))) := by
      apply sum_congr
      intro ⟨b, r, l⟩
      change evaluated C (eg (g1.concat r l)) (wg (g1.concat r l)) = _
      rw [g2, g3]
      exact evaluated_product C _ _ _ _
    _ = _ := pair_sum_product C bs rights lefts
      (fun b r => evaluated C (er b r) (wr b r))
      (fun b l => evaluated C (el b l) (wl b l))


end Kernel

/-! Non-vacuity: two boundaries have different segment types and cardinalities. -/
namespace Example
inductive State where | start | first | second | finish
  deriving DecidableEq
abbrev toState : Bool → State | false => .first | true => .second
abbrev Path : State → State → Type
  | .start, .finish => Sum (Bool × Bool) Bool
  | .start, .first => Bool
  | .first, .finish => Bool
  | .start, .second => Unit
  | .second, .finish => Bool
  | _, _ => Empty

def g1 : G1_BoundarySliceDecomposition State Bool toState .start .finish Path where
  concat := fun {b} => match b with
    | false => fun r l => Sum.inl (r,l)
    | true => fun r _ => Sum.inr r
  split := fun p => match p with
    | Sum.inl (r,l) => ⟨false,r,l⟩
    | Sum.inr r => ⟨true,r,()⟩
  split_concat := by intro b r l; cases b <;> cases l <;> rfl
  concat_split := by intro p; cases p <;> rfl

def bools : Corpus Bool := ⟨[false,true],by decide,by intro x;cases x <;> decide⟩
def unit : Corpus Unit := ⟨[()],by decide,by intro x;cases x;decide⟩
def rights : (b : Bool) → Corpus (Path (toState b) .finish)
  | false => bools | true => bools
def lefts : (b : Bool) → Corpus (Path .start (toState b))
  | false => bools | true => unit
-- Deliberately shuffled, independently supplied, and not defined as generatedCorpus.
def global : Corpus (Path .start .finish) where
  items := [Sum.inr true, Sum.inl (false,true), Sum.inl (true,false),
    Sum.inr false, Sum.inl (false,false), Sum.inl (true,true)]
  nodup := by decide
  complete := by
    intro p
    cases p with
    | inl p => rcases p with ⟨r,l⟩; cases r <;> cases l <;> simp
    | inr r => cases r <;> simp

def wr : (b : Bool) → Path (toState b) .finish → Int
  | false => fun r => if r then 7 else 5
  | true => fun r => if r then 0 else 3
def wl : (b : Bool) → Path .start (toState b) → Int
  | false => fun l => if l then 3 else 2
  | true => fun _ => 1
def wg : Path .start .finish → Int
  | Sum.inl (r,l) => (if r then 7 else 5) * (if l then 3 else 2)
  | Sum.inr r => if r then 0 else 3

theorem example_g2 : ∀ b r l, wg (g1.concat (b:=b) r l) = wr b r * wl b l := by
  intro b r l; cases b <;> cases r <;> cases l <;> rfl

theorem example_reindexing : global.items.Perm (generatedCorpus g1 bools rights lefts).items :=
  independent_corpus_reindexing g1 global bools rights lefts

/-- Applies the general theorem, rather than reducing the example equality by decide. -/
theorem example_composition :
    sum intAmps global.items wg =
      sum intAmps bools.items (fun b =>
        (sum intAmps (rights b).items (wr b)) * (sum intAmps (lefts b).items (wl b))) :=
  C1_evaluated_kernel_composition intAmps g1 global bools rights lefts wg wr wl
    (fun _ => true) (fun _ _ => true) (fun _ _ => true) example_g2 (fun _ _ _ => rfl)

theorem example_total : sum intAmps global.items wg = 63 := rfl
end Example

#print axioms C1_evaluated_kernel_composition
#print axioms Example.example_composition
end WitnessedDifference.LggrIKernelComposition
