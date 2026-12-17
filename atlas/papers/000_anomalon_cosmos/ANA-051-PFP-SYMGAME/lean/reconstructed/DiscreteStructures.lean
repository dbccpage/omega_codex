/- ANA-051 slice 3: discrete structures. Mined: NormalForms.SignedEdge/
signedVal/sumSigned/sumSigned_append/walkHolonomy/SplitRetraction/
triangleBoundaryOfBoundary; SymbolGame.SignedEdge/diagonalRetraction/
towerEval/MSSNTower; Supplement.above_band_requests_retraction.
Exact integers, core only, AuthorityEffect: None. -/
namespace Ana051.Discrete
/-- Sign of a signed presentation entry. -/
inductive Sign where | pos | neg deriving DecidableEq, Repr
def Sign.val : Sign → Int | .pos => 1 | .neg => -1
def Sign.mul : Sign → Sign → Sign
  | .pos, s => s | .neg, .pos => .neg | .neg, .neg => .pos
theorem sign_mul_val (a b : Sign) : (a.mul b).val = a.val * b.val := by
  cases a <;> cases b <;> rfl
theorem sign_mul_assoc (a b c : Sign) :
    (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl
/-- Negation is an involution on signed values. -/
theorem neg_involution (x : Int) : -(-x) = x := Int.neg_neg x
theorem sign_flip_involution (s : Sign) :
    (s.mul .neg).mul .neg = s := by cases s <;> rfl
theorem foldl_add_seed (xs : List Int) (seed : Int) :
    xs.foldl (· + ·) seed = seed + xs.foldl (· + ·) 0 := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have hz : (0 : Int) + x = x := by omega
    rw [hz, ih (seed := x)]; omega
/-- A signed edge: endpoints plus a signed integer value. -/
structure SignedEdge (α : Type) where
  tail : α
  head : α
  sign : Sign
  magnitude : Nat
  deriving DecidableEq, Repr
def SignedEdge.signedVal {α : Type} (e : SignedEdge α) : Int :=
  e.sign.val * (e.magnitude : Int)
def sumSigned {α : Type} (edges : List (SignedEdge α)) : Int :=
  (edges.map SignedEdge.signedVal).foldl (· + ·) 0
theorem sumSigned_nil {α : Type} : sumSigned ([] : List (SignedEdge α)) = 0 := rfl
theorem sumSigned_cons {α : Type} (e : SignedEdge α) (es : List (SignedEdge α)) :
    sumSigned (e :: es) = e.signedVal + sumSigned es := by
  unfold sumSigned
  simp only [List.map_cons, List.foldl_cons]
  rw [foldl_add_seed]; simp
/-- Discrete cochain on a finite edge set: values on listed edges.
    Coboundary of a vertex function, evaluated edgewise. -/
structure Edge (α : Type) where
  tail : α
  head : α
  deriving DecidableEq, Repr
def coboundary {α : Type} (f : α → Int) (e : Edge α) : Int :=
  f e.head - f e.tail
theorem coboundary_const {α : Type} (c : Int) (e : Edge α) :
    coboundary (fun _ => c) e = 0 := by simp [coboundary]
theorem coboundary_add {α : Type} (f g : α → Int) (e : Edge α) :
    coboundary (fun v => f v + g v) e =
      coboundary f e + coboundary g e := by
  simp [coboundary]; omega
/-- Telescoping: coboundary sum around a vertex walk is endpoint
    difference; around a closed walk it is zero (boundary of boundary). -/
def walkSum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (f b - f a) + walkSum f (b :: rest)
theorem walkSum_telescope {α : Type} (f : α → Int) :
    ∀ (a : α) (rest : List α), walkSum f (a :: rest) =
      (match (a :: rest).getLast? with | some z => f z | none => f a) - f a := by
  intro a rest
  induction rest generalizing a with
  | nil => simp [walkSum]
  | cons b rest ih =>
    cases rest with
    | nil => simp [walkSum]
    | cons c rest =>
      have h := ih (a := b)
      have hlast : (a :: b :: c :: rest).getLast? = (b :: c :: rest).getLast? := rfl
      cases hg : (b :: c :: rest).getLast? with
      | none => simp at hg
      | some z =>
        rw [hg] at h
        simp only [walkSum] at h ⊢
        rw [hlast, hg]
        dsimp only at h ⊢
        omega
theorem closed_walk_coboundary_zero {α : Type} (f : α → Int) (a : α)
    (rest : List α) (h : (a :: rest).getLast? = some a) :
    walkSum f (a :: rest) = 0 := by
  rw [walkSum_telescope, h]; simp
/-- Holonomy of a walk: exact signed sum of increments; composition of
    walks adds holonomies, reversal negates. -/
def holonomy (steps : List Int) : Int := steps.foldl (· + ·) 0
theorem holonomy_nil : holonomy [] = 0 := rfl
theorem holonomy_cons (x : Int) (xs : List Int) :
    holonomy (x :: xs) = x + holonomy xs := by
  unfold holonomy
  simp only [List.foldl_cons]
  rw [foldl_add_seed]; simp
theorem holonomy_append (a b : List Int) :
    holonomy (a ++ b) = holonomy a + holonomy b := by
  induction a with
  | nil => simp [holonomy_nil]
  | cons x xs ih => simp [holonomy_cons, ih]; omega
theorem holonomy_neg_reverse (steps : List Int) :
    holonomy (steps.reverse.map (· * -1)) = - holonomy steps := by
  induction steps with
  | nil => rfl
  | cons x xs ih =>
    have hsplit : (x :: xs).reverse.map (· * -1) =
        xs.reverse.map (· * -1) ++ [x * -1] := by
      simp [List.reverse_cons]
    rw [hsplit, holonomy_append, ih, holonomy_cons]
    simp [holonomy_cons, holonomy_nil]; omega
/-- Flatness: zero holonomy is preserved under walk composition. -/
theorem holonomy_flat_compose {a b : List Int}
    (ha : holonomy a = 0) (hb : holonomy b = 0) :
    holonomy (a ++ b) = 0 := by rw [holonomy_append, ha, hb, Int.add_zero]
/-! ## Canonical retraction / section / lift-forget (single owner)
This module owns the one canonical pair of definitions used across the
kernel.  `TotalRetraction` is the total form (`down` defined everywhere);
`PartialRetraction` is the partial / lift-forget form (`forget` may refuse
with `none` off the image).  Legacy names `Retraction` (here and in
`NormalForms`) and `LiftForget` (in `SymbolGame`) are abbreviations for
these, not second definitions.  `GrammarRewriting.Section` is the strictly
stronger exact-image form and adapts into `PartialRetraction` there. -/
/-- Canonical TOTAL retraction (split idempotent): `down ∘ up = id`. -/
structure TotalRetraction (α β : Type) where
  up : α → β
  down : β → α
  retract_id : ∀ a, down (up a) = a
/-- Legacy alias: same definition, not a copy. -/
abbrev Retraction (α β : Type) := TotalRetraction α β
/-- Canonical PARTIAL retraction, a.k.a. lift/forget: `forget` refuses
    (`none`) where descent fails; it never invents a value. -/
structure PartialRetraction (α β : Type) where
  lift : α → β
  forget : β → Option α
  oldImage : ∀ x, forget (lift x) = some x
theorem TotalRetraction.up_injective {α β : Type} (r : TotalRetraction α β) :
    Function.Injective r.up := by
  intro a b h
  have := congrArg r.down h
  rwa [r.retract_id, r.retract_id] at this
theorem Retraction.up_injective {α β : Type} (r : Retraction α β) :
    Function.Injective r.up := TotalRetraction.up_injective r
theorem PartialRetraction.lift_injective {α β : Type}
    (v : PartialRetraction α β) : Function.Injective v.lift := by
  intro x y h
  have := congrArg v.forget h
  rw [v.oldImage x, v.oldImage y] at this
  exact Option.some.inj this
/-- The induced projection on the large side is idempotent. -/
def TotalRetraction.proj {α β : Type} (r : TotalRetraction α β) (b : β) : β :=
  r.up (r.down b)
def Retraction.proj {α β : Type} (r : Retraction α β) (b : β) : β := TotalRetraction.proj r b
theorem TotalRetraction.proj_idempotent {α β : Type} (r : TotalRetraction α β)
    (b : β) : r.proj (r.proj b) = r.proj b := by
  simp [TotalRetraction.proj, r.retract_id]
theorem Retraction.proj_idempotent {α β : Type} (r : Retraction α β)
    (b : β) : r.proj (r.proj b) = r.proj b := TotalRetraction.proj_idempotent r b
theorem TotalRetraction.proj_fixes_image {α β : Type} (r : TotalRetraction α β)
    (a : α) : r.proj (r.up a) = r.up a := by
  simp [TotalRetraction.proj, r.retract_id]
theorem Retraction.proj_fixes_image {α β : Type} (r : Retraction α β)
    (a : α) : r.proj (r.up a) = r.up a := TotalRetraction.proj_fixes_image r a
/-- Partial retraction onto the old image, refusing where descent fails. -/
def PartialRetraction.retract {α β : Type} (v : PartialRetraction α β)
    (y : β) : Option β := (v.forget y).map v.lift
theorem PartialRetraction.retract_lift {α β : Type}
    (v : PartialRetraction α β) (x : α) :
    v.retract (v.lift x) = some (v.lift x) := by
  unfold PartialRetraction.retract; rw [v.oldImage x]; rfl
theorem PartialRetraction.retract_idempotent {α β : Type}
    (v : PartialRetraction α β) (y : β) :
    (v.retract y).bind v.retract = v.retract y := by
  unfold PartialRetraction.retract
  cases h : v.forget y with
  | none => rfl
  | some x => simp [v.oldImage x]
/-! ### Adapters total ⇄ partial -/
/-- Every total retraction is a partial one that never refuses. -/
def TotalRetraction.toPartial {α β : Type} (r : TotalRetraction α β) :
    PartialRetraction α β where
  lift := r.up
  forget b := some (r.down b)
  oldImage x := by simp [r.retract_id]
theorem TotalRetraction.toPartial_never_none {α β : Type}
    (r : TotalRetraction α β) (b : β) : r.toPartial.forget b ≠ none := by
  simp [TotalRetraction.toPartial]
theorem TotalRetraction.toPartial_retract {α β : Type}
    (r : TotalRetraction α β) (b : β) :
    r.toPartial.retract b = some (r.proj b) := rfl
/-- A partial retraction becomes total only after an explicit default is
    supplied for the refusal case; the default is data, not discovered. -/
def PartialRetraction.toTotal {α β : Type} (v : PartialRetraction α β)
    (default : α) : TotalRetraction α β where
  up := v.lift
  down b := (v.forget b).getD default
  retract_id x := by rw [v.oldImage x]; rfl
theorem PartialRetraction.toTotal_down_of_forget {α β : Type}
    (v : PartialRetraction α β) (default : α) {b : β} {a : α}
    (h : v.forget b = some a) : (v.toTotal default).down b = a := by
  simp [PartialRetraction.toTotal, h]
theorem PartialRetraction.toTotal_down_of_none {α β : Type}
    (v : PartialRetraction α β) (default : α) {b : β}
    (h : v.forget b = none) : (v.toTotal default).down b = default := by
  simp [PartialRetraction.toTotal, h]
/-- The diagonal partial retraction: the canonical non-total example. -/
def diagonalPartial : PartialRetraction Nat (Nat × Nat) where
  lift n := (n, n)
  forget p := if p.1 = p.2 then some p.1 else none
  oldImage n := by simp
theorem diagonalPartial_nonDescent : diagonalPartial.forget (3, 5) = none := rfl
/-- Partial is strictly more general than total: the diagonal refuses at
    `(3,5)`, while every `toPartial` never refuses, so no total retraction
    adapts to it.  Totalising it requires choosing a default (above). -/
theorem diagonalPartial_not_total :
    ¬ ∃ r : TotalRetraction Nat (Nat × Nat), r.toPartial = diagonalPartial := by
  rintro ⟨r, hr⟩
  have h := congrArg (fun v : PartialRetraction Nat (Nat × Nat) => v.forget (3, 5)) hr
  simp [TotalRetraction.toPartial, diagonalPartial] at h
/-- Tower retraction: level-indexed retractions compose; retracting
    through two levels then re-embedding is idempotent at each stage. -/
structure TowerRetraction (α β γ : Type) where
  lower : Retraction α β
  upper : Retraction β γ
def TowerRetraction.total {α β γ : Type} (t : TowerRetraction α β γ) :
    Retraction α γ where
  up := t.upper.up ∘ t.lower.up
  down := t.lower.down ∘ t.upper.down
  retract_id := by
    intro a; simp [t.lower.retract_id, t.upper.retract_id]
theorem tower_total_proj_idempotent {α β γ : Type}
    (t : TowerRetraction α β γ) (c : γ) :
    t.total.proj (t.total.proj c) = t.total.proj c :=
  t.total.proj_idempotent c
end Ana051.Discrete
