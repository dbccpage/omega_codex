import Aleph.«1.1.0.0.127.OmegaOneHandoff»
import Aleph.«1.1.0.0.128.OmegaOnePaths»
import Aleph.«1.1.0.0.168.Succession»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/OmegaOneSubstitution.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Substitution along a witnessed renaming

Extends `OmegaOnePaths` with substitution along a renaming `σ : α → β` between
presentations of an agreed edge.

- When `σ` keeps the two endpoints distinct (`σ p.1 ≠ σ p.2`), `mark`, `edge`,
  `whole`, endpoint membership `a : End(e)`, path identities, path composition,
  the endpoint reading (and its two-sided inverse criterion), and the history
  reading (path distinctness and executable checker verdicts) all survive.
- When `σ` merges the two endpoints (`σ p.1 = σ p.2`), `mark`, `IsEnd`, and
  `ExactRoster` still hold, while `endpoint_distinctness` (and hence `edge` and
  `whole`), irreflexive crossings `IrreflAlong`, and the path checker fail.
-/
set_option autoImplicit false
namespace WitnessedDifference.OmegaOneSubstitution

open WitnessedDifference (FinitePath)
open WitnessedDifference.OmegaOneHandoff (Sheet Matches ExactRoster MarkTerms accepts edge_iff whole_iff)
open WitnessedDifference.OmegaOnePaths
  (IsEnd EndOf CategoryOn historyCategory endpointCategory forget single extend endpoint_reading_iff roundTrip)

/-! ## Part A: Parametric endpoint and path substitution -/

def IsEndOn {α : Type} (p : α × α) (x : α) : Prop := x = p.1 ∨ x = p.2
abbrev EndOn {α : Type} (p : α × α) := {x : α // IsEndOn p x}

def firstOn {α : Type} (p : α × α) : EndOn p := ⟨p.1, Or.inl rfl⟩
def secondOn {α : Type} (p : α × α) : EndOn p := ⟨p.2, Or.inr rfl⟩

def renamePair {α β : Type} (σ : α → β) (p : α × α) : β × β := (σ p.1, σ p.2)

theorem distinct_ends_on {α : Type} {p : α × α} (apart : p.1 ≠ p.2) :
    firstOn p ≠ secondOn p :=
  fun h => apart (congrArg Subtype.val h)

def mapEnd {α β : Type} (σ : α → β) (p : α × α) (x : EndOn p) : EndOn (renamePair σ p) :=
  ⟨σ x.val, x.property.imp (congrArg σ) (congrArg σ)⟩

theorem mapEnd_first {α β : Type} (σ : α → β) (p : α × α) :
    mapEnd σ p (firstOn p) = firstOn (renamePair σ p) := rfl

theorem mapEnd_second {α β : Type} (σ : α → β) (p : α × α) :
    mapEnd σ p (secondOn p) = secondOn (renamePair σ p) := rfl

theorem mapEnd_surjective {α β : Type} (σ : α → β) (p : α × α) :
    Function.Surjective (mapEnd σ p) := by
  intro y
  rcases y.property with h | h
  · exact ⟨firstOn p, Subtype.ext h.symm⟩
  · exact ⟨secondOn p, Subtype.ext h.symm⟩

theorem mapEnd_injective_iff {α β : Type} (σ : α → β) {p : α × α} (apart : p.1 ≠ p.2) :
    Function.Injective (mapEnd σ p) ↔ σ p.1 ≠ σ p.2 := by
  constructor
  · intro hinj hmerge
    have heq : mapEnd σ p (firstOn p) = mapEnd σ p (secondOn p) := Subtype.ext hmerge
    exact apart (congrArg Subtype.val (hinj heq))
  · intro hsep x y hxy
    have hv : σ x.val = σ y.val := congrArg Subtype.val hxy
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · exact Subtype.ext (hx.trans hy.symm)
    · rw [hx, hy] at hv
      exact False.elim (hsep hv)
    · rw [hx, hy] at hv
      exact False.elim (hsep hv.symm)
    · exact Subtype.ext (hx.trans hy.symm)

theorem isEndOn_rename_iff {α β : Type} (σ : α → β) (p : α × α) (y : β) :
    IsEndOn (renamePair σ p) y ↔ ∃ x : α, IsEndOn p x ∧ σ x = y := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨p.1, Or.inl rfl, rfl⟩
    · exact ⟨p.2, Or.inr rfl, rfl⟩
  · rintro ⟨x, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Computable inverse on renamed endpoints once the two target ends stay distinct. -/
def invEnd {α β : Type} [DecidableEq β] (σ : α → β) (p : α × α)
    (y : EndOn (renamePair σ p)) : EndOn p :=
  if y.val = σ p.1 then firstOn p else secondOn p

theorem invEnd_left {α β : Type} [DecidableEq β] (σ : α → β) {p : α × α}
    (hsep : σ p.1 ≠ σ p.2) (x : EndOn p) :
    invEnd σ p (mapEnd σ p x) = x := by
  rcases x with ⟨v, hv | hv⟩
  · subst hv
    exact if_pos rfl
  · subst hv
    exact if_neg (fun h => hsep h.symm)

theorem invEnd_right {α β : Type} [DecidableEq β] (σ : α → β) {p : α × α}
    (hsep : σ p.1 ≠ σ p.2) (y : EndOn (renamePair σ p)) :
    mapEnd σ p (invEnd σ p y) = y := by
  rcases y with ⟨w, hw | hw⟩
  · subst hw
    apply Subtype.ext
    exact congrArg (fun z : EndOn p => σ z.val) (if_pos (rfl : σ p.1 = σ p.1))
  · subst hw
    apply Subtype.ext
    exact congrArg (fun z : EndOn p => σ z.val) (if_neg (fun h => hsep h.symm))

/-- Irreflexive crossing step between the two distinct ends of a pair. -/
def IrreflAlong {α : Type} (p : α × α) (x y : EndOn p) : Prop :=
  ((x = firstOn p ∧ y = secondOn p) ∨ (x = secondOn p ∧ y = firstOn p)) ∧ x ≠ y

theorem irreflAlong_forward {α : Type} {p : α × α} (apart : p.1 ≠ p.2) :
    IrreflAlong p (firstOn p) (secondOn p) :=
  ⟨Or.inl ⟨rfl, rfl⟩, distinct_ends_on apart⟩

theorem irreflAlong_backward {α : Type} {p : α × α} (apart : p.1 ≠ p.2) :
    IrreflAlong p (secondOn p) (firstOn p) :=
  ⟨Or.inr ⟨rfl, rfl⟩, fun h => apart (congrArg Subtype.val h.symm)⟩

theorem irreflAlong_map {α β : Type} (σ : α → β) {p : α × α}
    (hsep : σ p.1 ≠ σ p.2) {x y : EndOn p} (h : IrreflAlong p x y) :
    IrreflAlong (renamePair σ p) (mapEnd σ p x) (mapEnd σ p y) := by
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
  · exact irreflAlong_forward hsep
  · exact irreflAlong_backward hsep

theorem irreflAlong_inv {α β : Type} [DecidableEq β] (σ : α → β) {p : α × α}
    (apart : p.1 ≠ p.2) (hsep : σ p.1 ≠ σ p.2)
    {x y : EndOn (renamePair σ p)} (h : IrreflAlong (renamePair σ p) x y) :
    IrreflAlong p (invEnd σ p x) (invEnd σ p y) := by
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
  · have h1 : invEnd σ p (firstOn (renamePair σ p)) = firstOn p :=
      invEnd_left σ hsep (firstOn p)
    have h2 : invEnd σ p (secondOn (renamePair σ p)) = secondOn p :=
      invEnd_left σ hsep (secondOn p)
    rw [h1, h2]
    exact irreflAlong_forward apart
  · have h1 : invEnd σ p (firstOn (renamePair σ p)) = firstOn p :=
      invEnd_left σ hsep (firstOn p)
    have h2 : invEnd σ p (secondOn (renamePair σ p)) = secondOn p :=
      invEnd_left σ hsep (secondOn p)
    rw [h1, h2]
    exact irreflAlong_backward apart

/-- Merging the two endpoints leaves `IrreflAlong` completely uninhabited. -/
theorem irreflAlong_empty_of_merge {α β : Type} (σ : α → β) {p : α × α}
    (hmerge : σ p.1 = σ p.2) (x y : EndOn (renamePair σ p)) :
    ¬ IrreflAlong (renamePair σ p) x y := by
  rintro ⟨_, hne⟩
  apply hne
  apply Subtype.ext
  rcases x.property with hx | hx <;> rcases y.property with hy | hy
  · exact hx.trans hy.symm
  · exact hx.trans (hmerge.trans hy.symm)
  · exact hx.trans (hmerge.symm.trans hy.symm)
  · exact hx.trans hy.symm

/-! ## General path transport and functoriality -/

def mapPath {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y) (hf : ∀ {x y : X}, R x y → S (f x) (f y)) :
    {x y : X} → FinitePath R x y → FinitePath S (f x) (f y)
  | _, _, .nil x => .nil (f x)
  | _, _, .cons step tail => .cons (hf step) (mapPath f hf tail)

theorem mapPath_nil {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y) (hf : ∀ {x y : X}, R x y → S (f x) (f y)) (x : X) :
    mapPath f hf (.nil x) = .nil (f x) := rfl

theorem mapPath_append {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y) (hf : ∀ {x y : X}, R x y → S (f x) (f y))
    {x y z : X} (p : FinitePath R x y) (q : FinitePath R y z) :
    mapPath f hf (p.append q) = (mapPath f hf p).append (mapPath f hf q) := by
  induction p with
  | nil _ => rfl
  | cons step tail ih => exact congrArg (FinitePath.cons (hf step)) (ih q)

theorem mapPath_id {X : Type} {R : X → X → Prop} {x y : X} (p : FinitePath R x y) :
    mapPath (R := R) (S := R) id (fun s => s) p = p := by
  induction p with
  | nil _ => rfl
  | cons step tail ih => exact congrArg (FinitePath.cons step) ih

theorem mapPath_comp {X Y Z : Type}
    {R : X → X → Prop} {S : Y → Y → Prop} {T : Z → Z → Prop}
    (f : X → Y) (hf : ∀ {x y : X}, R x y → S (f x) (f y))
    (g : Y → Z) (hg : ∀ {u v : Y}, S u v → T (g u) (g v))
    {x y : X} (p : FinitePath R x y) :
    mapPath g hg (mapPath f hf p) = mapPath (fun a => g (f a)) (fun s => hg (hf s)) p := by
  induction p with
  | nil _ => rfl
  | cons step tail ih => exact congrArg (FinitePath.cons (hg (hf step))) ih

theorem mapPath_eq_extend {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y) (hf : ∀ {x y : X}, R x y → S (f x) (f y))
    {x y : X} (p : FinitePath R x y) :
    mapPath f hf p = extend (historyCategory S) f (fun s => single (hf s)) p := by
  induction p with
  | nil _ => rfl
  | cons step tail ih =>
    change FinitePath.cons (hf step) (mapPath f hf tail) =
      FinitePath.cons (hf step) (extend (historyCategory S) f (fun s => single (hf s)) tail)
    exact congrArg (FinitePath.cons (hf step)) ih

/-- Vertex trace of a `FinitePath`, used to prove path injectivity without `HEq`. -/
def pathVertices {X : Type} {R : X → X → Prop} : {x y : X} → FinitePath R x y → List X
  | _, _, .nil x => [x]
  | _, _, .cons (a := a) _ tail => a :: pathVertices tail

theorem pathVertices_head {X : Type} {R : X → X → Prop} {x y : X} (p : FinitePath R x y) :
    ∃ rest : List X, pathVertices p = x :: rest := by
  cases p with
  | nil _ => exact ⟨[], rfl⟩
  | cons _ tail => exact ⟨pathVertices tail, rfl⟩

theorem pathVertices_mapPath {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y) (hf : ∀ {x y : X}, R x y → S (f x) (f y))
    {x y : X} (p : FinitePath R x y) :
    pathVertices (mapPath f hf p) = (pathVertices p).map f := by
  induction p with
  | nil _ => rfl
  | cons _ tail ih => exact congrArg (List.cons _) ih

theorem pathVertices_injective {X : Type} {R : X → X → Prop} :
    ∀ {x y : X} (p q : FinitePath R x y), pathVertices p = pathVertices q → p = q
  | _, _, .nil _, .nil _, _ => rfl
  | _, _, .nil _, .cons _ tail, h => by
    obtain ⟨rest, hrest⟩ := pathVertices_head tail
    rw [pathVertices, pathVertices, hrest] at h
    cases h
  | _, _, .cons _ tail, .nil _, h => by
    obtain ⟨rest, hrest⟩ := pathVertices_head tail
    rw [pathVertices, pathVertices, hrest] at h
    cases h
  | _, _, .cons (b := b₁) _ t₁, .cons (b := b₂) _ t₂, h => by
    have htail : pathVertices t₁ = pathVertices t₂ := (List.cons.inj h).2
    obtain ⟨r₁, hr₁⟩ := pathVertices_head t₁
    obtain ⟨r₂, hr₂⟩ := pathVertices_head t₂
    rw [hr₁, hr₂] at htail
    have hb : b₁ = b₂ := (List.cons.inj htail).1
    subst hb
    have hteq : t₁ = t₂ := pathVertices_injective t₁ t₂ (by rw [hr₁, hr₂]; exact htail)
    subst hteq
    rfl

private theorem list_map_inj {X Y : Type} {f : X → Y} (hinj : Function.Injective f) :
    ∀ {xs ys : List X}, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | x :: xs, y :: ys, h => by
    have hcons := List.cons.inj h
    have hxy : x = y := hinj hcons.1
    have hrest : xs = ys := list_map_inj hinj hcons.2
    subst hxy
    subst hrest
    rfl

/-- History reading survives: an injective vertex map reflects path equality. -/
theorem mapPath_injective {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y) (hf : ∀ {x y : X}, R x y → S (f x) (f y))
    (hinj : Function.Injective f) {x y : X} (p q : FinitePath R x y) :
    mapPath f hf p = mapPath f hf q ↔ p = q := by
  constructor
  · intro heq
    apply pathVertices_injective
    apply list_map_inj hinj
    rw [← pathVertices_mapPath f hf p, ← pathVertices_mapPath f hf q, heq]
  · exact congrArg (mapPath f hf)

/-- Endpoint reading survives: reachability is equivalent across any non-merging renaming. -/
theorem mapEndpoint_iff {α β : Type} [DecidableEq β] (σ : α → β) {p : α × α}
    (apart : p.1 ≠ p.2) (hsep : σ p.1 ≠ σ p.2) (x y : EndOn p) :
    (endpointCategory (IrreflAlong p)).Hom x y ↔
      (endpointCategory (IrreflAlong (renamePair σ p))).Hom (mapEnd σ p x) (mapEnd σ p y) := by
  constructor
  · rintro ⟨w⟩
    exact ⟨mapPath (mapEnd σ p) (irreflAlong_map σ hsep) w⟩
  · rintro ⟨w⟩
    have w' := mapPath (invEnd σ p) (irreflAlong_inv σ apart hsep) w
    rw [invEnd_left σ hsep x, invEnd_left σ hsep y] at w'
    exact ⟨w'⟩

/-- The two-sided inverse criterion transfers unchanged under swapping/renaming the two ends. -/
theorem endpoint_reading_pullback_iff {Y : Type} (C : CategoryOn Y)
    (obj : Bool → Y) (out : C.Hom (obj false) (obj true)) (back : C.Hom (obj true) (obj false)) :
    (∃ E : (i j : Bool) → C.Hom (obj i) (obj j),
      (∀ i, E i i = C.id (obj i)) ∧ E false true = out ∧ E true false = back ∧
      ∀ i j k, C.comp (E i j) (E j k) = E i k) ↔
    (∃ E' : (i j : Bool) → C.Hom (obj (!i)) (obj (!j)),
      (∀ i, E' i i = C.id (obj (!i))) ∧ E' false true = back ∧ E' true false = out ∧
      ∀ i j k, C.comp (E' i j) (E' j k) = E' i k) := by
  constructor
  · intro h
    have ⟨h₀, h₁⟩ := (endpoint_reading_iff C obj out back).mp h
    exact (endpoint_reading_iff C (fun i => obj (!i)) back out).mpr ⟨h₁, h₀⟩
  · intro h
    have ⟨h₁, h₀⟩ := (endpoint_reading_iff C (fun i => obj (!i)) back out).mp h
    exact (endpoint_reading_iff C obj out back).mpr ⟨h₀, h₁⟩

/-- History and endpoint verdicts both survive a non-merging renaming on the round trip. -/
theorem renamed_roundTrip_readings {α β : Type} (σ : α → β) {p : α × α}
    (apart : p.1 ≠ p.2) (hsep : σ p.1 ≠ σ p.2) :
    let rt := roundTrip (irreflAlong_forward apart) (irreflAlong_backward apart)
    let mapped := mapPath (mapEnd σ p) (irreflAlong_map σ hsep) rt
    mapped ≠ FinitePath.nil (firstOn (renamePair σ p)) ∧
    forget mapped = forget (R := IrreflAlong (renamePair σ p)) (.nil (firstOn (renamePair σ p))) := by
  constructor
  · intro h
    cases h
  · rfl

/-! ## Part B: Sheet-level substitution on `OmegaOneHandoff.Sheet` -/

def renameSheet (σ : Nat → Nat) (s : Sheet) : Sheet :=
  { s with
    edge := s.edge.map (renamePair σ)
    roster := s.roster.map (List.map σ) }

/-- `mark` depends only on `scope` and `frame`, so it survives every renaming,
even one that merges the two endpoints. -/
theorem rename_mark_preserved (σ : Nat → Nat) (l r : Sheet) :
    accepts .mark (renameSheet σ l) (renameSheet σ r) = accepts .mark l r := rfl

theorem matches_map (σ : Nat → Nat) {p q : Nat × Nat} (h : Matches p q) :
    Matches (renamePair σ p) (renamePair σ q) := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨congrArg σ ha, congrArg σ hb⟩
  · exact Or.inr ⟨congrArg σ ha, congrArg σ hb⟩

theorem exactRoster_map (σ : Nat → Nat) {p : Nat × Nat} {rows : List Nat}
    (h : ExactRoster p rows) : ExactRoster (renamePair σ p) (rows.map σ) := by
  rcases h with ⟨h1, h2, hall⟩
  refine ⟨List.mem_map_of_mem h1, List.mem_map_of_mem h2, ?_⟩
  intro k hk
  rcases List.mem_map.mp hk with ⟨x, hx, rfl⟩
  exact (hall x hx).imp (congrArg σ) (congrArg σ)

private theorem matches_neq_map (σ : Nat → Nat) {p q : Nat × Nat} (h : Matches p q) :
    σ p.1 ≠ σ p.2 → σ q.1 ≠ σ q.2 := by
  intro hsep
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb]; exact hsep
  · rw [← ha, ← hb]; exact fun heq => hsep heq.symm

/-- On an accepted edge sheet pair, renaming preserves `edge` iff it keeps the two ends distinct. -/
theorem rename_edge_iff {l r : Sheet} {p : Nat × Nat}
    (h : accepts .edge l r = true) (hl : l.edge = some p) (σ : Nat → Nat) :
    accepts .edge (renameSheet σ l) (renameSheet σ r) = true ↔ σ p.1 ≠ σ p.2 := by
  obtain ⟨hmark, p', q, hl', hr', _, _, hmatch⟩ := (edge_iff l r).mp h
  have hp : p' = p := Option.some.inj (hl'.symm.trans hl)
  subst p'
  rw [edge_iff]
  constructor
  · rintro ⟨_, p₂, _, hl₂, _, hneq₂, _, _⟩
    have hp2 : p₂ = renamePair σ p := by
      simp [renameSheet, hl] at hl₂
      exact hl₂.symm
    subst p₂
    exact hneq₂
  · intro hsep
    refine ⟨hmark, renamePair σ p, renamePair σ q, ?_, ?_, hsep,
      matches_neq_map σ hmatch hsep, matches_map σ hmatch⟩
    · simp [renameSheet, hl]
    · simp [renameSheet, hr']

/-- On an accepted `whole` sheet pair, renaming preserves `whole` iff it keeps the two ends distinct. -/
theorem rename_whole_iff {l r : Sheet} {p : Nat × Nat} {ls rs : List Nat}
    (h : accepts .whole l r = true) (hl : l.edge = some p)
    (hls : l.roster = some ls) (hrs : r.roster = some rs) (σ : Nat → Nat) :
    accepts .whole (renameSheet σ l) (renameSheet σ r) = true ↔ σ p.1 ≠ σ p.2 := by
  obtain ⟨hmark, p', q, hl', hr', _, _, hmatch, hrl, hrr⟩ := (whole_iff l r hls hrs).mp h
  have hp : p' = p := Option.some.inj (hl'.symm.trans hl)
  subst p'
  have hls' : (renameSheet σ l).roster = some (ls.map σ) := by simp [renameSheet, hls]
  have hrs' : (renameSheet σ r).roster = some (rs.map σ) := by simp [renameSheet, hrs]
  rw [whole_iff _ _ hls' hrs']
  constructor
  · rintro ⟨_, p₂, _, hl₂, _, hneq₂, _, _, _, _⟩
    have hp2 : p₂ = renamePair σ p := by
      simp [renameSheet, hl] at hl₂
      exact hl₂.symm
    subst p₂
    exact hneq₂
  · intro hsep
    refine ⟨hmark, renamePair σ p, renamePair σ q, ?_, ?_, hsep,
      matches_neq_map σ hmatch hsep, matches_map σ hmatch,
      exactRoster_map σ hrl, exactRoster_map σ hrr⟩
    · simp [renameSheet, hl]
    · simp [renameSheet, hr']

/-! ## Part C: Executable path checker invariance and typed failure localization -/

structure PathReading where
  start : Nat
  finish : Nat
  crossings : Nat
  deriving Repr, DecidableEq

def scanPath (p : Nat × Nat) (current count : Nat) : List Nat → Option (Nat × Nat)
  | [] => some (current, count)
  | x :: xs =>
    let expected := if current = p.1 then p.2 else p.1
    if x = expected then scanPath p x (count + 1) xs else none

def readPath (p : Nat × Nat) : List Nat → Option PathReading
  | [] => none
  | x :: xs =>
    if x = p.1 ∨ x = p.2 then
      match scanPath p x 0 xs with
      | some (last, count) => some ⟨x, last, count⟩
      | none => none
    else
      none

def pathVerdict (l r : Sheet) (history : Bool) (xs ys : List Nat) : Char :=
  if accepts .edge l r then
    match l.edge with
    | none => 'r'
    | some p =>
      match readPath p xs, readPath p ys with
      | some a, some b =>
        if a.start != b.start || a.finish != b.finish then 'r'
        else if history && a.crossings != b.crossings then 'd'
        else 'e'
      | _, _ => 'r'
  else 'r'

private theorem scanPath_map (σ : Nat → Nat) {p : Nat × Nat} (apart : p.1 ≠ p.2)
    (hsep : σ p.1 ≠ σ p.2) :
    ∀ (xs : List Nat) (cur cnt : Nat), IsEnd p cur →
      (∀ v ∈ xs, IsEnd p v) →
      scanPath (renamePair σ p) (σ cur) cnt (xs.map σ) =
        (scanPath p cur cnt xs).map (fun r => (σ r.1, r.2))
  | [], _, _, _, _ => rfl
  | x :: xs, cur, cnt, hcur, hall => by
    have hx : IsEnd p x := hall x (List.mem_cons_self ..)
    have hxs : ∀ v ∈ xs, IsEnd p v := fun v hv => hall v (List.mem_cons_of_mem _ hv)
    rcases hcur with rfl | rfl <;> rcases hx with rfl | rfl
    · simp only [List.map_cons, scanPath, renamePair, ↓reduceIte, apart, hsep, Option.map]
    · simp only [List.map_cons, scanPath, renamePair, ↓reduceIte]
      exact scanPath_map σ apart hsep xs p.2 (cnt + 1) (Or.inr rfl) hxs
    · have h1 : p.2 ≠ p.1 := fun h => apart h.symm
      have h2 : σ p.2 ≠ σ p.1 := fun h => hsep h.symm
      simp only [List.map_cons, scanPath, renamePair, h1, h2, ↓reduceIte]
      exact scanPath_map σ apart hsep xs p.1 (cnt + 1) (Or.inl rfl) hxs
    · have h1 : p.2 ≠ p.1 := fun h => apart h.symm
      have h2 : σ p.2 ≠ σ p.1 := fun h => hsep h.symm
      simp only [List.map_cons, scanPath, renamePair, h1, h2, ↓reduceIte, Option.map]

theorem readPath_map (σ : Nat → Nat) {p : Nat × Nat} (apart : p.1 ≠ p.2)
    (hsep : σ p.1 ≠ σ p.2) (xs : List Nat) (hall : ∀ v ∈ xs, IsEnd p v) :
    readPath (renamePair σ p) (xs.map σ) =
      (readPath p xs).map (fun rd => ⟨σ rd.start, σ rd.finish, rd.crossings⟩) := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    have hx : x = p.1 ∨ x = p.2 := hall x (List.mem_cons_self ..)
    have hrest : ∀ v ∈ rest, IsEnd p v := fun v hv => hall v (List.mem_cons_of_mem _ hv)
    have hx' : σ x = (renamePair σ p).1 ∨ σ x = (renamePair σ p).2 :=
      hx.imp (congrArg σ) (congrArg σ)
    simp only [List.map_cons, readPath, hx, hx', ↓reduceIte]
    rw [scanPath_map σ apart hsep rest x 0 hx hrest]
    cases scanPath p x 0 rest with
    | none => rfl
    | some pair => rfl

private theorem scanPath_last_isEnd {p : Nat × Nat} :
    ∀ {xs : List Nat} {cur cnt last finalCnt : Nat},
      IsEnd p cur → scanPath p cur cnt xs = some (last, finalCnt) → IsEnd p last
  | [], cur, _, last, _, hcur, h => by
    simp only [scanPath, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hcur
  | x :: xs, cur, cnt, last, finalCnt, _, h => by
    cases decEq cur p.1 with
    | isTrue hc =>
      simp only [scanPath, hc, ↓reduceIte] at h
      cases decEq x p.2 with
      | isTrue hx =>
        simp only [hx, ↓reduceIte] at h
        exact scanPath_last_isEnd (Or.inr rfl) h
      | isFalse hx =>
        simp only [hx, ↓reduceIte] at h
        cases h
    | isFalse hc =>
      simp only [scanPath, hc, ↓reduceIte] at h
      cases decEq x p.1 with
      | isTrue hx =>
        simp only [hx, ↓reduceIte] at h
        exact scanPath_last_isEnd (Or.inl rfl) h
      | isFalse hx =>
        simp only [hx, ↓reduceIte] at h
        cases h

private theorem readPath_ends_isEnd {p : Nat × Nat} {xs : List Nat} {rd : PathReading}
    (h : readPath p xs = some rd) : IsEnd p rd.start ∧ IsEnd p rd.finish := by
  cases xs with
  | nil => simp [readPath] at h
  | cons x rest =>
    cases (inferInstance : Decidable (x = p.1 ∨ x = p.2)) with
    | isTrue hx =>
      simp only [readPath, hx, ↓reduceIte] at h
      cases hscan : scanPath p x 0 rest with
      | none =>
        rw [hscan] at h
        cases h
      | some pair =>
        rw [hscan] at h
        cases h
        exact ⟨hx, scanPath_last_isEnd hx hscan⟩
    | isFalse hx =>
      simp only [readPath, hx, ↓reduceIte] at h
      cases h

private theorem nat_beq_true (a : Nat) : (a == a) = true := by
  change decide (a = a) = true
  exact decide_eq_true rfl

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  change decide (a = b) = false
  exact decide_eq_false h

private theorem σ_eq_iff_on_ends (σ : Nat → Nat) {p : Nat × Nat} (hsep : σ p.1 ≠ σ p.2)
    {a b : Nat} (ha : IsEnd p a) (hb : IsEnd p b) :
    (σ a == σ b) = (a == b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [nat_beq_true, nat_beq_true]
  · rw [nat_beq_false hsep, nat_beq_false (fun h => hsep (congrArg σ h))]
  · rw [nat_beq_false (fun h => hsep h.symm), nat_beq_false (fun h => hsep (congrArg σ h.symm))]
  · rw [nat_beq_true, nat_beq_true]

/-- Universal checker invariance: for every accepted edge pair, every non-merging
renaming, both readings, and every pair of vertex lists over the licensed endpoints,
the executable path comparison verdict is preserved identically. -/
theorem verdict_invariant_under_rename {l r : Sheet} {p : Nat × Nat}
    (h : accepts .edge l r = true) (hl : l.edge = some p)
    (σ : Nat → Nat) (hsep : σ p.1 ≠ σ p.2) (hist : Bool)
    (xs ys : List Nat) (hxs : ∀ v ∈ xs, IsEnd p v) (hys : ∀ v ∈ ys, IsEnd p v) :
    pathVerdict (renameSheet σ l) (renameSheet σ r) hist (xs.map σ) (ys.map σ) =
      pathVerdict l r hist xs ys := by
  obtain ⟨_, p', _, hl', _, apart, _, _⟩ := (edge_iff l r).mp h
  have hp : p' = p := Option.some.inj (hl'.symm.trans hl)
  subst p'
  have h' : accepts .edge (renameSheet σ l) (renameSheet σ r) = true :=
    (rename_edge_iff h hl σ).mpr hsep
  have hl_ren : (renameSheet σ l).edge = some (renamePair σ p) := by simp [renameSheet, hl]
  simp only [pathVerdict, h, h', hl, hl_ren, ↓reduceIte]
  rw [readPath_map σ apart hsep xs hxs, readPath_map σ apart hsep ys hys]
  cases hx : readPath p xs with
  | none => rfl
  | some a =>
    cases hy : readPath p ys with
    | none => rfl
    | some b =>
      obtain ⟨has, haf⟩ := readPath_ends_isEnd hx
      obtain ⟨hbs, hbf⟩ := readPath_ends_isEnd hy
      have hs : (σ a.start != σ b.start) = (a.start != b.start) :=
        congrArg Bool.not (σ_eq_iff_on_ends σ hsep has hbs)
      have hf : (σ a.finish != σ b.finish) = (a.finish != b.finish) :=
        congrArg Bool.not (σ_eq_iff_on_ends σ hsep haf hbf)
      change (if ((σ a.start != σ b.start) || (σ a.finish != σ b.finish)) = true then 'r'
        else if (hist && a.crossings != b.crossings) = true then 'd' else 'e') =
        (if ((a.start != b.start) || (a.finish != b.finish)) = true then 'r'
        else if (hist && a.crossings != b.crossings) = true then 'd' else 'e')
      rw [hs, hf]

/-- Exact failure diagnosis when a renaming merges the two ends (`σ p.1 = σ p.2`):
`mark` and endpoint membership survive, while `edge`, endpoint distinctness,
`IrreflAlong`, and `pathVerdict` all fail. -/
theorem merging_rename_failure_diagnosis {l r : Sheet} {p : Nat × Nat}
    (h : accepts .edge l r = true) (hl : l.edge = some p)
    (σ : Nat → Nat) (hmerge : σ p.1 = σ p.2) (hist : Bool) (xs ys : List Nat) :
    accepts .mark (renameSheet σ l) (renameSheet σ r) = true ∧
    (∀ n, IsEnd p n → IsEnd (renamePair σ p) (σ n)) ∧
    accepts .edge (renameSheet σ l) (renameSheet σ r) = false ∧
    firstOn (renamePair σ p) = secondOn (renamePair σ p) ∧
    (∀ x y : EndOn (renamePair σ p), ¬ IrreflAlong (renamePair σ p) x y) ∧
    pathVerdict (renameSheet σ l) (renameSheet σ r) hist (xs.map σ) (ys.map σ) = 'r' := by
  obtain ⟨hmark, _, _, _, _, _, _, _⟩ := (edge_iff l r).mp h
  have hmark_true : accepts .mark (renameSheet σ l) (renameSheet σ r) = true := by
    rw [rename_mark_preserved]
    simp [accepts, hmark]
  have hedge_false : accepts .edge (renameSheet σ l) (renameSheet σ r) = false := by
    cases hb : accepts .edge (renameSheet σ l) (renameSheet σ r) with
    | false => rfl
    | true => exact False.elim (((rename_edge_iff h hl σ).mp hb) hmerge)
  refine ⟨hmark_true, fun _ hn => hn.imp (congrArg σ) (congrArg σ), hedge_false,
    Subtype.ext hmerge, irreflAlong_empty_of_merge σ hmerge, ?_⟩
  simp [pathVerdict, hedge_false]

/-! ## Structured substitution diagnosis (for differential replay with `omega_subst.py`) -/

inductive SubstFailure where
  | none
  | sourceEdge
  | missingRenamingEntry
  | renamingSheetMismatch
  | endpointDistinctness
  | readingOmitted
  | leftPathSteps
  | rightPathSteps
  | pathNotParallel
  deriving Repr, DecidableEq

def lookupRename : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: rest, target => if k = target then some v else lookupRename rest target

def checkStepDistinct (p : Nat × Nat) (xs : List Nat) : Bool :=
  match xs with
  | [] => false
  | x :: rest =>
    decide (x = p.1 ∨ x = p.2) && go x rest
where
  go (prev : Nat) : List Nat → Bool
    | [] => true
    | y :: ys => decide ((y = p.1 ∨ y = p.2) ∧ prev ≠ y) && go y ys

def diagnoseSubst (l r : Sheet) (tblL tblR : List (Nat × Nat))
    (reading : Option Bool) (xs ys : List Nat) : Char × SubstFailure :=
  if !accepts .edge l r then
    ('r', .sourceEdge)
  else
    match l.edge with
    | none => ('r', .sourceEdge)
    | some p =>
      match lookupRename tblL p.1, lookupRename tblL p.2,
            lookupRename tblR p.1, lookupRename tblR p.2 with
      | some aL, some bL, some aR, some bR =>
        if aL != aR || bL != bR || tblL != tblR then
          ('r', .renamingSheetMismatch)
        else if aL == bL then
          ('r', .endpointDistinctness)
        else
          match reading with
          | none => ('r', .readingOmitted)
          | some hist =>
            let σ (n : Nat) : Nat := if n = p.1 then aL else if n = p.2 then bL else n
            let p' := (aL, bL)
            let validL := checkStepDistinct p xs && checkStepDistinct p' (xs.map σ)
            if !validL then
              ('r', .leftPathSteps)
            else
              let validR := checkStepDistinct p ys && checkStepDistinct p' (ys.map σ)
              if !validR then
                ('r', .rightPathSteps)
              else
                match readPath p' (xs.map σ), readPath p' (ys.map σ) with
                | some ra, some rb =>
                  if ra.start != rb.start || ra.finish != rb.finish then
                    ('r', .pathNotParallel)
                  else if hist && ra.crossings != rb.crossings then
                    ('d', .none)
                  else
                    ('e', .none)
                | _, _ => ('r', .leftPathSteps)
      | _, _, _, _ => ('r', .missingRenamingEntry)

/-! ## Part D: Concrete `Nat → String` witnesses (`3,8 ↦ "a","b"` and `3,8 ↦ "a","a"`) -/

def renameAB (n : Nat) : String :=
  if n = 3 then "a" else if n = 8 then "b" else "other"

def renameAA (_ : Nat) : String := "a"

theorem witness_38_to_ab :
    let p : Nat × Nat := (3, 8)
    let p' := renamePair renameAB p
    let apart : p.1 ≠ p.2 := by decide
    let hsep : renameAB p.1 ≠ renameAB p.2 := by decide
    p' = ("a", "b") ∧
    IsEndOn p' "a" ∧ IsEndOn p' "b" ∧ ¬ IsEndOn p' "c" ∧
    firstOn p' ≠ secondOn p' ∧
    (let rt := roundTrip (irreflAlong_forward apart) (irreflAlong_backward apart)
     let mapped := mapPath (mapEnd renameAB p) (irreflAlong_map renameAB hsep) rt
     mapped ≠ FinitePath.nil (firstOn p') ∧
     forget mapped = forget (R := IrreflAlong p') (.nil (firstOn p'))) := by
  refine ⟨rfl, Or.inl rfl, Or.inr rfl, ?_, distinct_ends_on (by decide),
    renamed_roundTrip_readings renameAB (by decide) (by decide)⟩
  rintro (h | h)
  · exact (by decide : ("c" : String) ≠ "a") h
  · exact (by decide : ("c" : String) ≠ "b") h

theorem witness_38_to_aa_merge :
    let p : Nat × Nat := (3, 8)
    let p' := renamePair renameAA p
    p' = ("a", "a") ∧
    IsEndOn p' "a" ∧
    firstOn p' = secondOn p' ∧
    (∀ x y : EndOn p', ¬ IrreflAlong p' x y) :=
  ⟨rfl, Or.inl rfl, rfl, irreflAlong_empty_of_merge renameAA rfl⟩

theorem lookupRename_some_mem :
    ∀ {tbl : List (Nat × Nat)} {k v : Nat}, lookupRename tbl k = some v → (k, v) ∈ tbl
  | [], _, _, h => by cases h
  | (a, b) :: rest, k, v, h => by
      dsimp [lookupRename] at h
      by_cases hk : a = k
      · rw [if_pos hk] at h
        cases h
        subst hk
        exact List.Mem.head _
      · rw [if_neg hk] at h
        exact List.Mem.tail _ (lookupRename_some_mem h)

private theorem checkStepDistinct_go_isEnd (p : Nat × Nat) :
    ∀ (prev : Nat) (xs : List Nat),
      checkStepDistinct.go p prev xs = true → ∀ v ∈ xs, IsEnd p v
  | _, [], _ => fun _ hv => by cases hv
  | prev, y :: ys, h => by
      simp only [checkStepDistinct.go, Bool.and_eq_true, decide_eq_true_eq] at h
      intro v hv
      cases hv with
      | head => exact h.1.1
      | tail _ hv' => exact checkStepDistinct_go_isEnd p y ys h.2 v hv'

theorem checkStepDistinct_isEnd {p : Nat × Nat} {xs : List Nat}
    (h : checkStepDistinct p xs = true) : ∀ v ∈ xs, IsEnd p v := by
  cases xs with
  | nil => simp [checkStepDistinct] at h
  | cons x rest =>
      simp only [checkStepDistinct, Bool.and_eq_true, decide_eq_true_eq] at h
      intro v hv
      cases hv with
      | head => exact h.1
      | tail _ hv' => exact checkStepDistinct_go_isEnd p x rest h.2 v hv'

private theorem checkStepDistinct_go_iff_scanPath_isSome {p : Nat × Nat} (apart : p.1 ≠ p.2) :
    ∀ (rest : List Nat) (cur cnt : Nat), IsEnd p cur →
      (checkStepDistinct.go p cur rest = true ↔ (scanPath p cur cnt rest).isSome = true)
  | [], _, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | y :: ys, cur, cnt, hcur => by
      rcases hcur with rfl | rfl
      · dsimp only [checkStepDistinct.go, scanPath]
        rw [if_pos rfl]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        by_cases hy : y = p.2
        · subst hy
          rw [if_pos rfl]
          have h1 : (p.2 = p.1 ∨ p.2 = p.2) ∧ p.1 ≠ p.2 := ⟨Or.inr rfl, apart⟩
          rw [iff_true_intro h1, true_and]
          exact checkStepDistinct_go_iff_scanPath_isSome apart ys p.2 (cnt + 1) (Or.inr rfl)
        · have hnot : ¬ ((y = p.1 ∨ y = p.2) ∧ p.1 ≠ y) := by
            rintro ⟨h1 | h2, hne⟩
            · exact hne h1.symm
            · exact hy h2
          rw [if_neg hy, iff_false_intro hnot, false_and]
          constructor <;> intro bad <;> cases bad
      · have hne21 : p.2 ≠ p.1 := fun h => apart h.symm
        dsimp only [checkStepDistinct.go, scanPath]
        rw [if_neg hne21]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        by_cases hy : y = p.1
        · subst hy
          rw [if_pos rfl]
          have h1 : (p.1 = p.1 ∨ p.1 = p.2) ∧ p.2 ≠ p.1 := ⟨Or.inl rfl, hne21⟩
          rw [iff_true_intro h1, true_and]
          exact checkStepDistinct_go_iff_scanPath_isSome apart ys p.1 (cnt + 1) (Or.inl rfl)
        · have hnot : ¬ ((y = p.1 ∨ y = p.2) ∧ p.2 ≠ y) := by
            rintro ⟨h1 | h2, hne⟩
            · exact hy h1
            · exact hne h2.symm
          rw [if_neg hy, iff_false_intro hnot, false_and]
          constructor <;> intro bad <;> cases bad

theorem checkStepDistinct_iff_readPath_isSome {p : Nat × Nat} (apart : p.1 ≠ p.2)
    (xs : List Nat) :
    checkStepDistinct p xs = true ↔ (readPath p xs).isSome = true := by
  cases xs with
  | nil => simp [checkStepDistinct, readPath]
  | cons x rest =>
      by_cases hx : x = p.1 ∨ x = p.2
      · simp only [checkStepDistinct, readPath, hx, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq, true_and]
        have hgo := checkStepDistinct_go_iff_scanPath_isSome apart rest x 0 hx
        cases hscan : scanPath p x 0 rest with
        | none =>
            rw [hscan] at hgo
            simpa using hgo
        | some pair =>
            rw [hscan] at hgo
            simpa using hgo
      · simp only [checkStepDistinct, readPath, hx, ↓reduceIte, decide_false, Bool.false_and]
        constructor <;> intro bad <;> cases bad

theorem diagnoseSubst_none_agrees_with_pathVerdict
    {l r : Sheet} {tblL tblR : List (Nat × Nat)} {hist : Bool}
    {xs ys : List Nat} {ch : Char}
    (h : diagnoseSubst l r tblL tblR (some hist) xs ys = (ch, .none)) :
    accepts .edge l r = true ∧
      ∃ p aL bL,
        l.edge = some p ∧
        lookupRename tblL p.1 = some aL ∧
        lookupRename tblL p.2 = some bL ∧
        tblL = tblR ∧
        aL ≠ bL ∧
        let σ : Nat → Nat := fun n => if n = p.1 then aL else if n = p.2 then bL else n
        ch = pathVerdict (renameSheet σ l) (renameSheet σ r) hist (xs.map σ) (ys.map σ) ∧
        ch = pathVerdict l r hist xs ys := by
  unfold diagnoseSubst at h
  cases he : accepts .edge l r with
  | false =>
      simp [he] at h
  | true =>
      simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hl : l.edge with
      | none =>
          rw [hl] at h
          simp at h
      | some p =>
          rw [hl] at h
          dsimp at h
          cases h1 : lookupRename tblL p.1 with
          | none => rw [h1] at h; simp at h
          | some aL =>
              cases h2 : lookupRename tblL p.2 with
              | none => rw [h1, h2] at h; simp at h
              | some bL =>
                  cases h3 : lookupRename tblR p.1 with
                  | none => rw [h1, h2, h3] at h; simp at h
                  | some aR =>
                      cases h4 : lookupRename tblR p.2 with
                      | none => rw [h1, h2, h3, h4] at h; simp at h
                      | some bR =>
                          rw [h1, h2, h3, h4] at h
                          dsimp at h
                          by_cases hmismatch : (aL != aR || bL != bR || tblL != tblR) = true
                          · rw [if_pos hmismatch] at h
                            cases h
                          · rw [if_neg hmismatch] at h
                            have htbl : tblL = tblR := by
                              have hnbne : (tblL != tblR) = false := by
                                cases htb : (tblL != tblR)
                                · rfl
                                · exfalso; apply hmismatch; simp [htb]
                              have hbeq : (tblL == tblR) = true := by
                                simpa [bne] using hnbne
                              exact beq_iff_eq.mp hbeq
                            by_cases heqab : (aL == bL) = true
                            · rw [if_pos heqab] at h
                              cases h
                            · rw [if_neg heqab] at h
                              have hneab : aL ≠ bL := fun e => heqab (beq_iff_eq.mpr e)
                              let σ : Nat → Nat :=
                                fun n => if n = p.1 then aL else if n = p.2 then bL else n
                              let p' : Nat × Nat := (aL, bL)
                              have hxs_valid : checkStepDistinct p xs = true := by
                                by_cases hv : (checkStepDistinct p xs && checkStepDistinct p' (xs.map σ)) = true
                                · exact (Bool.and_eq_true _ _).mp hv |>.1
                                · exfalso
                                  have hneg : (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = true := by
                                    cases hb : (checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))
                                    · rfl
                                    · exact absurd hb hv
                                  change (if (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = true then _ else _) = _ at h
                                  rw [if_pos hneg] at h
                                  cases h
                              have hys_valid : checkStepDistinct p ys = true := by
                                by_cases hvl : (checkStepDistinct p xs && checkStepDistinct p' (xs.map σ)) = true
                                · have hnegL : (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = false := by
                                    rw [hvl]; rfl
                                  change (if (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = true then _ else _) = _ at h
                                  rw [if_neg (by rw [hnegL]; decide)] at h
                                  by_cases hvr : (checkStepDistinct p ys && checkStepDistinct p' (ys.map σ)) = true
                                  · exact (Bool.and_eq_true _ _).mp hvr |>.1
                                  · exfalso
                                    have hnegR : (!(checkStepDistinct p ys && checkStepDistinct p' (ys.map σ))) = true := by
                                      cases hb : (checkStepDistinct p ys && checkStepDistinct p' (ys.map σ))
                                      · rfl
                                      · exact absurd hb hvr
                                    change (if (!(checkStepDistinct p ys && checkStepDistinct p' (ys.map σ))) = true then _ else _) = _ at h
                                    rw [if_pos hnegR] at h
                                    cases h
                                · exfalso
                                  have hnegL : (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = true := by
                                    cases hb : (checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))
                                    · rfl
                                    · exact absurd hb hvl
                                  change (if (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = true then _ else _) = _ at h
                                  rw [if_pos hnegL] at h
                                  cases h
                              have hvl_true : (checkStepDistinct p xs && checkStepDistinct p' (xs.map σ)) = true := by
                                cases hb : (checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))
                                · exfalso
                                  have hneg : (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = true := by
                                    rw [hb]; rfl
                                  change (if (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = true then _ else _) = _ at h
                                  rw [if_pos hneg] at h
                                  cases h
                                · rfl
                              have hvr_true : (checkStepDistinct p ys && checkStepDistinct p' (ys.map σ)) = true := by
                                cases hb : (checkStepDistinct p ys && checkStepDistinct p' (ys.map σ))
                                · exfalso
                                  have hnegL : (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = false := by
                                    rw [hvl_true]; rfl
                                  change (if (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = true then _ else _) = _ at h
                                  rw [if_neg (by rw [hnegL]; decide)] at h
                                  have hnegR : (!(checkStepDistinct p ys && checkStepDistinct p' (ys.map σ))) = true := by
                                    rw [hb]; rfl
                                  change (if (!(checkStepDistinct p ys && checkStepDistinct p' (ys.map σ))) = true then _ else _) = _ at h
                                  rw [if_pos hnegR] at h
                                  cases h
                                · rfl
                              have hnegL : (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = false := by
                                rw [hvl_true]; rfl
                              have hnegR : (!(checkStepDistinct p ys && checkStepDistinct p' (ys.map σ))) = false := by
                                rw [hvr_true]; rfl
                              change (if (!(checkStepDistinct p xs && checkStepDistinct p' (xs.map σ))) = true then _ else _) = _ at h
                              rw [if_neg (by rw [hnegL]; decide)] at h
                              change (if (!(checkStepDistinct p ys && checkStepDistinct p' (ys.map σ))) = true then _ else _) = _ at h
                              rw [if_neg (by rw [hnegR]; decide)] at h
                              cases hr1 : readPath p' (xs.map σ) with
                              | none =>
                                  rw [hr1] at h
                                  simp at h
                              | some ra =>
                                  cases hr2 : readPath p' (ys.map σ) with
                                  | none =>
                                      rw [hr1, hr2] at h
                                      simp at h
                                  | some rb =>
                                      rw [hr1, hr2] at h
                                      dsimp at h
                                      by_cases hnotpar : (ra.start != rb.start || ra.finish != rb.finish) = true
                                      · rw [if_pos hnotpar] at h
                                        cases h
                                      · rw [if_neg hnotpar] at h
                                        obtain ⟨_, p0, _, hl0, _, apart, _, _⟩ := (edge_iff l r).mp he
                                        have hp0 : p0 = p := Option.some.inj (hl0.symm.trans hl)
                                        subst p0
                                        have hσ1 : σ p.1 = aL := by simp [σ]
                                        have hσ2 : σ p.2 = bL := by
                                          have h21 : p.2 ≠ p.1 := fun e => apart e.symm
                                          simp [σ, h21]
                                        have hsep : σ p.1 ≠ σ p.2 := by rw [hσ1, hσ2]; exact hneab
                                        have hrp : renamePair σ p = p' := by
                                          simp only [renamePair, p', hσ1, hσ2]
                                        have he' : accepts .edge (renameSheet σ l) (renameSheet σ r) = true :=
                                          (rename_edge_iff he hl σ).mpr hsep
                                        have hl' : (renameSheet σ l).edge = some p' := by
                                          simp [renameSheet, hl, hrp]
                                        have hpv_ren :
                                            pathVerdict (renameSheet σ l) (renameSheet σ r) hist (xs.map σ) (ys.map σ) = ch := by
                                          simp only [pathVerdict, he', hl', ↓reduceIte, hr1, hr2]
                                          change (if (ra.start != rb.start || ra.finish != rb.finish) = true then 'r'
                                            else if (hist && ra.crossings != rb.crossings) = true then 'd' else 'e') = ch
                                          rw [if_neg hnotpar]
                                          by_cases hdiff : (hist && ra.crossings != rb.crossings) = true
                                          · rw [if_pos hdiff] at h ⊢
                                            exact (Prod.mk.inj h).1
                                          · rw [if_neg hdiff] at h ⊢
                                            exact (Prod.mk.inj h).1
                                        have hxs_end := checkStepDistinct_isEnd hxs_valid
                                        have hys_end := checkStepDistinct_isEnd hys_valid
                                        have hinv := verdict_invariant_under_rename he hl σ hsep hist xs ys hxs_end hys_end
                                        refine ⟨rfl, p, aL, bL, rfl, h1, h2, htbl, hneab, ?_, ?_⟩
                                        · exact hpv_ren.symm
                                        · exact hpv_ren.symm.trans hinv

#print axioms mapEnd_surjective
#print axioms mapEnd_injective_iff
#print axioms invEnd_left
#print axioms invEnd_right
#print axioms irreflAlong_map
#print axioms irreflAlong_empty_of_merge
#print axioms mapPath_append
#print axioms mapPath_comp
#print axioms mapPath_eq_extend
#print axioms mapPath_injective
#print axioms mapEndpoint_iff
#print axioms endpoint_reading_pullback_iff
#print axioms renamed_roundTrip_readings
#print axioms rename_mark_preserved
#print axioms exactRoster_map
#print axioms rename_edge_iff
#print axioms rename_whole_iff
#print axioms verdict_invariant_under_rename
#print axioms merging_rename_failure_diagnosis
#print axioms witness_38_to_ab
#print axioms witness_38_to_aa_merge
#print axioms lookupRename_some_mem
#print axioms checkStepDistinct_isEnd
#print axioms checkStepDistinct_iff_readPath_isSome
#print axioms diagnoseSubst_none_agrees_with_pathVerdict

end WitnessedDifference.OmegaOneSubstitution
