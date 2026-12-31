import Init

set_option autoImplicit false

/-!
# Termination when each step may change the measure (target 032)

AuthorityEffect: None.
Terms: Lean core only (`Init`). A configuration is an element of a type `C`.
Steps are relations on `C`. A run takes a step of any relation at any time.

1. Every run ends exactly when the transitive closure of the union is covered
   by finitely many relations that each end (`allRunsFinite_iff_finite_cover`).
2. For the inductive notion `Ends` the same theorem uses no axiom
   (`ends_iff_finite_cover`). Classical logic enters only in passing from "no
   infinite sequence" to `Ends`, and that passage gives back a form of
   dependent choice (`noInfRun_to_ends_gives_runs`).
3. If the closure is covered by relations that lower measures bounded by
   `k 0, ..., k (n-1)`, a run has at most `(k 0 + 1) * ... * (k (n-1) + 1)`
   configurations, and for every `n` and `k` some system attains it.
4. Two-level revision: all runs end exactly when, at every menu, the state
   changes from one arrival to a later one end, and no run visits
   infinitely many menus without repeating one (`allRunsFinite_iff_interaction`).

Known: item 1 is the termination theorem of Podelski and Rybalchenko (2004).
Constructive proofs are due to Vytiniotis, Coquand and Wahlstedt (almost full
relations, 2012) and to Berardi and Steila (H-closure theorem, 2014). `Dies`
below is their inductive H-well-foundedness, relative to a region. No novelty is
claimed for items 1 and 2, and none was checked for items 3 and 4.
-/

namespace TerminationUnderRevision

open Relation (TransGen)

universe u v w

variable {C : Type u}

/-! ## 032.00 Definitions -/

/-- No infinite sequence of steps. -/
def NoInfRun (S : C → C → Prop) : Prop :=
  ¬ ∃ f : Nat → C, ∀ k, S (f k) (f (k + 1))

/-- One step of some relation of the family. -/
def unionRel {ι : Type v} (R : ι → C → C → Prop) (a b : C) : Prop := ∃ i, R i a b

/-- No run of the mixed system is infinite. -/
def AllRunsFinite {ι : Type v} (R : ι → C → C → Prop) : Prop := NoInfRun (unionRel R)

/-- Every pair joined by one or more mixed steps lies in some `T j`. -/
def CoversClosure {ι : Type v} {κ : Type w} (R : ι → C → C → Prop) (T : κ → C → C → Prop) : Prop :=
  ∀ a b, TransGen (unionRel R) a b → ∃ j, T j a b

/-- Inductive ending: every configuration is accessible against the steps. -/
def Ends (S : C → C → Prop) : Prop := WellFounded (flip S)

/-- Zero or more steps. -/
def Star (S : C → C → Prop) (a b : C) : Prop := a = b ∨ TransGen S a b

theorem Star.tail {S : C → C → Prop} {a b c : C} (h : Star S a b) (s : S b c) : Star S a c := by
  cases h with
  | inl e => subst e; exact Or.inr (.single s)
  | inr t => exact Or.inr (.tail t s)

theorem transGen_trans {S : C → C → Prop} {a b c : C} (h : TransGen S a b) (g : TransGen S b c) :
    TransGen S a c := by
  induction g with
  | single s => exact .tail h s
  | tail _ s ih => exact .tail ih s

theorem transGen_mono {S S' : C → C → Prop} (h : ∀ a b, S a b → S' a b) {a b : C}
    (t : TransGen S a b) : TransGen S' a b := by
  induction t with
  | single s => exact .single (h _ _ s)
  | tail _ s ih => exact .tail ih (h _ _ s)

theorem transGen_flip {S : C → C → Prop} {a b : C} (t : TransGen S a b) :
    TransGen (flip S) b a := by
  induction t with
  | single s => exact .single s
  | tail _ s ih => exact transGen_trans (.single s) ih

theorem ends_mono {S S' : C → C → Prop} (h : ∀ a b, S a b → S' a b) (e : Ends S') : Ends S :=
  Subrelation.wf (r := flip S') (fun {_ _} s => h _ _ s) e

theorem ends_transGen {S : C → C → Prop} (e : Ends S) : Ends (TransGen S) :=
  Subrelation.wf (r := TransGen (flip S)) (fun {_ _} t => transGen_flip t) (WellFounded.transGen e)

theorem run_transGen {S : C → C → Prop} {f : Nat → C} (hf : ∀ k, S (f k) (f (k + 1))) (i d : Nat) :
    TransGen S (f i) (f (i + d + 1)) := by
  induction d with
  | zero => exact .single (hf i)
  | succ d ih => exact .tail ih (hf (i + d + 1))

theorem run_transGen_lt {S : C → C → Prop} {f : Nat → C} (hf : ∀ k, S (f k) (f (k + 1)))
    {i j : Nat} (h : i < j) : TransGen S (f i) (f j) := by
  have := run_transGen hf i (j - i - 1)
  have e : i + (j - i - 1) + 1 = j := by omega
  rwa [e] at this

/-- No axiom is used in this direction. -/
theorem noInfRun_of_ends {S : C → C → Prop} (e : Ends S) : NoInfRun S := by
  intro ⟨f, hf⟩
  have key : ∀ a, Acc (flip S) a → ∀ k, f k = a → False := by
    intro a ha
    induction ha with
    | intro a _ ih =>
      intro k hk
      exact ih (f (k + 1)) (by subst hk; exact hf k) (k + 1) rfl
  exact key (f 0) (e.apply _) 0 rfl

/-- Classical: excluded middle finds a bad successor of each bad point, and
choice strings them into a sequence. -/
theorem ends_of_noInfRun {S : C → C → Prop} (h : NoInfRun S) : Ends S := by
  refine ⟨fun a => Classical.byContradiction fun ha => h ?_⟩
  have next : ∀ x : {x // ¬ Acc (flip S) x}, ∃ y : {y // ¬ Acc (flip S) y}, S x.1 y.1 := by
    intro ⟨x, hx⟩
    refine Classical.byContradiction fun hn => hx (Acc.intro x fun y hy => ?_)
    exact Classical.byContradiction fun hy' => hn ⟨⟨y, hy'⟩, hy⟩
  let g : Nat → {x // ¬ Acc (flip S) x} :=
    fun k => Nat.rec ⟨a, ha⟩ (fun _ x => Classical.choose (next x)) k
  exact ⟨fun k => (g k).1, fun k => Classical.choose_spec (next (g k))⟩

/-- Left to right is classical (`ends_of_noInfRun`), right to left is not. -/
theorem noInfRun_iff_wellFounded_flip (S : C → C → Prop) : NoInfRun S ↔ WellFounded (flip S) :=
  ⟨ends_of_noInfRun, noInfRun_of_ends⟩

/-- What the classical direction costs: if it held for all relations on `C`, then
a total relation on an inhabited `C` could not fail to have an infinite run.
That is dependent choice up to a double negation. No axiom is used here. -/
theorem noInfRun_to_ends_gives_runs
    (principle : ∀ S : C → C → Prop, NoInfRun S → Ends S)
    (S : C → C → Prop) (a : C) (total : ∀ x, ∃ y, S x y) :
    ¬ ¬ ∃ f : Nat → C, ∀ k, S (f k) (f (k + 1)) := by
  intro h
  have key : ∀ x, Acc (flip S) x → False := by
    intro x hx
    induction hx with
    | intro x _ ih => exact (total x).elim fun y hy => ih y hy
  exact key a ((principle S h).apply a)

/-! ## 032.03 The constructive core

`Dies T P`: every process that keeps picking points of `P`, each one `T`-after
all points picked before, stops. For an ending `T` it holds, it passes to finite
unions, and for a transitive relation it gives ending back. -/

inductive Dies (T : C → C → Prop) : (C → Prop) → Prop
  | mk {P : C → Prop} (h : ∀ x, P x → Dies T (fun y => P y ∧ T x y)) : Dies T P

theorem Dies.mono {T T' : C → C → Prop} (hT : ∀ a b, T' a b → T a b) {P : C → Prop}
    (h : Dies T P) : ∀ Q : C → Prop, (∀ x, Q x → P x) → Dies T' Q := by
  induction h with
  | mk _ ih =>
    intro Q hQ
    exact .mk fun x hx => ih x (hQ x hx) _ fun y hy => ⟨hQ y hy.1, hT _ _ hy.2⟩

/-- Two regions in which the process stops have a union in which it stops. -/
theorem Dies.region_union {T : C → C → Prop} {A : C → Prop} (hA : Dies T A) :
    ∀ B, Dies T B → ∀ W : C → Prop, (∀ x, W x → A x ∨ B x) → Dies T W := by
  induction hA with
  | mk hA ihA =>
    intro B hB
    induction hB with
    | mk hB ihB =>
      intro W hW
      refine .mk fun x hx => ?_
      cases hW x hx with
      | inl ha =>
        refine ihA x ha _ (Dies.mk hB) _ fun y hy => ?_
        cases hW y hy.1 with
        | inl h => exact Or.inl ⟨h, hy.2⟩
        | inr h => exact Or.inr h
      | inr hb =>
        refine ihB x hb _ fun y hy => ?_
        cases hW y hy.1 with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr ⟨h, hy.2⟩

/-- The heart of the matter: stopping passes to the union of two relations. -/
theorem Dies.rel_union {T U : C → C → Prop} {P : C → Prop} (hP : Dies T P) :
    ∀ Q, Dies U Q → ∀ W : C → Prop, (∀ x, W x → P x ∧ Q x) →
      Dies (fun a b => T a b ∨ U a b) W := by
  induction hP with
  | mk _ ihP =>
    intro Q hQ
    induction hQ with
    | mk hQ ihQ =>
      intro W hW
      refine .mk fun x hx => ?_
      have left := ihP x (hW x hx).1 _ (Dies.mk hQ) (fun y => W y ∧ T x y)
        fun y hy => ⟨⟨(hW y hy.1).1, hy.2⟩, (hW y hy.1).2⟩
      have right := ihQ x (hW x hx).2 (fun y => W y ∧ U x y)
        fun y hy => ⟨(hW y hy.1).1, (hW y hy.1).2, hy.2⟩
      refine left.region_union _ right _ fun y hy => ?_
      cases hy.2 with
      | inl h => exact Or.inl ⟨hy.1, h⟩
      | inr h => exact Or.inr ⟨hy.1, h⟩

theorem dies_fin_union (P : C → Prop) : ∀ {m : Nat} (T : Fin m → C → C → Prop),
    (∀ j, Dies (T j) P) → Dies (unionRel T) P
  | 0, _, _ => .mk fun _ _ => .mk fun _ hy => hy.2.elim fun j _ => j.elim0
  | m + 1, T, h => by
    have ih := dies_fin_union P (fun j : Fin m => T j.succ) fun j => h j.succ
    -- `⟨0, _⟩` rather than `0`: the numeral for `Fin (m + 1)` carries `propext`.
    refine ((h ⟨0, Nat.succ_pos m⟩).rel_union P ih P fun _ hx => ⟨hx, hx⟩).mono ?_ P fun _ hx => hx
    rintro a b ⟨⟨j, hj⟩, hab⟩
    cases j with
    | zero => exact Or.inl hab
    | succ j => exact Or.inr ⟨⟨j, Nat.le_of_succ_le_succ hj⟩, hab⟩

theorem dies_of_ends {T : C → C → Prop} (e : Ends T) : Dies T (fun _ => True) := by
  have key : ∀ x, Acc (flip T) x → ∀ P : C → Prop, (∀ y, P y → T x y) → Dies T P := by
    intro x hx
    induction hx with
    | intro x _ ih => exact fun P hP => .mk fun y hy => ih y (hP y hy) _ fun z hz => hz.2
  exact .mk fun x _ => key x (e.apply x) _ fun y hy => hy.2

theorem ends_of_dies {U : C → C → Prop} (trans : ∀ a b c, U a b → U b c → U a c)
    (h : Dies U (fun _ => True)) : Ends U := by
  have key : ∀ P : C → Prop, Dies U P → ∀ x, (∀ y, U x y → P y) → Acc (flip U) x := by
    intro P hP
    induction hP with
    | mk _ ih =>
      intro x hx
      exact .intro x fun y hy => ih y (hx y hy) y fun z hz => ⟨hx z (trans _ _ _ hy hz), hz⟩
  exact ⟨fun x => key _ h x fun _ _ => trivial⟩

/-- Constructive termination theorem, for steps given by any one relation. -/
theorem ends_of_cover {S : C → C → Prop} {m : Nat} (T : Fin m → C → C → Prop)
    (hT : ∀ j, Ends (T j)) (cover : ∀ a b, TransGen S a b → ∃ j, T j a b) : Ends S := by
  have d := (dies_fin_union _ T fun j => dies_of_ends (hT j)).mono cover (fun _ => True)
    fun _ h => h
  exact ends_mono (fun _ _ s => .single s) (ends_of_dies (fun _ _ _ => transGen_trans) d)

/-- Target 1 without any axiom, for the inductive notion of ending. The number of
step relations plays no part, so the index type of `R` is arbitrary. -/
theorem ends_iff_finite_cover {ι : Type v} (R : ι → C → C → Prop) :
    Ends (unionRel R) ↔
      ∃ (m : Nat) (T : Fin m → C → C → Prop), (∀ j, Ends (T j)) ∧ CoversClosure R T :=
  ⟨fun e => ⟨1, fun _ => TransGen (unionRel R), fun _ => ends_transGen e, fun _ _ t => ⟨⟨0, Nat.one_pos⟩, t⟩⟩,
   fun ⟨_, T, hT, hc⟩ => ends_of_cover T hT hc⟩

/-! ### The same with almost full relations -/

/-- Eventual repetition, inductively: along every sequence some earlier and later
entry are related by `A`. -/
inductive AlmostFull : (C → C → Prop) → Prop
  | now {A : C → C → Prop} (h : ∀ x y, A x y) : AlmostFull A
  | later {A : C → C → Prop} (h : ∀ x, AlmostFull (fun y z => A y z ∨ A x y)) : AlmostFull A

theorem AlmostFull.mono {A : C → C → Prop} (h : AlmostFull A) :
    ∀ B : C → C → Prop, (∀ x y, A x y → B x y) → AlmostFull B := by
  induction h with
  | now h => exact fun B hB => .now fun x y => hB _ _ (h x y)
  | later _ ih =>
    exact fun B hB => .later fun x => ih x _ fun y z h => h.elim (Or.inl ∘ hB _ _) (Or.inr ∘ hB _ _)

theorem dies_of_almostFull {A : C → C → Prop} (h : AlmostFull A) :
    ∀ (T : C → C → Prop) (P : C → Prop), (∀ y z, P y → P z → T y z → ¬ A y z) → Dies T P := by
  induction h with
  | now h =>
    exact fun T P hd => .mk fun x hx => .mk fun y hy => (hd x y hx hy.1 hy.2 (h x y)).elim
  | later _ ih =>
    intro T P hd
    refine .mk fun x hx => ih x T _ fun y z hy hz hyz h => ?_
    cases h with
    | inl h => exact hd y z hy.1 hz.1 hyz h
    | inr h => exact hd x y hx hy.1 hy.2 h

/-- Cover by relations that each avoid an almost full one: no axiom. -/
theorem wellFounded_union_of_almostFull_cover {ι : Type v} (R : ι → C → C → Prop) {m : Nat}
    (T A : Fin m → C → C → Prop) (hA : ∀ j, AlmostFull (A j))
    (avoid : ∀ j a b, T j a b → ¬ A j a b) (cover : CoversClosure R T) :
    WellFounded (flip (unionRel R)) := by
  have d := (dies_fin_union (fun _ => True) T fun j =>
    dies_of_almostFull (hA j) (T j) _ fun y z _ _ => avoid j y z).mono cover (fun _ => True)
    fun _ h => h
  exact ends_mono (fun _ _ s => .single s) (ends_of_dies (fun _ _ _ => transGen_trans) d)

theorem almostFull_cover_noInfRun {ι : Type v} (R : ι → C → C → Prop) {m : Nat}
    (T A : Fin m → C → C → Prop) (hA : ∀ j, AlmostFull (A j))
    (avoid : ∀ j a b, T j a b → ¬ A j a b) (cover : CoversClosure R T) : AllRunsFinite R :=
  noInfRun_of_ends (wellFounded_union_of_almostFull_cover R T A hA avoid cover)

/-- The way back to almost full relations uses that `T` can be decided. This is
where the almost full version asks for more than `ends_iff_finite_cover`. -/
theorem almostFull_compl_of_ends {T : C → C → Prop} [∀ a b, Decidable (T a b)] (e : Ends T) :
    AlmostFull (fun a b => ¬ T a b) := by
  have key : ∀ P : C → Prop, Dies T P → (∀ x, P x ∨ ¬ P x) →
      AlmostFull (fun a b => ¬ T a b ∨ ¬ P a) := by
    intro P hP
    induction hP with
    | @mk P _ ih =>
      intro dec
      refine .later fun x => ?_
      cases dec x with
      | inr hx => exact .now fun _ _ => Or.inr (Or.inr hx)
      | inl hx =>
        refine (ih x hx fun y => ?_).mono _ fun y z h => ?_
        · cases dec y with
          | inr h => exact Or.inr fun g => h g.1
          | inl h =>
            by_cases t : T x y
            · exact Or.inl ⟨h, t⟩
            · exact Or.inr fun g => t g.2
        · cases h with
          | inl h => exact Or.inl (Or.inl h)
          | inr h =>
            by_cases t : T x y
            · exact Or.inl (Or.inr fun p => h ⟨p, t⟩)
            · exact Or.inr (Or.inl t)
  exact (key _ (dies_of_ends e) fun _ => Or.inl trivial).mono _ fun _ _ h =>
    h.elim id fun g => (g trivial).elim

/-! ## 032.02 Target 1 for infinite sequences, and Ramsey's theorem -/

/-- Target 1. Classical logic is used once in each direction, by `ends_of_noInfRun`:
on the `T j` for right to left, on the union for left to right. -/
theorem allRunsFinite_iff_finite_cover {ι : Type v} (R : ι → C → C → Prop) :
    AllRunsFinite R ↔
      ∃ (m : Nat) (T : Fin m → C → C → Prop), (∀ j, NoInfRun (T j)) ∧ CoversClosure R T := by
  constructor
  · intro h
    obtain ⟨m, T, hT, hc⟩ := (ends_iff_finite_cover R).1 (ends_of_noInfRun h)
    exact ⟨m, T, fun j => noInfRun_of_ends (hT j), hc⟩
  · rintro ⟨m, T, hT, hc⟩
    exact noInfRun_of_ends (ends_of_cover T (fun j => ends_of_noInfRun (hT j)) hc)

/-- The usable form: finitely many measures into `Nat`, one of which falls between
any two configurations of a run. No axiom. -/
theorem ends_of_measures {ι : Type v} (R : ι → C → C → Prop) {m : Nat} (μ : Fin m → C → Nat)
    (h : ∀ a b, TransGen (unionRel R) a b → ∃ j, μ j b < μ j a) : Ends (unionRel R) :=
  ends_of_cover (fun j a b => μ j b < μ j a) (fun j => (measure (μ j)).wf) h

/-- `Dies` says classically that no sequence is `T`-linked at every pair. -/
theorem dies_iff_no_linked_sequence (T : C → C → Prop) :
    Dies T (fun _ => True) ↔ ¬ ∃ f : Nat → C, ∀ i k, i < k → T (f i) (f k) := by
  constructor
  · rintro h ⟨f, hf⟩
    have key : ∀ P : C → Prop, Dies T P → ∀ i, (∀ k, i ≤ k → P (f k)) → False := by
      intro P hP
      induction hP with
      | mk _ ih =>
        intro i hi
        exact ih (f i) (hi i (Nat.le_refl i)) (i + 1) fun k hk =>
          ⟨hi k (Nat.le_of_succ_le hk), hf i k hk⟩
    exact key _ h 0 fun _ _ => trivial
  · intro h
    refine Classical.byContradiction fun hn => h ?_
    have pick : ∀ P : {P : C → Prop // ¬ Dies T P}, ∃ x, P.1 x ∧ ¬ Dies T (fun y => P.1 y ∧ T x y) :=
      fun P => Classical.byContradiction fun hx => P.2 <| .mk fun x px =>
        Classical.byContradiction fun hd => hx ⟨x, px, hd⟩
    let σ : Nat → {P : C → Prop // ¬ Dies T P} := fun k => Nat.rec ⟨_, hn⟩
      (fun _ P => ⟨fun y => P.1 y ∧ T (Classical.choose (pick P)) y,
        (Classical.choose_spec (pick P)).2⟩) k
    let f : Nat → C := fun k => Classical.choose (pick (σ k))
    have down : ∀ i d x, (σ (i + d)).1 x → (σ i).1 x := by
      intro i d
      induction d with
      | zero => exact fun _ h => h
      | succ d ih => exact fun x hx => ih x hx.1
    refine ⟨f, fun i k hik => ?_⟩
    have mem : (σ k).1 (f k) := (Classical.choose_spec (pick (σ k))).1
    have e : k = (i + 1) + (k - (i + 1)) := by omega
    rw [e] at mem ⊢
    exact (down (i + 1) _ _ mem).2

/-- Ramsey's theorem for pairs with finitely many colours. It is a corollary here,
not an ingredient: the union theorem for `Dies` does its work. -/
theorem infinite_ramsey_pairs {m : Nat} (c : Nat → Nat → Fin m) :
    ∃ (j : Fin m) (g : Nat → Nat), (∀ i k, i < k → g i < g k) ∧ ∀ i k, i < k → c (g i) (g k) = j := by
  refine Classical.byContradiction fun hn => ?_
  have d := dies_fin_union (fun _ => True) (fun j a b => a < b ∧ c a b = j) fun j =>
    (dies_iff_no_linked_sequence _).2 fun ⟨g, hg⟩ =>
      hn ⟨j, g, fun i k h => (hg i k h).1, fun i k h => (hg i k h).2⟩
  exact (dies_iff_no_linked_sequence _).1 d ⟨id, fun i k h => ⟨c i k, h, rfl⟩⟩

/-! ## 032.01 Countermodels and degenerate cases -/

theorem not_ends_of_loop {S : C → C → Prop} {a : C} (h : TransGen S a a) : ¬ Ends S := by
  intro e
  have key : ∀ x, Acc (flip (TransGen S)) x → x = a → False := by
    intro x hx
    induction hx with
    | intro x _ ih => intro hxa; subst hxa; exact ih x h rfl
  exact key a ((ends_transGen e).apply a) rfl

/-- `false → true` and `true → false`. -/
def flipStep (i : Bool) (a b : Bool) : Prop := a = i ∧ b = !i

theorem flipStep_noInfRun (i : Bool) : NoInfRun (flipStep i) := by
  rintro ⟨f, hf⟩
  have h0 := (hf 0).2
  have h1 := (hf 1).1
  rw [h0] at h1
  cases i <;> cases h1

theorem flipStep_infinite : ¬ AllRunsFinite flipStep := by
  intro h
  refine h ⟨fun k => k % 2 == 1, fun k => ⟨k % 2 == 1, rfl, ?_⟩⟩
  have : k % 2 = 0 ∨ k % 2 = 1 := by omega
  cases this with
  | inl e => have : (k + 1) % 2 = 1 := by omega
             simp [e, this]
  | inr e => have : (k + 1) % 2 = 0 := by omega
             simp [e, this]

/-- Two relations that end, with an infinite run of their union. -/
theorem two_wf_union_infinite :
    ∃ R : Bool → Bool → Bool → Prop, (∀ i, NoInfRun (R i)) ∧ ¬ AllRunsFinite R :=
  ⟨flipStep, flipStep_noInfRun, flipStep_infinite⟩

/-- A finite cover of the union alone proves nothing. The closure escapes it. -/
theorem union_cover_proves_nothing :
    ∃ R T : Bool → Bool → Bool → Prop, (∀ j, NoInfRun (T j)) ∧
      (∀ a b, unionRel R a b → ∃ j, T j a b) ∧ ¬ CoversClosure R T ∧ ¬ AllRunsFinite R := by
  refine ⟨flipStep, flipStep, flipStep_noInfRun, fun _ _ h => h, fun h => ?_, flipStep_infinite⟩
  obtain ⟨j, h1, h2⟩ := h true true (.tail (.single ⟨true, rfl, rfl⟩) ⟨false, rfl, rfl⟩)
  subst h1
  cases h2

theorem allRunsFinite_zero (R : Fin 0 → C → C → Prop) : AllRunsFinite R :=
  fun ⟨_, hf⟩ => (hf 0).elim fun i _ => i.elim0

theorem allRunsFinite_of_isEmpty {ι : Type v} (R : ι → C → C → Prop) (h : C → False) :
    AllRunsFinite R := fun ⟨f, _⟩ => h (f 0)

/-! ## 032.04 The exact bound on run length -/

/-- A run of `L` steps, on the configurations `x 0, ..., x L`. -/
def IsRun (S : C → C → Prop) (L : Nat) (x : Nat → C) : Prop := ∀ i, i < L → S (x i) (x (i + 1))

/-- `(k 0 + 1) * ... * (k (n-1) + 1)`. -/
def prodBound : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, k => (k 0 + 1) * prodBound n (fun i => k i.succ)

def code : (n : Nat) → (Fin n → Nat) → (Fin n → Nat) → Nat
  | 0, _, _ => 0
  | n + 1, k, v => v 0 + (k 0 + 1) * code n (fun i => k i.succ) (fun i => v i.succ)

theorem code_lt : ∀ (n : Nat) (k v : Fin n → Nat), (∀ i, v i ≤ k i) → code n k v < prodBound n k
  | 0, _, _, _ => Nat.zero_lt_one
  | n + 1, k, v, h => by
    have ih := code_lt n (fun i => k i.succ) (fun i => v i.succ) fun i => h i.succ
    have h0 := h 0
    have := Nat.mul_le_mul_left (k 0 + 1) ih
    simp only [code, prodBound]
    rw [Nat.mul_succ] at this
    omega

theorem code_inj : ∀ (n : Nat) (k v w : Fin n → Nat), (∀ i, v i ≤ k i) → (∀ i, w i ≤ k i) →
    code n k v = code n k w → ∀ i, v i = w i
  | 0, _, _, _, _, _, _ => fun i => i.elim0
  | n + 1, k, v, w, hv, hw, h => by
    simp only [code] at h
    have hv0 := hv 0
    have hw0 := hw 0
    have m0 : v 0 = w 0 := by
      have := congrArg (· % (k 0 + 1)) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hv0),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le hw0)] using this
    have tl : code n (fun i => k i.succ) (fun i => v i.succ)
        = code n (fun i => k i.succ) (fun i => w i.succ) := by
      rw [m0] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (k 0)) (Nat.add_left_cancel h)
    have ih := code_inj n _ _ _ (fun i => hv i.succ) (fun i => hw i.succ) tl
    rintro ⟨i, hi⟩
    cases i with
    | zero => exact m0
    | succ i => exact ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem isRun_transGen {S : C → C → Prop} {L : Nat} {x : Nat → C} (h : IsRun S L x) (i d : Nat)
    (hd : i + d + 1 ≤ L) : TransGen S (x i) (x (i + d + 1)) := by
  induction d with
  | zero => exact .single (h i (by omega))
  | succ d ih => exact .tail (ih (by omega)) (h (i + d + 1) (by omega))

/-- Pigeonhole for lists, without choice. -/
theorem length_le_of_nodup_subset {α : Type w} : ∀ {l m : List α}, l.Nodup → l ⊆ m → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, nd, sub => by
    obtain ⟨ha, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨s, t, e⟩ := List.append_of_mem (sub List.mem_cons_self)
    subst e
    have sub' : l ⊆ s ++ t := by
      intro x hx
      cases List.mem_append.1 (sub (List.mem_cons_of_mem a hx)) with
      | inl h => exact List.mem_append.2 (Or.inl h)
      | inr h =>
        cases h with
        | head => exact (ha hx).elim
        | tail _ h => exact List.mem_append.2 (Or.inr h)
    have := length_le_of_nodup_subset nd sub'
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

/-- Upper bound with a separate height `k j` for each measure: the run's `L + 1`
configurations number at most the product. -/
theorem run_length_le_prod {ι : Type v} (R : ι → C → C → Prop) {n : Nat} (T : Fin n → C → C → Prop)
    (cover : CoversClosure R T) (k : Fin n → Nat) (μ : Fin n → C → Nat) (bdd : ∀ j c, μ j c ≤ k j)
    (falls : ∀ j a b, T j a b → μ j b < μ j a) {L : Nat} {x : Nat → C}
    (run : IsRun (unionRel R) L x) : L + 1 ≤ prodBound n k := by
  let e : Nat → Nat := fun i => code n k (fun j => μ j (x i))
  have nd : ((List.range (L + 1)).map e).Nodup := by
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range)
    intro i j _ hj hij heq
    have hj := List.mem_range.1 hj
    have t := isRun_transGen run i (j - i - 1) (by omega)
    rw [show i + (j - i - 1) + 1 = j by omega] at t
    obtain ⟨q, hq⟩ := cover _ _ t
    have := code_inj n k _ _ (fun q => bdd q _) (fun q => bdd q _) heq q
    have := falls q _ _ hq
    omega
  have sub : (List.range (L + 1)).map e ⊆ List.range (prodBound n k) := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
    exact List.mem_range.2 (code_lt n k _ fun j => bdd j _)
  simpa using length_le_of_nodup_subset nd sub

/-- Number of configurations on a longest run, for `m` measures into `{0, ..., k}`. -/
def runBound (m k : Nat) : Nat := (k + 1) ^ m

theorem prodBound_const (m k : Nat) : prodBound m (fun _ => k) = runBound m k := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [prodBound, ih, runBound, Nat.pow_succ, Nat.mul_comm]

/-- Target 3: a run of `L` steps has `L + 1 ≤ (k + 1) ^ m` configurations. -/
theorem run_length_le {ι : Type v} (R : ι → C → C → Prop) {m k : Nat} (T : Fin m → C → C → Prop)
    (cover : CoversClosure R T) (μ : Fin m → C → Fin (k + 1))
    (falls : ∀ j a b, T j a b → μ j b < μ j a) {L : Nat} {x : Nat → C}
    (run : IsRun (unionRel R) L x) : L + 1 ≤ runBound m k := by
  rw [← prodBound_const]
  exact run_length_le_prod R T cover (fun _ => k) (fun j c => (μ j c).1)
    (fun j c => Nat.le_of_lt_succ (μ j c).2) falls run

/-- Mixed-radix digits. -/
def digit : (n : Nat) → (Fin n → Nat) → Fin n → Nat → Nat
  | 0, _, i, _ => i.elim0
  | _ + 1, k, ⟨0, _⟩, a => a % (k 0 + 1)
  | n + 1, k, ⟨i + 1, h⟩, a =>
    digit n (fun i => k i.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩ (a / (k 0 + 1))

theorem digit_le : ∀ (n : Nat) (k : Fin n → Nat) (i : Fin n) (a : Nat), digit n k i a ≤ k i
  | 0, _, i, _ => i.elim0
  | _ + 1, _, ⟨0, _⟩, _ => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  | n + 1, k, ⟨i + 1, h⟩, _ =>
    digit_le n (fun i => k i.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩ _

theorem digit_falls : ∀ (n : Nat) (k : Fin n → Nat) (a b : Nat), b < a → a < prodBound n k →
    ∃ j, digit n k j b < digit n k j a
  | 0, _, a, b, h, ha => by simp only [prodBound] at ha; omega
  | n + 1, k, a, b, h, ha => by
    by_cases h0 : b % (k 0 + 1) < a % (k 0 + 1)
    · exact ⟨⟨0, Nat.succ_pos n⟩, h0⟩
    · have da := Nat.div_add_mod a (k 0 + 1)
      have db := Nat.div_add_mod b (k 0 + 1)
      have q : b / (k 0 + 1) < a / (k 0 + 1) := by
        refine Nat.lt_of_not_le fun hle => ?_
        have := Nat.mul_le_mul_left (k 0 + 1) hle
        omega
      obtain ⟨⟨j, hj⟩, h⟩ := digit_falls n (fun i => k i.succ) _ _ q
        (Nat.div_lt_of_lt_mul ha)
      exact ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, h⟩

/-- Count down from `N - 1` to `0`. -/
def countDown (N : Nat) (_ : Fin 1) (a b : Nat) : Prop := a = b + 1 ∧ a < N

theorem countDown_closure {N a b : Nat} (h : TransGen (unionRel (countDown N)) a b) :
    b < a ∧ a < N := by
  induction h with
  | single s => obtain ⟨_, h1, h2⟩ := s; omega
  | tail _ s ih => obtain ⟨_, h1, h2⟩ := s; omega

theorem countDown_isRun (N : Nat) : IsRun (unionRel (countDown N)) (N - 1) (fun i => N - 1 - i) :=
  fun i hi => ⟨0, by show N - 1 - i = N - 1 - (i + 1) + 1; omega, by show N - 1 - i < N; omega⟩

/-- The product bound is attained, for every `n` and every list of heights. -/
theorem run_length_lower_prod (n : Nat) (k : Fin n → Nat) :
    ∃ (R : Fin 1 → Nat → Nat → Prop) (μ : Fin n → Nat → Nat), (∀ j c, μ j c ≤ k j) ∧
      CoversClosure R (fun j a b => μ j b < μ j a) ∧
      ∃ L x, L + 1 = prodBound n k ∧ IsRun (unionRel R) L x := by
  have pos : 0 < prodBound n k :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (code_lt n k (fun _ => 0) fun _ => Nat.zero_le _)
  exact ⟨countDown (prodBound n k), digit n k, digit_le n k,
    fun a b t => digit_falls n k a b (countDown_closure t).1 (countDown_closure t).2,
    _, _, by omega, countDown_isRun _⟩

/-- For every `m` and `k`, a system meeting the terms of `run_length_le` has a run
with exactly `runBound m k` configurations. No smaller bound is right. -/
theorem run_length_lower_family (m k : Nat) :
    ∃ (R : Fin 1 → Nat → Nat → Prop) (μ : Fin m → Nat → Fin (k + 1)),
      CoversClosure R (fun j a b => μ j b < μ j a) ∧
      ∃ L x, L + 1 = runBound m k ∧ IsRun (unionRel R) L x := by
  obtain ⟨R, μ, bdd, cover, L, x, hL, run⟩ := run_length_lower_prod m (fun _ => k)
  exact ⟨R, fun j c => ⟨μ j c, Nat.lt_succ_of_le (bdd j c)⟩, cover, L, x,
    hL.trans (prodBound_const m k), run⟩

/-! ## 032.05 Two-level revision -/

section TwoLevel

variable {M : Type u} {Q : Type v}

/-- `false`: a state step at a fixed menu. `true`: a menu step, which may change the state. -/
def twoLevel (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop) (i : Bool) (c d : M × Q) : Prop :=
  match i with
  | false => c.1 = d.1 ∧ St c.1 c.2 d.2
  | true => Me c d

/-- One round: some state steps at the present menu, then one menu step. -/
def Round (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop) (c d : M × Q) : Prop :=
  ∃ s, Star (St c.1) c.2 s ∧ Me (c.1, s) d

/-- Menu `m` is entered (or the run starts there) in state `s`, left, and entered again in state `s'`. -/
def Return (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop) (m : M) (s s' : Q) : Prop :=
  TransGen (Round St Me) (m, s) (m, s')

/-- Rounds never pass through infinitely many menus without repeating one. -/
def NoEscape (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop) : Prop :=
  ¬ ∃ f : Nat → M × Q, (∀ k, TransGen (Round St Me) (f k) (f (k + 1))) ∧
    ∀ i j, (f i).1 = (f j).1 → i = j

/-- The condition on the interaction: what returns do to the state ends at each menu,
and no run escapes through new menus. -/
def Interaction (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop) : Prop :=
  (∀ m, NoInfRun (Return St Me m)) ∧ NoEscape St Me

theorem star_state {St : M → Q → Q → Prop} {Me : M × Q → M × Q → Prop} {m : M} {s s' : Q}
    (h : TransGen (St m) s s') : TransGen (unionRel (twoLevel St Me)) (m, s) (m, s') := by
  induction h with
  | single h => exact .single ⟨false, rfl, h⟩
  | tail _ h ih => exact .tail ih ⟨false, rfl, h⟩

theorem round_transGen {St : M → Q → Q → Prop} {Me : M × Q → M × Q → Prop} {c d : M × Q}
    (h : Round St Me c d) : TransGen (unionRel (twoLevel St Me)) c d := by
  obtain ⟨s, hs, hm⟩ := h
  cases hs with
  | inl e => subst e; exact .single ⟨true, hm⟩
  | inr t => exact .tail (star_state t) ⟨true, hm⟩

/-- When the state steps end at every menu, the whole ends exactly when rounds end. No axiom. -/
theorem ends_twoLevel_iff_round (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop)
    (state : ∀ m, Ends (St m)) :
    Ends (unionRel (twoLevel St Me)) ↔ Ends (Round St Me) := by
  constructor
  · exact fun e => ends_mono (fun _ _ h => round_transGen h) (ends_transGen e)
  · refine fun e => ⟨fun c => ?_⟩
    have key : ∀ c, Acc (flip (Round St Me)) c → ∀ s, Star (St c.1) c.2 s →
        Acc (flip (unionRel (twoLevel St Me))) (c.1, s) := by
      intro c hc
      induction hc with
      | intro c _ ih =>
        intro s
        have inner := (state c.1).apply s
        induction inner with
        | intro s _ ihs =>
          intro hs
          refine .intro _ ?_
          rintro ⟨m, t⟩ ⟨i, hi⟩
          cases i with
          | false =>
            obtain ⟨h1, h2⟩ := hi
            cases h1
            exact ihs t h2 (hs.tail h2)
          | true => exact ih (m, t) ⟨s, hs, hi⟩ t (Or.inl rfl)
    exact key c (e.apply c) c.2 (Or.inl rfl)

/-- A sequence of menus takes some value again and again, or has a subsequence without repeats. -/
theorem recurs_or_injective (g : Nat → M) :
    (∃ m, ∃ h : Nat → Nat, (∀ k, h k < h (k + 1)) ∧ ∀ k, g (h k) = m) ∨
    (∃ h : Nat → Nat, (∀ k, h k < h (k + 1)) ∧ ∀ i j, g (h i) = g (h j) → i = j) := by
  by_cases hr : ∃ m, ∀ n, ∃ k, n < k ∧ g k = m
  · obtain ⟨m, hm⟩ := hr
    let h : Nat → Nat := fun k => Nat.rec (Classical.choose (hm 0))
      (fun _ x => Classical.choose (hm x)) k
    refine Or.inl ⟨m, h, fun k => (Classical.choose_spec (hm (h k))).1, fun k => ?_⟩
    cases k with
    | zero => exact (Classical.choose_spec (hm 0)).2
    | succ k => exact (Classical.choose_spec (hm (h k))).2
  · have last : ∀ m, ∃ n, ∀ k, n < k → g k ≠ m := fun m =>
      Classical.byContradiction fun hn => hr ⟨m, fun n =>
        Classical.byContradiction fun hk => hn ⟨n, fun k hnk e => hk ⟨k, hnk, e⟩⟩⟩
    let N : Nat → Nat := fun x => Classical.choose (last (g x))
    have hN : ∀ x k, N x < k → g k ≠ g x := fun x => Classical.choose_spec (last (g x))
    let h : Nat → Nat := fun k => Nat.rec 0 (fun _ x => max x (N x) + 1) k
    have hs : ∀ k, h (k + 1) = max (h k) (N (h k)) + 1 := fun _ => rfl
    have step : ∀ k, h k < h (k + 1) := fun k => by have := hs k; omega
    have far : ∀ i d, N (h i) < h (i + d + 1) := by
      intro i d
      induction d with
      | zero => have := hs i; show _ < h (i + 1); omega
      | succ d ih => exact Nat.lt_trans ih (step (i + d + 1))
    have ne : ∀ i j, i < j → g (h j) ≠ g (h i) := by
      intro i j hij
      have := far i (j - i - 1)
      rw [show i + (j - i - 1) + 1 = j by omega] at this
      exact hN _ _ this
    refine Or.inr ⟨h, step, fun i j e => ?_⟩
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact (ne i j hij e.symm).elim
    · exact hij
    · exact (ne j i hij e).elim

theorem noInfRun_transGen {S : C → C → Prop} (h : NoInfRun S) : NoInfRun (TransGen S) :=
  noInfRun_of_ends (ends_transGen (ends_of_noInfRun h))

/-- Target 4. That menu steps alone end follows from either side, so it is not a term. -/
theorem allRunsFinite_iff_interaction (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop)
    (state : ∀ m, NoInfRun (St m)) :
    AllRunsFinite (twoLevel St Me) ↔ Interaction St Me := by
  have rounds : AllRunsFinite (twoLevel St Me) ↔ NoInfRun (Round St Me) := by
    have := ends_twoLevel_iff_round St Me fun m => ends_of_noInfRun (state m)
    exact ⟨fun h => noInfRun_of_ends (this.1 (ends_of_noInfRun h)),
      fun h => noInfRun_of_ends (this.2 (ends_of_noInfRun h))⟩
  rw [rounds]
  constructor
  · intro h
    have ht := noInfRun_transGen h
    exact ⟨fun m ⟨f, hf⟩ => ht ⟨fun k => (m, f k), hf⟩, fun ⟨f, hf, _⟩ => ht ⟨f, hf⟩⟩
  · rintro ⟨ret, esc⟩ ⟨f, hf⟩
    cases recurs_or_injective (fun k => (f k).1) with
    | inl h =>
      obtain ⟨m, h, inc, hm⟩ := h
      refine ret m ⟨fun k => (f (h k)).2, fun k => ?_⟩
      have t := run_transGen_lt hf (inc k)
      have e : ∀ k, (m, (f (h k)).2) = f (h k) := fun k => Prod.ext (hm k).symm rfl
      show TransGen _ (m, _) (m, _)
      rw [e k, e (k + 1)]
      exact t
    | inr h =>
      obtain ⟨h, inc, inj⟩ := h
      exact esc ⟨fun k => f (h k), fun k => run_transGen_lt hf (inc k), inj⟩

theorem noEscape_of_finite_menus (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop)
    (menus : List M) (all : ∀ m, m ∈ menus) : NoEscape St Me := by
  rintro ⟨f, _, inj⟩
  have nd : ((List.range (menus.length + 1)).map fun i => (f i).1).Nodup :=
    List.pairwise_map.2 (List.pairwise_lt_range.imp fun h e => by have := inj _ _ e; omega)
  have := length_le_of_nodup_subset nd fun m _ => all m
  simp at this
  omega

/-- With finitely many menus the returns decide it alone. -/
theorem allRunsFinite_iff_returns_end (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop)
    (state : ∀ m, NoInfRun (St m)) (menus : List M) (all : ∀ m, m ∈ menus) :
    AllRunsFinite (twoLevel St Me) ↔ ∀ m, NoInfRun (Return St Me m) :=
  (allRunsFinite_iff_interaction St Me state).trans
    ⟨fun h => h.1, fun h => ⟨h, noEscape_of_finite_menus St Me menus all⟩⟩

/-- The usable form: one measure of the state per menu, compared only at that menu. The
measures of different menus need no relation to each other. -/
theorem allRunsFinite_of_return_measures (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop)
    (state : ∀ m, NoInfRun (St m)) (menus : List M) (all : ∀ m, m ∈ menus) (ν : M → Q → Nat)
    (falls : ∀ m s s', Return St Me m s s' → ν m s' < ν m s) : AllRunsFinite (twoLevel St Me) :=
  (allRunsFinite_iff_returns_end St Me state menus all).2 fun m =>
    noInfRun_of_ends (ends_mono (falls m) (measure (ν m)).wf)

/-- A bound from the separate measures: with `h` as height of every return measure, a run
of `L` rounds has at most `h + 1` arrivals per menu in all, the start included. -/
theorem rounds_le (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop) (menus : List M)
    (all : ∀ m, m ∈ menus) (ν : M → Q → Nat) (h : Nat) (bdd : ∀ m s, ν m s ≤ h)
    (falls : ∀ m s s', Return St Me m s s' → ν m s' < ν m s) {L : Nat} {x : Nat → M × Q}
    (run : IsRun (Round St Me) L x) : L + 1 ≤ menus.length * (h + 1) := by
  let grid : List (M × Nat) := menus.flatMap fun m => (List.range (h + 1)).map fun n => (m, n)
  have nd : ((List.range (L + 1)).map fun i => ((x i).1, ν (x i).1 (x i).2)).Nodup := by
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range)
    intro i j _ hj hij e
    have hj := List.mem_range.1 hj
    have t := isRun_transGen run i (j - i - 1) (by omega)
    rw [show i + (j - i - 1) + 1 = j by omega] at t
    have e1 : (x i).1 = (x j).1 := congrArg (fun p : M × Nat => p.1) e
    have e2 : ν (x i).1 (x i).2 = ν (x j).1 (x j).2 := congrArg (fun p : M × Nat => p.2) e
    have t' : Return St Me (x i).1 (x i).2 (x j).2 := by
      show TransGen _ ((x i).1, _) ((x i).1, _)
      have : ((x i).1, (x j).2) = x j := Prod.ext e1 rfl
      rw [this]
      exact t
    have := falls _ _ _ t'
    rw [e2, e1] at this
    exact Nat.lt_irrefl _ this
  have sub : ((List.range (L + 1)).map fun i => ((x i).1, ν (x i).1 (x i).2)) ⊆ grid := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
    exact List.mem_flatMap.2 ⟨_, all _, List.mem_map.2
      ⟨_, List.mem_range.2 (Nat.lt_succ_of_le (bdd _ _)), rfl⟩⟩
  have size : ∀ l : List M,
      (l.flatMap fun m => (List.range (h + 1)).map fun n => (m, n)).length = l.length * (h + 1) := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih => rw [List.flatMap_cons, List.length_append, ih]; simp [Nat.succ_mul]; omega
  have := length_le_of_nodup_subset nd sub
  simpa [grid, size] using this

/-- If the menu changes end already as a relation between menus, whatever the states do,
there is nothing left to ask: the whole ends. No axiom. -/
theorem ends_of_projected_menus (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop)
    (state : ∀ m, Ends (St m)) (menu : Ends fun m m' => ∃ s s', Me (m, s) (m', s')) :
    Ends (unionRel (twoLevel St Me)) := by
  refine ⟨fun c => ?_⟩
  have key : ∀ m, Acc (flip fun m m' => ∃ s s', Me (m, s) (m', s')) m → ∀ s,
      Acc (flip (unionRel (twoLevel St Me))) (m, s) := by
    intro m hm
    induction hm with
    | intro m _ ih =>
      intro s
      induction (state m).apply s with
      | intro s _ ihs =>
        refine .intro _ ?_
        rintro ⟨m', t⟩ ⟨i, hi⟩
        cases i with
        | false =>
          obtain ⟨h1, h2⟩ := hi
          cases h1
          exact ihs t h2
        | true => exact ih m' ⟨s, t, hi⟩ t
  exact key c.1 (menu.apply _) c.2

theorem allRunsFinite_of_projected_menus (St : M → Q → Q → Prop) (Me : M × Q → M × Q → Prop)
    (state : ∀ m, NoInfRun (St m)) (menu : NoInfRun fun m m' => ∃ s s', Me (m, s) (m', s')) :
    AllRunsFinite (twoLevel St Me) :=
  noInfRun_of_ends (ends_of_projected_menus St Me (fun m => ends_of_noInfRun (state m))
    (ends_of_noInfRun menu))

/-- Degenerate case. A menu step that changes the menu and nothing else, and is allowed or
not whatever the state, cannot spoil termination. -/
theorem menu_only_step (St : M → Q → Q → Prop) (P : M → M → Prop)
    (state : ∀ m, NoInfRun (St m))
    (menu : NoInfRun fun c d : M × Q => P c.1 d.1 ∧ c.2 = d.2) :
    AllRunsFinite (twoLevel St fun c d => P c.1 d.1 ∧ c.2 = d.2) := by
  rintro ⟨f, hf⟩
  refine allRunsFinite_of_projected_menus St _ state ?_ ⟨f, hf⟩
  rintro ⟨g, hg⟩
  exact menu ⟨fun k => (g k, (f 0).2), fun k => (hg k).elim fun _ h => h.elim fun _ h => ⟨h.1, rfl⟩⟩

end TwoLevel

/-- At menu `false` the state goes from `false` to `true`, at menu `true` back. -/
def toggleState (m s s' : Bool) : Prop := s = m ∧ s' = !m

/-- The menu changes once the state steps at it are done, and the state is kept. -/
def toggleMenu (c d : Bool × Bool) : Prop := c.2 = (!c.1) ∧ d = (!c.1, c.2)

theorem toggle_loop : Return toggleState toggleMenu false false false :=
  .tail (.single ⟨true, Or.inr (.single ⟨rfl, rfl⟩), rfl, rfl⟩)
    ⟨false, Or.inr (.single ⟨rfl, rfl⟩), rfl, rfl⟩

/-- Every menu ends, the menu changes alone end, the menu steps change nothing but the menu,
and the whole has an infinite run. The returns to one menu do not end. -/
theorem menu_system_infinite :
    (∀ m, NoInfRun (toggleState m)) ∧ NoInfRun toggleMenu ∧
      (∀ c d, toggleMenu c d → c.1 ≠ d.1 ∧ c.2 = d.2) ∧
      ¬ AllRunsFinite (twoLevel toggleState toggleMenu) ∧
      ¬ Interaction toggleState toggleMenu := by
  have state : ∀ m, NoInfRun (toggleState m) := by
    rintro m ⟨f, hf⟩
    have h0 := (hf 0).2
    have h1 := (hf 1).1
    rw [h0] at h1
    cases m <;> cases h1
  have no : ¬ Interaction toggleState toggleMenu := fun h =>
    h.1 false ⟨fun _ => false, fun _ => toggle_loop⟩
  refine ⟨state, ?_, ?_, fun h => no ((allRunsFinite_iff_interaction _ _ state).1 h), no⟩
  · rintro ⟨f, hf⟩
    have h1 := (hf 1).1
    rw [(hf 0).2] at h1
    have h2 := (hf 0).1
    revert h1 h2
    cases (f 0).1 <;> cases (f 0).2 <;> decide
  · rintro ⟨m, s⟩ d ⟨_, h2⟩
    subst h2
    exact ⟨show m ≠ !m by cases m <;> decide, rfl⟩

/-- State steps count down. -/
def countState (_ : Bool) (s s' : Nat) : Prop := s = s' + 1

/-- Going to menu `true` raises the state by 4, coming back lowers it by 5. -/
def liftMenu (c d : Bool × Nat) : Prop :=
  (c.1 = false ∧ d.1 = true ∧ d.2 = c.2 + 4 ∧ 0 < c.2) ∨
    (c.1 = true ∧ d.1 = false ∧ c.2 = d.2 + 5)

/-- An instance of the terms of `allRunsFinite_of_return_measures`: the state's value is the
measure at both menus, a menu step can raise it, and every return lowers it. -/
theorem return_measures_instance :
    (∀ m s s', Return countState liftMenu m s s' → s' < s) ∧ liftMenu (false, 1) (true, 5) ∧
      AllRunsFinite (twoLevel countState liftMenu) := by
  let pot : Bool × Nat → Nat := fun c => 2 * c.2 + bif c.1 then 0 else 9
  have star : ∀ m s s', Star (countState m) s s' → s' ≤ s := by
    intro m s s' h
    cases h with
    | inl e => exact Nat.le_of_eq e.symm
    | inr t =>
      induction t with
      | single h => simp only [countState] at h; omega
      | tail _ h ih => simp only [countState] at h; omega
  have one : ∀ c d, Round countState liftMenu c d → pot d < pot c := by
    rintro ⟨m, s⟩ ⟨m', s'⟩ ⟨t, hs, h⟩
    have := star _ _ _ hs
    simp only at this
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ <;> simp only at h1 h2 h3 <;> subst h1 h2 <;>
      simp only [pot, Bool.cond_true, Bool.cond_false] <;> omega
  have ret : ∀ m s s', Return countState liftMenu m s s' → s' < s := by
    intro m s s' h
    have all : ∀ c d, TransGen (Round countState liftMenu) c d → pot d < pot c := by
      intro c d t
      induction t with
      | single h => exact one _ _ h
      | tail _ h ih => exact Nat.lt_trans (one _ _ h) ih
    have := all _ _ h
    simp only [pot] at this
    omega
  refine ⟨ret, Or.inl ⟨rfl, rfl, rfl, Nat.one_pos⟩, ?_⟩
  refine allRunsFinite_of_return_measures _ _ (fun m => ?_) [false, true]
    (fun m => by cases m <;> decide) (fun _ s => s) ret
  exact noInfRun_of_ends (ends_mono (fun a b (h : a = b + 1) => h ▸ Nat.lt_succ_self b)
    (measure id).wf)

/-- Each menu allows one state step, after which a new menu opens with the state reset. -/
def climbState (_ : Nat) (s s' : Bool) : Prop := s = false ∧ s' = true
def climbMenu (c d : Nat × Bool) : Prop := c.2 = true ∧ d = (c.1 + 1, false)

/-- The second half of `Interaction` cannot be dropped: here no menu is ever seen twice. -/
theorem escape_needed :
    (∀ m, NoInfRun (climbState m)) ∧ NoInfRun climbMenu ∧
      (∀ m, NoInfRun (Return climbState climbMenu m)) ∧
      ¬ AllRunsFinite (twoLevel climbState climbMenu) := by
  have up : ∀ c d, TransGen (Round climbState climbMenu) c d → c.1 < d.1 := by
    intro c d t
    induction t with
    | single h => obtain ⟨_, _, _, h⟩ := h; subst h; exact Nat.lt_succ_self _
    | tail _ h ih => obtain ⟨_, _, _, h⟩ := h; subst h; exact Nat.lt_succ_of_lt ih
  have state : ∀ m, NoInfRun (climbState m) := by
    rintro m ⟨f, hf⟩
    have h0 := (hf 0).2
    have h1 := (hf 1).1
    rw [h0] at h1
    cases h1
  refine ⟨state, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 := (hf 1).1
    rw [(hf 0).2] at h1
    cases h1
  · rintro m ⟨f, hf⟩
    exact Nat.lt_irrefl m (up (m, f 0) (m, f 1) (hf 0))
  · intro h
    refine ((allRunsFinite_iff_interaction _ _ state).1 h).2
      ⟨fun k => (k, false), fun k => .single ⟨true, Or.inr (.single ⟨rfl, rfl⟩), rfl, rfl⟩,
        fun _ _ h => h⟩

/-! ## 032.06 Converses and countably many relations -/

/-- From termination alone the closure itself is the cover, so one relation is enough. -/
theorem finite_cover_of_allRunsFinite {ι : Type v} (R : ι → C → C → Prop) (h : AllRunsFinite R) :
    ∃ T : Fin 1 → C → C → Prop, (∀ j, NoInfRun (T j)) ∧ CoversClosure R T :=
  ⟨fun _ => TransGen (unionRel R), fun _ => noInfRun_transGen h, fun _ _ t => ⟨0, t⟩⟩

/-- Some run of `n` steps starts at `a`. -/
def HasRun (S : C → C → Prop) : Nat → C → Prop
  | 0, _ => True
  | n + 1, a => ∃ b, S a b ∧ HasRun S n b

theorem HasRun.shorter {S : C → C → Prop} : ∀ {n k : Nat} {a : C}, k ≤ n → HasRun S n a → HasRun S k a
  | _, 0, _, _, _ => trivial
  | _ + 1, _ + 1, _, h, ⟨b, hb, hr⟩ => ⟨b, hb, hr.shorter (Nat.le_of_succ_le_succ h)⟩

theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ k, k < n → ¬ P k := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨n, pn⟩ := h
  have : ∀ n, ¬ P n := fun n => Nat.strongRecOn n fun n ih pn => hn ⟨n, pn, ih⟩
  exact this n pn

/-- When one measure into `Nat` exists: exactly when each configuration has a bound on the
runs that start there. This is more than termination. -/
theorem nat_measure_iff_bounded_runs (S : C → C → Prop) :
    (∃ μ : C → Nat, ∀ a b, S a b → μ b < μ a) ↔ ∀ a, ∃ n, ¬ HasRun S n a := by
  constructor
  · rintro ⟨μ, hμ⟩ a
    have key : ∀ n a, HasRun S n a → n ≤ μ a := by
      intro n
      induction n with
      | zero => exact fun _ _ => Nat.zero_le _
      | succ n ih => exact fun a ⟨b, hb, hr⟩ => Nat.lt_of_le_of_lt (ih b hr) (hμ a b hb)
    exact ⟨μ a + 1, fun h => Nat.not_succ_le_self _ (key _ _ h)⟩
  · intro h
    have least := fun a => exists_least (h a)
    refine ⟨fun a => Classical.choose (least a), fun a b hab => ?_⟩
    have ha := (Classical.choose_spec (least a)).1
    have hb := (Classical.choose_spec (least b)).2
    show Classical.choose (least b) < Classical.choose (least a)
    refine Nat.lt_of_not_le fun hle => ?_
    generalize Classical.choose (least a) = na at ha hle
    cases na with
    | zero => exact ha trivial
    | succ n => exact hb n hle fun hr => ha ⟨b, hab, hr⟩

/-- Finitely many next configurations, listed. -/
def FinitelyBranching (S : C → C → Prop) : Prop := ∀ a, ∃ l : List C, ∀ b, S a b → b ∈ l

theorem nat_measure_of_finitely_branching {ι : Type v} (R : ι → C → C → Prop)
    (fin : FinitelyBranching (unionRel R)) (h : AllRunsFinite R) :
    ∃ μ : C → Nat, ∀ a b, unionRel R a b → μ b < μ a := by
  refine (nat_measure_iff_bounded_runs _).2 fun a => ?_
  induction (ends_of_noInfRun h).apply a with
  | intro a _ ih =>
    obtain ⟨l, hl⟩ := fin a
    have low : ∀ l : List C, ∃ n, ∀ b, b ∈ l → unionRel R a b → ¬ HasRun (unionRel R) n b := by
      intro l
      induction l with
      | nil => exact ⟨0, fun _ h => nomatch h⟩
      | cons c l ihl =>
        obtain ⟨n, hn⟩ := ihl
        by_cases hc : unionRel R a c
        · obtain ⟨k, hk⟩ := ih c hc
          refine ⟨max n k, fun b hb hab hr => ?_⟩
          cases hb with
          | head => exact hk (hr.shorter (Nat.le_max_right _ _))
          | tail _ hb => exact hn b hb hab (hr.shorter (Nat.le_max_left _ _))
        · refine ⟨n, fun b hb hab => ?_⟩
          cases hb with
          | head => exact (hc hab).elim
          | tail _ hb => exact hn b hb hab
    obtain ⟨n, hn⟩ := low l
    exact ⟨n + 1, fun ⟨b, hb, hr⟩ => hn b (hl b hb) hb hr⟩

/-- `none` may jump to any number; numbers count down. -/
def jump (_ : Fin 1) : Option Nat → Option Nat → Prop
  | none, b => b ≠ none
  | some a, b => ∃ n, b = some n ∧ a = n + 1

/-- It ends, two measures into `Nat` cover its closure, one from `{0, 1}`, and still no
single measure into `Nat` falls at every step. So with unbounded measures no function
of the starting configuration bounds the length of a run. -/
theorem no_nat_measure_infinitely_branching :
    AllRunsFinite jump ∧
      (∃ μ : Fin 2 → Option Nat → Nat, (∀ c, μ 0 c ≤ 1) ∧
        CoversClosure jump fun j a b => μ j b < μ j a) ∧
      (∀ n, HasRun (unionRel jump) n none) ∧
      ¬ ∃ μ : Option Nat → Nat, ∀ a b, unionRel jump a b → μ b < μ a := by
  let μ : Fin 2 → Option Nat → Nat := fun j c =>
    match j, c with
    | 0, none => 1
    | 0, some _ => 0
    | 1, none => 0
    | 1, some k => k
  have inv : ∀ a b, TransGen (unionRel jump) a b →
      ∃ n, b = some n ∧ ∀ k, a = some k → n < k := by
    intro a b t
    have one : ∀ a b, unionRel jump a b → ∃ n, b = some n ∧ ∀ k, a = some k → n < k := by
      rintro a b ⟨_, h⟩
      cases a with
      | none =>
        cases b with
        | none => exact (h rfl).elim
        | some n => exact ⟨n, rfl, fun _ h => nomatch h⟩
      | some a =>
        obtain ⟨n, hb, ha⟩ := h
        exact ⟨n, hb, fun k hk => by cases hk; omega⟩
    induction t with
    | single h => exact one _ _ h
    | tail _ h ih =>
      obtain ⟨n, hn, hk⟩ := ih
      obtain ⟨n', hn', hk'⟩ := one _ _ h
      exact ⟨n', hn', fun k e => Nat.lt_trans (hk' n hn) (hk k e)⟩
  have cover : CoversClosure jump fun j a b => μ j b < μ j a := by
    intro a b t
    obtain ⟨n, hb, hk⟩ := inv a b t
    subst hb
    cases a with
    | none => exact ⟨0, Nat.zero_lt_one⟩
    | some k => exact ⟨1, hk k rfl⟩
  have down : ∀ n k, n ≤ k → HasRun (unionRel jump) n (some k) := by
    intro n
    induction n with
    | zero => exact fun _ _ => trivial
    | succ n ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k => exact ⟨some k, ⟨0, k, rfl, rfl⟩, ih k (Nat.le_of_succ_le_succ hk)⟩
  have long : ∀ n, HasRun (unionRel jump) n none := by
    intro n
    cases n with
    | zero => trivial
    | succ n => exact ⟨some n, ⟨0, fun h => nomatch h⟩, down n n (Nat.le_refl n)⟩
  refine ⟨noInfRun_of_ends (ends_of_measures jump μ cover), ⟨μ, fun c => ?_, cover⟩, long, ?_⟩
  · cases c with
    | none => exact Nat.le_refl 1
    | some _ => exact Nat.zero_le 1
  · intro h
    obtain ⟨n, hn⟩ := (nat_measure_iff_bounded_runs _).1 h none
    exact hn (long n)

/-- `0 → 1 → 2 → ...` -/
def climb (_ : Fin 1) (a b : Nat) : Prop := b = a + 1

/-- Countably many ending relations can cover the closure of an endless system, even when
the first configuration alone tells which one applies. -/
theorem countable_cover_fails :
    ∃ T : Nat → Nat → Nat → Prop, (∀ j, NoInfRun (T j)) ∧
      (∀ a b, TransGen (unionRel climb) a b → T a a b) ∧ CoversClosure climb T ∧
      ¬ AllRunsFinite climb := by
  have up : ∀ a b, TransGen (unionRel climb) a b → a < b := by
    intro a b t
    induction t with
    | single h => obtain ⟨_, h⟩ := h; exact h ▸ Nat.lt_succ_self _
    | tail _ h ih => obtain ⟨_, h⟩ := h; exact h ▸ Nat.lt_succ_of_lt ih
  refine ⟨fun j a b => a = j ∧ a < b, ?_, fun a b t => ⟨rfl, up a b t⟩,
    fun a b t => ⟨a, rfl, up a b t⟩, fun h => h ⟨id, fun _ => ⟨0, rfl⟩⟩⟩
  rintro j ⟨f, hf⟩
  have h0 : f 0 = j ∧ f 0 < f 1 := hf 0
  have h1 : f 1 = j ∧ f 1 < f 2 := hf 1
  omega

/-- What must be added: from each start, finitely many of the relations cover everything
that happens later. The condition is exact. Any number of step relations is allowed. -/
theorem countable_cover_with {ι : Type v} (R : ι → C → C → Prop) :
    AllRunsFinite R ↔
      ∃ T : Nat → C → C → Prop, (∀ j, NoInfRun (T j)) ∧
        ∀ a, ∃ n, ∀ b c, Star (unionRel R) a b → TransGen (unionRel R) b c → ∃ j, j < n ∧ T j b c := by
  constructor
  · exact fun h => ⟨fun _ => TransGen (unionRel R), fun _ => noInfRun_transGen h,
      fun _ => ⟨1, fun _ _ _ t => ⟨0, Nat.zero_lt_one, t⟩⟩⟩
  · rintro ⟨T, hT, hc⟩ ⟨f, hf⟩
    obtain ⟨n, hn⟩ := hc (f 0)
    let S : C → C → Prop := fun b c => Star (unionRel R) (f 0) b ∧ unionRel R b c
    have cover : ∀ b c, TransGen S b c → ∃ j : Fin n, T j b c := by
      intro b c t
      have hb : Star (unionRel R) (f 0) b := by
        induction t with
        | single h => exact h.1
        | tail _ _ ih => exact ih
      obtain ⟨j, hj, h⟩ := hn b c hb (transGen_mono (fun _ _ h => h.2) t)
      exact ⟨⟨j, hj⟩, h⟩
    refine noInfRun_of_ends (ends_of_cover (fun j : Fin n => T j)
      (fun j => ends_of_noInfRun (hT j)) cover) ⟨f, fun k => ⟨?_, hf k⟩⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (run_transGen_lt hf (Nat.succ_pos k))

/-! ## 032.07 Finite carrier: a rank or a cycle -/

/-- Consecutive entries are steps. -/
def Linked (S : C → C → Prop) : List C → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => S a b ∧ Linked S (b :: l)

/-- `a, ..., a` with at least one step. -/
def IsCycle (S : C → C → Prop) (l : List C) : Prop := ∃ a mid, l = a :: (mid ++ [a]) ∧ Linked S l

inductive Outcome (C : Type u)
  | rank (r : C → Nat)
  | cycle (l : List C)

section FiniteCarrier

variable [DecidableEq C] (step : C → C → Bool) (elems : List C)

/-- What is left after `k` rounds of striking out configurations with no step to one that is left. -/
def survive : Nat → List C
  | 0 => elems
  | k + 1 => let l := survive k; l.filter fun a => l.any (step a)

/-- Rounds below `k` that `a` survives. -/
def roundsSurvived : Nat → C → Nat
  | 0, _ => 0
  | k + 1, a => roundsSurvived k a + if a ∈ survive step elems k then 1 else 0

/-- A walk of `k` steps from a configuration that survives `k` rounds. -/
def trace : Nat → C → List C
  | 0, a => [a]
  | k + 1, a => a :: match (survive step elems k).find? (step a) with
    | some b => trace k b
    | none => []

/-- The entries up to and with the first `a`. -/
def upTo (a : C) : List C → List C
  | [] => []
  | b :: l => if b = a then [b] else b :: upTo a l

def findCycle : List C → List C
  | [] => []
  | a :: l => if a ∈ l then a :: upTo a l else findCycle l

/-- Strike out for as many rounds as there are configurations. Nothing left: the rounds
survived are a rank. Something left: a walk from it must repeat. -/
def rankOrCycle : Outcome C :=
  match survive step elems elems.length with
  | [] => .rank (roundsSurvived step elems elems.length)
  | a :: _ => .cycle (findCycle (trace step elems elems.length a))

omit [DecidableEq C] in
theorem survive_succ {k : Nat} {a : C} :
    a ∈ survive step elems (k + 1) ↔
      a ∈ survive step elems k ∧ ∃ b, b ∈ survive step elems k ∧ step a b = true := by
  simp [survive, List.mem_filter, List.any_eq_true]

omit [DecidableEq C] in
theorem survive_back (all : ∀ a, a ∈ elems) {a b : C} (h : step a b = true) :
    ∀ k, b ∈ survive step elems k → a ∈ survive step elems (k + 1)
  | 0, hb => (survive_succ step elems).2 ⟨all a, b, hb, h⟩
  | k + 1, hb => (survive_succ step elems).2
      ⟨survive_back all h k ((survive_succ step elems).1 hb).1, b, hb, h⟩

theorem roundsSurvived_falls (all : ∀ a, a ∈ elems) {a b : C} (h : step a b = true) :
    ∀ k, roundsSurvived step elems k b + 1 ≤ roundsSurvived step elems (k + 1) a
  | 0 => by simp [roundsSurvived, survive, all a]
  | k + 1 => by
    have ih := roundsSurvived_falls all h k
    rw [roundsSurvived, roundsSurvived.eq_def _ _ (k + 1 + 1)]
    by_cases hb : b ∈ survive step elems k
    · have ha := survive_back step elems all h k hb
      simp only [hb, ha, ite_true]
      omega
    · simp only [hb, ite_false]
      omega

omit [DecidableEq C] in
theorem trace_spec (S : C → C → Prop) (hS : ∀ a b, step a b = true → S a b) :
    ∀ k a, a ∈ survive step elems k →
      (trace step elems k a).length = k + 1 ∧ Linked S (trace step elems k a) ∧
        ∃ l, trace step elems k a = a :: l
  | 0, _, _ => ⟨rfl, trivial, _, rfl⟩
  | k + 1, a, h => by
    obtain ⟨_, b, hb, hab⟩ := (survive_succ step elems).1 h
    cases hf : (survive step elems k).find? (step a) with
    | none => exact (List.find?_eq_none.1 hf b hb hab).elim
    | some c =>
      have ih := trace_spec S hS k c (List.mem_of_find?_eq_some hf)
      obtain ⟨h1, h2, l, h3⟩ := ih
      have sc : S a c := hS _ _ (List.find?_some hf)
      simp only [trace, hf]
      refine ⟨by simp [h1], ?_, _, rfl⟩
      rw [h3] at h2 ⊢
      exact ⟨sc, h2⟩

omit [DecidableEq C] in
theorem linked_tail {S : C → C → Prop} {a : C} {l : List C} (h : Linked S (a :: l)) : Linked S l := by
  cases l with
  | nil => trivial
  | cons b l => exact h.2

omit [DecidableEq C] in
theorem linked_transGen {S : C → C → Prop} {b : C} : ∀ (l : List C) (a : C),
    Linked S (a :: (l ++ [b])) → TransGen S a b
  | [], _, h => .single h.1
  | c :: l, _, h => transGen_trans (.single h.1) (linked_transGen l c h.2)

theorem upTo_spec {S : C → C → Prop} (a : C) : ∀ (l : List C) (c : C), a ∈ l → Linked S (c :: l) →
    (∃ mid, upTo a l = mid ++ [a]) ∧ Linked S (c :: upTo a l)
  | [], _, h, _ => nomatch h
  | b :: l, c, h, hl => by
    by_cases e : b = a
    · subst e
      simp only [upTo, ite_true]
      exact ⟨⟨[], rfl⟩, hl.1, trivial⟩
    · have hm : a ∈ l := by
        cases h with
        | head => exact (e rfl).elim
        | tail _ h => exact h
      obtain ⟨⟨mid, hmid⟩, hlink⟩ := upTo_spec a l b hm hl.2
      simp only [upTo, e, ite_false]
      exact ⟨⟨b :: mid, by rw [hmid]; rfl⟩, hl.1, hlink⟩

theorem findCycle_spec {S : C → C → Prop} : ∀ l : List C, Linked S l → ¬ l.Nodup →
    IsCycle S (findCycle l)
  | [], _, h => (h List.nodup_nil).elim
  | a :: l, hl, h => by
    by_cases ha : a ∈ l
    · obtain ⟨⟨mid, hmid⟩, hlink⟩ := upTo_spec a l a ha hl
      simp only [findCycle, ha, ite_true]
      exact ⟨a, mid, by rw [hmid], hlink⟩
    · simp only [findCycle, ha, ite_false]
      exact findCycle_spec l (linked_tail hl) fun hn => h (List.nodup_cons.2 ⟨ha, hn⟩)

end FiniteCarrier

section FiniteSystem

variable [DecidableEq C] {n : Nat} (R : Fin n → C → C → Prop) [∀ i a b, Decidable (R i a b)]
  (elems : List C)

/-- The mixed step as a Boolean test. -/
def mixedStep (a b : C) : Bool := decide (∃ i, R i a b)

theorem rankOrCycle_rank_spec (all : ∀ a, a ∈ elems) {r : C → Nat}
    (h : rankOrCycle (mixedStep R) elems = .rank r) : ∀ a b, unionRel R a b → r b < r a := by
  intro a b hab
  have hs : mixedStep R a b = true := decide_eq_true hab
  unfold rankOrCycle at h
  split at h
  · rename_i he
    cases h
    have key := roundsSurvived_falls (mixedStep R) elems all hs elems.length
    rw [roundsSurvived, he] at key
    simpa [Nat.lt_iff_add_one_le] using key
  · cases h

theorem rankOrCycle_cycle_spec (all : ∀ a, a ∈ elems) {l : List C}
    (h : rankOrCycle (mixedStep R) elems = .cycle l) : IsCycle (unionRel R) l := by
  unfold rankOrCycle at h
  split at h
  · cases h
  · rename_i a t he
    cases h
    obtain ⟨h1, h2, _⟩ := trace_spec (mixedStep R) elems (unionRel R)
      (fun a b h => of_decide_eq_true (p := ∃ i, R i a b) h) elems.length a (he ▸ List.mem_cons_self)
    refine findCycle_spec _ h2 fun nd => ?_
    have := length_le_of_nodup_subset nd fun x _ => all x
    omega

omit [DecidableEq C] in
theorem not_ends_of_cycle {S : C → C → Prop} {l : List C} (h : IsCycle S l) : ¬ Ends S := by
  obtain ⟨a, mid, e, hl⟩ := h
  subst e
  exact not_ends_of_loop (linked_transGen mid a hl)

/-- Termination on a finite carrier, for the inductive notion. No choice. -/
theorem ends_iff_rank (all : ∀ a, a ∈ elems) :
    Ends (unionRel R) ↔ ∃ r, rankOrCycle (mixedStep R) elems = .rank r := by
  constructor
  · intro e
    cases h : rankOrCycle (mixedStep R) elems with
    | rank r => exact ⟨r, rfl⟩
    | cycle l => exact (not_ends_of_cycle (rankOrCycle_cycle_spec R elems all h) e).elim
  · rintro ⟨r, h⟩
    exact ends_mono (rankOrCycle_rank_spec R elems all h) (measure r).wf

theorem allRunsFinite_iff_rank (all : ∀ a, a ∈ elems) :
    AllRunsFinite R ↔ ∃ r, rankOrCycle (mixedStep R) elems = .rank r :=
  (noInfRun_iff_wellFounded_flip _).trans (ends_iff_rank R elems all)

/-- Running `rankOrCycle` decides ending. No choice. -/
def decideEnds (all : ∀ a, a ∈ elems) : Decidable (Ends (unionRel R)) :=
  match h : rankOrCycle (mixedStep R) elems with
  | .rank r => isTrue ((ends_iff_rank R elems all).2 ⟨r, h⟩)
  | .cycle _ => isFalse (not_ends_of_cycle (rankOrCycle_cycle_spec R elems all h))

/-- The same verdict for infinite runs. Its correctness proof is classical. -/
def decideAllRunsFinite (all : ∀ a, a ∈ elems) : Decidable (AllRunsFinite R) :=
  match h : rankOrCycle (mixedStep R) elems with
  | .rank r => isTrue ((allRunsFinite_iff_rank R elems all).2 ⟨r, h⟩)
  | .cycle _ => isFalse fun hf =>
      not_ends_of_cycle (rankOrCycle_cycle_spec R elems all h) (ends_of_noInfRun hf)

end FiniteSystem

/-! ### Two runs of the procedure, by kernel reduction -/

/-- `Sum`-valued view of an outcome: the ranks along `elems`, or the cycle. -/
def Outcome.show {C : Type u} (elems : List C) : Outcome C → Sum (List Nat) (List C)
  | .rank r => .inl (elems.map r)
  | .cycle l => .inr l

/-- `3 → 1`, `3 → 2` and `2 → 1`, `1 → 0`, in two relations. -/
def exampleEnds (i : Fin 2) (a b : Fin 4) : Prop :=
  match i with
  | 0 => a = 3 ∧ (b = 1 ∨ b = 2)
  | 1 => (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 0)

instance : ∀ i a b, Decidable (exampleEnds i a b)
  | 0, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | 1, _, _ => inferInstanceAs (Decidable (_ ∨ _))

/-- `0 → 1 → 2` in one relation and `2 → 1`, `3 → 0` in the other. -/
def exampleLoops (i : Fin 2) (a b : Fin 4) : Prop :=
  match i with
  | 0 => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  | 1 => (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 0)

instance : ∀ i a b, Decidable (exampleLoops i a b)
  | 0, _, _ => inferInstanceAs (Decidable (_ ∨ _))
  | 1, _, _ => inferInstanceAs (Decidable (_ ∨ _))

theorem exampleEnds_outcome :
    (rankOrCycle (mixedStep exampleEnds) [0, 1, 2, 3]).show [0, 1, 2, 3] = .inl [1, 2, 3, 4] := by
  decide

theorem exampleLoops_outcome :
    (rankOrCycle (mixedStep exampleLoops) [0, 1, 2, 3]).show [0, 1, 2, 3] = .inr [1, 2, 1] := by
  decide

end TerminationUnderRevision

#print axioms TerminationUnderRevision.noInfRun_iff_wellFounded_flip
#print axioms TerminationUnderRevision.noInfRun_to_ends_gives_runs
#print axioms TerminationUnderRevision.ends_iff_finite_cover
#print axioms TerminationUnderRevision.wellFounded_union_of_almostFull_cover
#print axioms TerminationUnderRevision.almostFull_cover_noInfRun
#print axioms TerminationUnderRevision.almostFull_compl_of_ends
#print axioms TerminationUnderRevision.allRunsFinite_iff_finite_cover
#print axioms TerminationUnderRevision.ends_of_measures
#print axioms TerminationUnderRevision.dies_iff_no_linked_sequence
#print axioms TerminationUnderRevision.infinite_ramsey_pairs
#print axioms TerminationUnderRevision.two_wf_union_infinite
#print axioms TerminationUnderRevision.union_cover_proves_nothing
#print axioms TerminationUnderRevision.allRunsFinite_zero
#print axioms TerminationUnderRevision.allRunsFinite_of_isEmpty
#print axioms TerminationUnderRevision.run_length_le_prod
#print axioms TerminationUnderRevision.run_length_le
#print axioms TerminationUnderRevision.run_length_lower_prod
#print axioms TerminationUnderRevision.run_length_lower_family
#print axioms TerminationUnderRevision.ends_twoLevel_iff_round
#print axioms TerminationUnderRevision.allRunsFinite_iff_interaction
#print axioms TerminationUnderRevision.allRunsFinite_iff_returns_end
#print axioms TerminationUnderRevision.allRunsFinite_of_return_measures
#print axioms TerminationUnderRevision.rounds_le
#print axioms TerminationUnderRevision.ends_of_projected_menus
#print axioms TerminationUnderRevision.menu_only_step
#print axioms TerminationUnderRevision.menu_system_infinite
#print axioms TerminationUnderRevision.return_measures_instance
#print axioms TerminationUnderRevision.escape_needed
#print axioms TerminationUnderRevision.finite_cover_of_allRunsFinite
#print axioms TerminationUnderRevision.nat_measure_iff_bounded_runs
#print axioms TerminationUnderRevision.nat_measure_of_finitely_branching
#print axioms TerminationUnderRevision.no_nat_measure_infinitely_branching
#print axioms TerminationUnderRevision.countable_cover_fails
#print axioms TerminationUnderRevision.countable_cover_with
#print axioms TerminationUnderRevision.rankOrCycle_rank_spec
#print axioms TerminationUnderRevision.rankOrCycle_cycle_spec
#print axioms TerminationUnderRevision.ends_iff_rank
#print axioms TerminationUnderRevision.allRunsFinite_iff_rank
#print axioms TerminationUnderRevision.decideEnds
#print axioms TerminationUnderRevision.exampleEnds_outcome
#print axioms TerminationUnderRevision.exampleLoops_outcome
