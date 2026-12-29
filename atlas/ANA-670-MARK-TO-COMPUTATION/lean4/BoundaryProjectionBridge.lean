/-
Copyright (c) 2026 Omega Codex. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omega Codex Contributors
-/

import FromU0ToComputation.MultiwayCausalInvariance
import FromU0ToComputation.QuantumCircuitBridge

set_option autoImplicit false

/-!
# Unified Finite Boundary Projection (`q_* w`) Across Multiway Histories and `ℤ[i]` Amplitudes

Instantiates the shared finite pushforward interface
`(q_* w)(b) = ∑_{e ∈ carrier, q(e) = b} w(e)` (`DER-44992`, root mirror
`Computation.BoundaryProjectionBridge`) directly on the `FromU0ToComputation` types:

1. **Four `CommAddMonoid` Targets Plus Separate Ordered-List Retention:** Boolean support
   `boolOrMonoid` (`CanReach` / `NP`), natural multiplicity `natAddMonoid` (`#P` / schedule
   counting), signed integer sum `intAddMonoid` (`GapP` / matchgates), and Gaussian-integer
   amplitude `giAddMonoid` (`QuantumCircuitBridge.GI` = `ℤ[i]`), alongside separate
   order-preserving witness-fibre filtering `pathListPushforward` (whose `.length` maps to
   `natAddMonoid` while ordered concatenation fails grouped composition:
   `ordered_list_pushforward_noncomm_counterexample`).
2. **Functoriality & Homomorphism Commutation on `CommAddMonoid` (`pushforward_comp`,
   `pushforward_hom`, `support_pushforward_commutes`):** `(f ∘ q)_* w = f_* (q_* w)` and
   `σ(q_* w) = q_* (σ ∘ w)` for `sigmaNat : Nat → Bool`, contrasted with destructive `Int` and
   `GI` cancellation (`signed_and_gi_cancellation_break_support`).
3. **Mazurkiewicz `HistoryEqv` Quotient Accounting (`historySetoid`,
   `swap2_schedule_vs_history_class_counts`):** on `swap2Sys` from `[false, true, false, true]`
   to `[true, false, true, false]`, the two ordered schedules `swap2Path02` (`0;2`) and
   `swap2Path20` (`2;0`) are distinct as `MPath` schedules (`swap2Path02 ≠ swap2Path20`) and
   yield schedule pushforward `2`, yet project to the **same** `HistoryClass` in
   `Quotient (historySetoid swap2Sys _ _)` (` causal-class pushforward = 1`), while path length
   and per-label counts descend fibre-constantly to `HistoryClass`.
4. **Fibre-Constant Descent vs. Fibre Aggregation (`fibre_descent_vs_fibre_aggregation`):**
   separates `DescendsAlong q w` (`∃ wBar, w = wBar ∘ q`, requiring constancy on every `q`-fibre)
   from `pushforward M carrier q w` (defined even when `w` varies across `q`-fibres).

Core Lean 4.33.0 only; zero Mathlib; axioms subset of `[propext, Quot.sound]`.
-/

namespace FromU0ToComputation.BoundaryProjectionBridge

open FromU0ToComputation.MultiwayCausalInvariance
open FromU0ToComputation.QuantumCircuitBridge

/-! ## 1. Commutative Additive Monoid Targets and Finite Pushforward `q_* w` -/

structure CommAddMonoid (S : Type) where
  zero : S
  add : S → S → S
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

def boolOrMonoid : CommAddMonoid Bool where
  zero := false
  add := (· || ·)
  add_zero x := by cases x <;> rfl
  zero_add x := by cases x <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

def natAddMonoid : CommAddMonoid Nat where
  zero := 0
  add := (· + ·)
  add_zero := Nat.add_zero
  zero_add := Nat.zero_add
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc

def intAddMonoid : CommAddMonoid Int where
  zero := 0
  add := (· + ·)
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc

def giAddMonoid : CommAddMonoid GI where
  zero := GI.zero
  add := GI.add
  add_zero := GI.add_zero
  zero_add := GI.zero_add
  add_comm := GI.add_comm
  add_assoc := GI.add_assoc

def sigmaNat : Nat → Bool
  | 0 => false
  | _ + 1 => true

theorem sigmaNat_add (a b : Nat) : sigmaNat (a + b) = (sigmaNat a || sigmaNat b) := by
  cases a <;> cases b <;> rfl

def pathListPushforward {E B : Type} [DecidableEq B] (carrier : List E) (q : E → B) (b : B) :
    List E :=
  carrier.filter fun e => decide (q e = b)

def finSum {α S : Type} (M : CommAddMonoid S) : List α → (α → S) → S
  | [], _ => M.zero
  | x :: xs, f => M.add (f x) (finSum M xs f)

def pushforward {E B S : Type} [DecidableEq B] (M : CommAddMonoid S)
    (carrier : List E) (q : E → B) (w : E → S) (b : B) : S :=
  finSum M (carrier.filter fun e => decide (q e = b)) w

theorem finSum_zero {α S : Type} (M : CommAddMonoid S) :
    ∀ (xs : List α), finSum M xs (fun _ => M.zero) = M.zero
  | [] => rfl
  | _ :: rest => by simp only [finSum, M.zero_add, finSum_zero M rest]

theorem finSum_congr {α S : Type} (M : CommAddMonoid S) :
    ∀ (xs : List α) {f g : α → S}, (∀ x ∈ xs, f x = g x) → finSum M xs f = finSum M xs g
  | [], _, _, _ => rfl
  | x :: rest, _, _, h => by
    simp only [finSum]
    rw [h x (List.mem_cons_self ..),
        finSum_congr M rest (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem finSum_point_indicator {B S : Type} [DecidableEq B] (M : CommAddMonoid S)
    (b₀ : B) (val : S) :
    ∀ {bs : List B}, bs.Nodup → b₀ ∈ bs →
      finSum M bs (fun b => if b = b₀ then val else M.zero) = val := by
  intro bs hnd hmem
  induction bs with
  | nil => exact nomatch hmem
  | cons b rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [finSum]
    by_cases hb : b = b₀
    · subst hb
      rw [if_pos rfl]
      have hrest0 : finSum M rest (fun y => if y = b then val else M.zero) = M.zero := by
        rw [finSum_congr M rest (g := fun _ => M.zero)]
        · exact finSum_zero M rest
        · intro y hy
          have hne : y ≠ b := fun h => hnd.1 (h ▸ hy)
          rw [if_neg hne]
      rw [hrest0, M.add_zero]
    · rw [if_neg hb, M.zero_add]
      have hr : b₀ ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hb
        · exact hr
      exact ih hnd.2 hr

private theorem filter_cons_eq {α : Type} (p : α → Bool) (x : α) (xs : List α) :
    (x :: xs).filter p = if p x then x :: xs.filter p else xs.filter p := by
  cases hp : p x <;> simp [List.filter, hp]

private theorem nodup_filter_pred {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xr, hnd => by
    rw [List.nodup_cons] at hnd
    rw [filter_cons_eq]
    cases p x with
    | false => exact nodup_filter_pred p hnd.2
    | true =>
      simp only [ite_true, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_pred p hnd.2⟩

/-! ## 2. Functoriality and Monoid Homomorphisms vs. Cancellation -/

theorem pushforward_comp {E B C S : Type} [DecidableEq B] [DecidableEq C]
    (M : CommAddMonoid S) (carrier : List E) (bs : List B)
    (hbs_nd : bs.Nodup) (q : E → B) (hq_mem : ∀ e ∈ carrier, q e ∈ bs)
    (f : B → C) (w : E → S) (c : C) :
    pushforward M carrier (fun e => f (q e)) w c =
      pushforward M bs f (pushforward M carrier q w) c := by
  unfold pushforward
  induction carrier with
  | nil =>
    have hnil : ([] : List E).filter (fun e => decide (f (q e) = c)) = [] := rfl
    have hnil_b : ∀ b : B, ([] : List E).filter (fun e => decide (q e = b)) = [] := fun _ => rfl
    rw [hnil, finSum_congr M (bs.filter fun e => decide (f e = c))
      (g := fun _ => M.zero) (fun b _ => by rw [hnil_b b]; rfl), finSum_zero M]
    rfl
  | cons e rest ih =>
    have hrest_mem : ∀ e' ∈ rest, q e' ∈ bs :=
      fun e' he' => hq_mem e' (List.mem_cons_of_mem _ he')
    have hih := ih hrest_mem
    have he_bs : q e ∈ bs := hq_mem e (List.mem_cons_self ..)
    have hadd_sum : ∀ (xs : List B) (g₁ g₂ : B → S),
        finSum M xs (fun b => M.add (g₁ b) (g₂ b)) =
          M.add (finSum M xs g₁) (finSum M xs g₂) := by
      intro xs g₁ g₂
      induction xs with
      | nil => simp only [finSum, M.add_zero]
      | cons x xr ihx =>
        simp only [finSum, ihx]
        calc
          M.add (M.add (g₁ x) (g₂ x)) (M.add (finSum M xr g₁) (finSum M xr g₂))
            = M.add (g₁ x) (M.add (g₂ x) (M.add (finSum M xr g₁) (finSum M xr g₂))) := by
                rw [M.add_assoc (g₁ x)]
          _ = M.add (g₁ x) (M.add (M.add (g₂ x) (finSum M xr g₁)) (finSum M xr g₂)) := by
                rw [← M.add_assoc (g₂ x)]
          _ = M.add (g₁ x) (M.add (M.add (finSum M xr g₁) (g₂ x)) (finSum M xr g₂)) := by
                rw [M.add_comm (g₂ x) (finSum M xr g₁)]
          _ = M.add (g₁ x) (M.add (finSum M xr g₁) (M.add (g₂ x) (finSum M xr g₂))) := by
                rw [M.add_assoc (finSum M xr g₁)]
          _ = M.add (M.add (g₁ x) (finSum M xr g₁)) (M.add (g₂ x) (finSum M xr g₂)) := by
                rw [← M.add_assoc (g₁ x)]
    have hsplit_rhs : ∀ b : B,
        finSum M ((e :: rest).filter fun x => decide (q x = b)) w =
          M.add (if b = q e then w e else M.zero)
                (finSum M (rest.filter fun x => decide (q x = b)) w) := by
      intro b
      rw [filter_cons_eq]
      by_cases hqb : q e = b
      · simp only [decide_eq_true hqb, ite_true]
        rw [if_pos hqb.symm]; rfl
      · simp only [decide_eq_false hqb, Bool.false_eq_true, ite_false]
        rw [if_neg (fun h => hqb h.symm), M.zero_add]
    have hrhs_congr := finSum_congr M (bs.filter fun b => decide (f b = c))
      (fun b _ => hsplit_rhs b)
    rw [hrhs_congr, hadd_sum, ← hih]
    have hbsF_nd : (bs.filter fun b => decide (f b = c)).Nodup :=
      nodup_filter_pred _ hbs_nd
    rw [filter_cons_eq]
    by_cases hfc : f (q e) = c
    · simp only [decide_eq_true hfc, ite_true]
      dsimp only [finSum]
      have hmemF : q e ∈ bs.filter (fun b => decide (f b = c)) :=
        List.mem_filter.mpr ⟨he_bs, decide_eq_true hfc⟩
      rw [finSum_point_indicator M (q e) (w e) hbsF_nd hmemF]
    · simp only [decide_eq_false hfc, Bool.false_eq_true, ite_false]
      have h0 : finSum M (bs.filter fun b => decide (f b = c))
          (fun b => if b = q e then w e else M.zero) = M.zero := by
        rw [finSum_congr M _ (g := fun _ => M.zero)]
        · exact finSum_zero M _
        · intro b hb
          have hfb : f b = c := of_decide_eq_true (List.mem_filter.mp hb).2
          have hne : b ≠ q e := fun h => hfc (h ▸ hfb)
          rw [if_neg hne]
      rw [h0, M.zero_add]

theorem pushforward_hom {E B S₁ S₂ : Type} [DecidableEq B]
    (M₁ : CommAddMonoid S₁) (M₂ : CommAddMonoid S₂)
    (φ : S₁ → S₂) (hzero : φ M₁.zero = M₂.zero)
    (hadd : ∀ x y, φ (M₁.add x y) = M₂.add (φ x) (φ y))
    (carrier : List E) (q : E → B) (w : E → S₁) (b : B) :
    φ (pushforward M₁ carrier q w b) = pushforward M₂ carrier q (fun e => φ (w e)) b := by
  unfold pushforward
  have hsum : ∀ xs : List E, φ (finSum M₁ xs w) = finSum M₂ xs (fun e => φ (w e)) := by
    intro xs
    induction xs with
    | nil => exact hzero
    | cons x xr ih => simp only [finSum, hadd, ih]
  exact hsum _

theorem support_pushforward_commutes {E B : Type} [DecidableEq B]
    (carrier : List E) (q : E → B) (w : E → Nat) (b : B) :
    sigmaNat (pushforward natAddMonoid carrier q w b) =
      pushforward boolOrMonoid carrier q (fun e => sigmaNat (w e)) b :=
  pushforward_hom natAddMonoid boolOrMonoid sigmaNat rfl sigmaNat_add carrier q w b

def nzInt (z : Int) : Bool := decide (z ≠ 0)
def nzGI (z : GI) : Bool := decide (z ≠ GI.zero)

theorem signed_and_gi_cancellation_break_support :
    let q : Bool → Unit := fun _ => ()
    let wInt : Bool → Int := fun b => if b then -1 else 1
    let wGIRe : Bool → GI := fun b => if b then GI.negOne else GI.one
    let wGIIm : Bool → GI := fun b => if b then GI.neg GI.imag else GI.imag
    pushforward intAddMonoid [false, true] q wInt () = 0 ∧
    nzInt (pushforward intAddMonoid [false, true] q wInt ()) = false ∧
    pushforward boolOrMonoid [false, true] q (fun e => nzInt (wInt e)) () = true ∧
    pushforward giAddMonoid [false, true] q wGIRe () = GI.zero ∧
    nzGI (pushforward giAddMonoid [false, true] q wGIRe ()) = false ∧
    pushforward boolOrMonoid [false, true] q (fun e => nzGI (wGIRe e)) () = true ∧
    pushforward giAddMonoid [false, true] q wGIIm () = GI.zero ∧
    nzGI (pushforward giAddMonoid [false, true] q wGIIm ()) = false ∧
    pushforward boolOrMonoid [false, true] q (fun e => nzGI (wGIIm e)) () = true := by
  decide

/-! ## 3. Mazurkiewicz `HistoryEqv` Quotient vs. Ordered `MPath` Schedule Multiplicity -/

/-- Setoid of `HistoryEqv`-equivalent multiway paths between fixed endpoints `s` and `t`. -/
def historySetoid {S L : Type} (M : MultiwaySys S L) (s t : S) : Setoid (MPath M s t) where
  r := HistoryEqv M
  iseqv := ⟨HistoryEqv.refl, HistoryEqv.symm, HistoryEqv.trans⟩

/-- Causal-history equivalence class `MPath M s t / HistoryEqv M`. -/
def HistoryClass {S L : Type} (M : MultiwaySys S L) (s t : S) : Type :=
  Quotient (historySetoid M s t)

/-- Path length descends fibre-constantly from ordered schedules `MPath M s t` to `HistoryClass`. -/
def historyClassLength {S L : Type} {M : MultiwaySys S L} {s t : S} :
    HistoryClass M s t → Nat :=
  Quotient.lift MPath.length (fun _ _ h => historyEqv_length h)

/-- Event-label multiplicity descends fibre-constantly to `HistoryClass`. -/
def historyClassLabelCount {S L : Type} [DecidableEq L] {M : MultiwaySys S L} {s t : S}
    (x : L) : HistoryClass M s t → Nat :=
  Quotient.lift (fun p => countLabel x p.labels) (fun _ _ h => historyEqv_label_count h x)

/-- Concrete `swap2Sys` start and end words for the disjoint 2-redex diamond. -/
def swap2Start : List Bool := [false, true, false, true]
def swap2End : List Bool := [true, false, true, false]

/-- First ordered schedule `0;2` on `swap2Sys`. -/
def swap2Path02 : MPath swap2Sys swap2Start swap2End :=
  .cons 0 (s₂ := [true, false, false, true]) rfl (.cons 2 rfl (.nil swap2End))

/-- Second ordered schedule `2;0` on `swap2Sys`. -/
def swap2Path20 : MPath swap2Sys swap2Start swap2End :=
  .cons 2 (s₂ := [false, true, true, false]) rfl (.cons 0 rfl (.nil swap2End))

/-- **Multiway Schedule Multiplicity vs. Causal-Class Multiplicity (`swap2_schedule_vs_history_class_counts`):**
    1. `swap2Path02` and `swap2Path20` are **distinct** ordered `MPath` schedules
       (`swap2Path02.labels = [0, 2] ≠ [2, 0] = swap2Path20.labels`, hence `swap2Path02 ≠ swap2Path20`).
    2. Both schedules represent the **same** causal history in `HistoryClass swap2Sys swap2Start swap2End`,
       with descended length `2`.
    3. Pushing `1` forward along the endpoint map on the 2-schedule carrier `[swap2Path02, swap2Path20]`
       gives schedule count **`2`**, whereas pushing `1` forward on the single quotient class
       `[Quotient.mk _ swap2Path02]` gives causal-history count **`1`**. -/
theorem swap2_schedule_vs_history_class_counts :
    swap2Path02 ≠ swap2Path20 ∧
    (Quotient.mk (historySetoid swap2Sys swap2Start swap2End) swap2Path02 =
      Quotient.mk (historySetoid swap2Sys swap2Start swap2End) swap2Path20) ∧
    historyClassLength (Quotient.mk (historySetoid swap2Sys swap2Start swap2End) swap2Path02) = 2 ∧
    pushforward natAddMonoid [swap2Path02, swap2Path20] (fun _ => swap2End) (fun _ => 1) swap2End = 2 ∧
    pushforward natAddMonoid [Quotient.mk (historySetoid swap2Sys swap2Start swap2End) swap2Path02]
      (fun _ => swap2End) (fun _ => 1) swap2End = 1 := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · intro heq
    have hlbl : swap2Path02.labels = swap2Path20.labels := congrArg MPath.labels heq
    exact absurd hlbl (by decide)
  · exact Quotient.sound (HistoryEqv.swap rfl rfl (Or.inl (by decide)) rfl rfl (.nil swap2End))

/-! ## 4. Fibre-Constant Descent vs. Fibre Aggregation (`q_* w`) -/

def natScalar {S : Type} (M : CommAddMonoid S) : Nat → S → S
  | 0, _ => M.zero
  | n + 1, s => M.add s (natScalar M n s)

def DescendsAlong {E B S : Type} (q : E → B) (w : E → S) : Prop :=
  ∃ wBar : B → S, ∀ e : E, wBar (q e) = w e

theorem fibre_descent_vs_fibre_aggregation :
    (∀ {E B S : Type} (q : E → B) (w : E → S),
      DescendsAlong q w → ∀ e₁ e₂, q e₁ = q e₂ → w e₁ = w e₂) ∧
    (∀ {E B S : Type} [DecidableEq B] (M : CommAddMonoid S)
      (carrier : List E) (q : E → B) (wBar : B → S) (b : B),
      pushforward M carrier q (fun e => wBar (q e)) b =
        natScalar M (pushforward natAddMonoid carrier q (fun _ => 1) b) (wBar b)) ∧
    (¬ DescendsAlong (fun _ : Bool => ()) (fun e : Bool => if e then (2 : Nat) else 1) ∧
      pushforward natAddMonoid [false, true] (fun _ : Bool => ())
        (fun e : Bool => if e then 2 else 1) () = 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E B S q w ⟨wBar, hw⟩ e₁ e₂ hq
    rw [← hw e₁, ← hw e₂, hq]
  · intro E B S _ M carrier q wBar b
    unfold pushforward
    have hconst : ∀ (xs : List E), (∀ e ∈ xs, q e = b) →
        finSum M xs (fun e => wBar (q e)) =
          natScalar M (finSum natAddMonoid xs (fun _ => 1)) (wBar b) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons x xr ih =>
        have hx : q x = b := hxs x (List.mem_cons_self ..)
        have hxr := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        have h1 : finSum natAddMonoid (x :: xr) (fun _ => 1) =
            finSum natAddMonoid xr (fun _ => 1) + 1 := by
          change 1 + finSum natAddMonoid xr (fun _ => 1) = _
          omega
        rw [h1, natScalar]
        dsimp only [finSum]
        rw [hx, hxr]
    exact hconst _ (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
  · refine ⟨?_, by decide⟩
    rintro ⟨wBar, hw⟩
    have h0 := hw false
    have h1 := hw true
    dsimp only at h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)

theorem pathListPushforward_length_eq_nat {E B : Type} [DecidableEq B]
    (carrier : List E) (q : E → B) (b : B) :
    (pathListPushforward carrier q b).length =
      pushforward natAddMonoid carrier q (fun _ => 1) b := by
  unfold pathListPushforward pushforward
  have h1 : ∀ xs : List E, xs.length = finSum natAddMonoid xs (fun _ => 1) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ xr ih =>
      rw [List.length_cons, ih]
      change finSum natAddMonoid xr (fun _ => 1) + 1 = 1 + finSum natAddMonoid xr (fun _ => 1)
      omega
  exact h1 _

theorem ordered_list_pushforward_noncomm_counterexample :
    let carrier : List Nat := [0, 1, 2]
    let q : Nat → Bool := fun i => decide (i = 1)
    let bs : List Bool := [false, true]
    let f : Bool → Unit := fun _ => ()
    pathListPushforward carrier (fun i => f (q i)) () = [0, 1, 2] ∧
    (bs.flatMap fun b =>
      if decide (f b = ()) then pathListPushforward carrier q b else []) = [0, 2, 1] ∧
    pathListPushforward carrier (fun i => f (q i)) () ≠
      (bs.flatMap fun b =>
        if decide (f b = ()) then pathListPushforward carrier q b else []) ∧
    (pathListPushforward carrier (fun i => f (q i)) ()).length = 3 ∧
    ((bs.flatMap fun b =>
      if decide (f b = ()) then pathListPushforward carrier q b else [])).length = 3 := by
  decide

end FromU0ToComputation.BoundaryProjectionBridge
