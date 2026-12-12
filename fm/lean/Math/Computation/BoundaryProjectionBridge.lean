import Aleph.«0.0.2.1.1.ZeroEquivalence»
import BookedPhase.Kernel
import Computation.FanoRetractionAndMatchgates
import Computation.CountDerivLowerBounds

/-!
# Unified Finite Boundary Projection (`q_* w`) Across U0, Multiway Histories, Counting, and `ℤ[i]`

Addresses review §§6.1–6.3 (`DER-44992`), providing one typed finite pushforward interface
`(q_* w)(b) = ∑_{e ∈ carrier, q(e) = b} w(e)` shared across all five layers of the computation
campaign:

1. **Four `CommAddMonoid` Pushforward Targets Plus Separate Ordered-List Retention:**
   - Boolean support (`boolOrMonoid`: `(Bool, ||, false)`, `NP` / reachability),
   - Natural multiplicity (`natAddMonoid`: `(Nat, +, 0)`, `#P` / schedule counting),
   - Signed integer sum (`intAddMonoid`: `(Int, +, 0)`, `GapP` / Pfaffian matchgates),
   - Gaussian-integer amplitude (`giAddMonoid`: `(BookedPhase.Kernel.GI, gadd, gzero)`, `ℤ[i]`
     phased branch sums),
   - Alongside separate order-preserving witness-fibre filtering (`pathListPushforward`, whose
     `.length` recovers `natAddMonoid` unit pushforward while ordered concatenation `++` is
     non-commutative and violates grouped composition: `ordered_list_pushforward_noncomm_counterexample`).
2. **Functorial Composition on `CommAddMonoid` (`pushforward_comp`, §6.1):**
   `pushforward M carrier (f ∘ q) w c = pushforward M bs f (pushforward M carrier q w) c`
   (`(f ∘ q)_* w = f_* (q_* w)` for commutative additive monoids `M`).
3. **Homomorphism Commutation vs. Destructive Cancellation (`pushforward_hom`,
   `support_pushforward_commutes`, `signed_and_phased_cancellation_break_support`, §6.1):**
   Support projection `sigmaNat : Nat → Bool` commutes with `pushforward` (`σ(q_* w) = q_* (σ ∘ w)`),
   whereas signed `Int` weights (`+1 + (-1) = 0`) and `ℤ[i]` amplitudes (`(1,0) + (-1,0) = (0,0)`
   and `(0,1) + (0,-1) = (0,0)`) break support commutation via cancellation.
4. **Schedule Multiplicity vs. Causal-Class Multiplicity (`schedule_vs_quotient_class_multiplicity`,
   §6.2):**
   When endpoint readout factors through `ZeroEquivalence.classOf K` (`q = qBar ∘ π`), schedule
   pushforward `(q_* 1)(b)` equals `(qBar_* (π_* 1))(b)`, weighting each equivalence class by its
   schedule count, whereas `(qBar_* 1)(b)` counts distinct equivalence classes (`2` schedules vs
   `1` causal class on the commuting 2-step diamond).
5. **Fibre-Constant Descent vs. Fibre Aggregation (`fibre_descent_vs_fibre_aggregation`, §6.3):**
   Separates `ZeroEquivalence`-style descent (`∃ wBar, ∀ e, wBar (q e) = w e`, which requires `w`
   to be constant on every `q`-fibre) from pushforward aggregation `q_* w` (defined even when `w`
   varies within fibres, and reducing to `|q⁻¹(b)| • wBar(b)` when `w = wBar ∘ q`).

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.BoundaryProjectionBridge

open OmegaCodex.ZeroEquivalence
open OmegaCodex.Computation.CountDerivLowerBounds

/-! ## Part 1. Commutative Additive Monoid Targets and Finite Pushforward `q_* w` -/

/-- Lightweight commutative additive monoid carrier for finite fibre aggregation. -/
structure CommAddMonoid (S : Type) where
  zero : S
  add : S → S → S
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

/-- Boolean support target `(Bool, ||, false)` (`NP` / nonemptiness of witness fibre). -/
def boolOrMonoid : CommAddMonoid Bool where
  zero := false
  add := (· || ·)
  add_zero x := by cases x <;> rfl
  zero_add x := by cases x <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- Unsigned multiplicity target `(Nat, +, 0)` (`#P` / witness & schedule counting). -/
def natAddMonoid : CommAddMonoid Nat where
  zero := 0
  add := (· + ·)
  add_zero := Nat.add_zero
  zero_add := Nat.zero_add
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc

/-- Signed sum target `(Int, +, 0)` (`GapP` / Pfaffian / sign-reversing involutions). -/
def intAddMonoid : CommAddMonoid Int where
  zero := 0
  add := (· + ·)
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc

/-- Phased Gaussian-integer target `(ℤ[i], gadd, (0,0))` (`BookedPhase.Kernel.GI`). -/
def giAddMonoid : CommAddMonoid BookedPhase.Kernel.GI where
  zero := BookedPhase.Kernel.gzero
  add := BookedPhase.Kernel.gadd
  add_zero := BookedPhase.Kernel.gadd_zero
  zero_add a := by cases a; simp [BookedPhase.Kernel.gadd, BookedPhase.Kernel.gzero]
  add_comm a b := by
    cases a; cases b
    simp only [BookedPhase.Kernel.gadd]
    exact Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  add_assoc := BookedPhase.Kernel.gadd_assoc

/-- Retained witness-fibre pushforward (`List E` under `++`, prior to forgetting witnesses). -/
def pathListPushforward {E B : Type} [DecidableEq B] (carrier : List E) (q : E → B) (b : B) :
    List E :=
  carrier.filter fun e => decide (q e = b)

theorem mem_pathListPushforward_iff {E B : Type} [DecidableEq B]
    (carrier : List E) (q : E → B) (b : B) (e : E) :
    e ∈ pathListPushforward carrier q b ↔ e ∈ carrier ∧ q e = b := by
  simp [pathListPushforward, List.mem_filter]

/-- Finite monoid sum over an explicit list. -/
def finSum {α S : Type} (M : CommAddMonoid S) : List α → (α → S) → S
  | [], _ => M.zero
  | x :: xs, f => M.add (f x) (finSum M xs f)

/-- **Finite Boundary Projection / Pushforward (`pushforward`, written `q_* w`):**
    `(pushforward M carrier q w) b = ∑_{e ∈ carrier, q e = b} w e`. -/
def pushforward {E B S : Type} [DecidableEq B] (M : CommAddMonoid S)
    (carrier : List E) (q : E → B) (w : E → S) (b : B) : S :=
  finSum M (carrier.filter fun e => decide (q e = b)) w

theorem finSum_append {α S : Type} (M : CommAddMonoid S) (xs ys : List α) (f : α → S) :
    finSum M (xs ++ ys) f = M.add (finSum M xs f) (finSum M ys f) := by
  induction xs with
  | nil => simp only [List.nil_append, finSum, M.zero_add]
  | cons x rest ih =>
    simp only [List.cons_append, finSum, ih, M.add_assoc]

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

/-! ## Part 2. Functorial Composition `(f ∘ q)_* w = f_* (q_* w)` (§6.1) -/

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

/-- **Functoriality of Finite Boundary Projection (`pushforward_comp`, §6.1):**
    For any composable projections `E →[q] B →[f] C` with finite duplicate-free intermediate
    carrier `bs` covering `q(carrier)`, pushing `w` forward along `f ∘ q` equals pushing `w`
    forward along `q` and then along `f`. -/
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

/-! ## Part 3. Monoid Homomorphisms: Support Commutation vs. Signed & `ℤ[i]` Cancellation (§6.1) -/

/-- Any additive-monoid homomorphism `φ : S₁ → S₂` commutes with `pushforward`:
    `φ ((q_* w)(b)) = (q_* (φ ∘ w))(b)`. -/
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

/-- **Support Projection Commutes with Unsigned Pushforward (`support_pushforward_commutes`):**
    For unsigned `Nat` weights (`#P` / schedule multiplicity) and `sigmaNat : Nat → Bool`
    (`CountDerivLowerBounds`), `σ((q_* w)(b)) = (q_* (σ ∘ w))(b)`. -/
theorem support_pushforward_commutes {E B : Type} [DecidableEq B]
    (carrier : List E) (q : E → B) (w : E → Nat) (b : B) :
    sigmaNat (pushforward natAddMonoid carrier q w b) =
      pushforward boolOrMonoid carrier q (fun e => sigmaNat (w e)) b :=
  pushforward_hom natAddMonoid boolOrMonoid sigmaNat rfl sigmaNat_add carrier q w b

/-- Nonzero-support indicator on `Int` and on `BookedPhase.Kernel.GI`. -/
def nzInt (z : Int) : Bool := decide (z ≠ 0)
def nzGI (z : BookedPhase.Kernel.GI) : Bool := decide (z ≠ BookedPhase.Kernel.gzero)

/-- **Signed (`Int`) and Phased (`ℤ[i]`) Cancellation Break Support Commutation
    (`signed_and_phased_cancellation_break_support`, §6.1):**
    1. Two opposite-sign branches `wInt false = 1`, `wInt true = -1` over `Unit` cancel to `0`
       under `intAddMonoid` (`nzInt ((q_* wInt) ()) = false`), while their support pushforward is `true`.
    2. Two opposite-phase `ℤ[i]` branches (`(1, 0)` and `(-1, 0)`, or imaginary `(0, 1)` and `(0, -1)`)
       cancel to `(0, 0)` under `giAddMonoid` (`nzGI ((q_* wGI) ()) = false`), while their support
       pushforward is `true`. -/
theorem signed_and_phased_cancellation_break_support :
    let q : Bool → Unit := fun _ => ()
    let wInt : Bool → Int := fun b => if b then -1 else 1
    let wGIRe : Bool → BookedPhase.Kernel.GI := fun b => if b then (-1, 0) else (1, 0)
    let wGIIm : Bool → BookedPhase.Kernel.GI := fun b => if b then (0, -1) else (0, 1)
    pushforward intAddMonoid [false, true] q wInt () = 0 ∧
    nzInt (pushforward intAddMonoid [false, true] q wInt ()) = false ∧
    pushforward boolOrMonoid [false, true] q (fun e => nzInt (wInt e)) () = true ∧
    pushforward giAddMonoid [false, true] q wGIRe () = BookedPhase.Kernel.gzero ∧
    nzGI (pushforward giAddMonoid [false, true] q wGIRe ()) = false ∧
    pushforward boolOrMonoid [false, true] q (fun e => nzGI (wGIRe e)) () = true ∧
    pushforward giAddMonoid [false, true] q wGIIm () = BookedPhase.Kernel.gzero ∧
    nzGI (pushforward giAddMonoid [false, true] q wGIIm ()) = false ∧
    pushforward boolOrMonoid [false, true] q (fun e => nzGI (wGIIm e)) () = true := by
  decide

/-! ## Part 4. Schedule Multiplicity vs. Causal-Class Multiplicity (`ZeroEquivalence`, §6.2) -/

/-- **Schedule Pushforward vs. Equivalence-Class Pushforward (`schedule_vs_quotient_class_multiplicity`,
    §6.2):**
    When endpoint readout `q : E → B` factors as `q = qBar ∘ π` through a class map `π : E → K`
    with finite duplicate-free class list `classes : List K` covering `π(schedules)`:
    - `(q_* 1)(b) = (qBar_* (π_* 1))(b)`: raw schedule counting weights each causal class `k` by
      its internal foliation count `(π_* 1)(k)`.
    - By contrast, `(qBar_* 1)(b)` counts each inhabited equivalence class **once**. -/
theorem schedule_vs_quotient_class_multiplicity {E K B : Type} [DecidableEq K] [DecidableEq B]
    (schedules : List E) (classes : List K) (hcls_nd : classes.Nodup)
    (π : E → K) (hπ_mem : ∀ e ∈ schedules, π e ∈ classes)
    (qBar : K → B) (b : B) :
    pushforward natAddMonoid schedules (fun e => qBar (π e)) (fun _ => 1) b =
      pushforward natAddMonoid classes qBar
        (pushforward natAddMonoid schedules π (fun _ => 1)) b :=
  pushforward_comp natAddMonoid schedules classes hcls_nd π hπ_mem qBar (fun _ => 1) b

/-- Concrete 3-schedule model illustrating §6.2:
    - `0` (`ab`) and `1` (`ba`) are two commuting foliations of the **same** causal diamond
      reaching endpoint `true` (`diamondClass 0 = diamondClass 1 = 0`),
    - `2` (`c`) is an independent causal history reaching endpoint `false` (`diamondClass 2 = 1`).
    Connected directly to `ZeroEquivalence.Kernel` (`DER-180` / `ZeroEquivalence`). -/
def diamondClass : Fin 3 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

def diamondEndpointFromClass : Fin 2 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false

def diamondEndpoint (e : Fin 3) : Bool := diamondEndpointFromClass (diamondClass e)

private theorem eq_of_decide_ne_false {α : Type} [DecidableEq α] {a b : α}
    (h : decide (a ≠ b) = false) : a = b := by
  by_cases hab : a = b
  · exact hab
  · rw [decide_eq_true hab] at h
    exact Bool.noConfusion h

def diamondKernel : Kernel (Fin 3) Bool where
  δ x y := decide (diamondClass x ≠ diamondClass y)
  Zero b := b = false
  zero_refl _ := decide_eq_false (fun h => h rfl)
  zero_symm _ _ h :=
    decide_eq_false (fun hne => hne (eq_of_decide_ne_false h).symm)
  zero_trans _ _ _ h1 h2 :=
    decide_eq_false (fun hne =>
      hne ((eq_of_decide_ne_false h1).trans (eq_of_decide_ne_false h2)))

/-- **Commuting-Diamond Schedule vs. Causal-Class Accounting (`diamond_schedule_vs_class_counts`,
    §6.2):**
    1. Endpoint readout `diamondEndpoint` satisfies `ZeroEquivalence.UnaryDescends` on
       `zeroSetoid diamondKernel` (causal invariance of endpoint state).
    2. At endpoint `true`, schedule pushforward counts **2** foliations (`ab` and `ba`), whereas
       equivalence-class pushforward counts **1** causal history (`class 0` has foliation
       multiplicity `2`). -/
theorem diamond_schedule_vs_class_counts :
    UnaryDescends (zeroSetoid diamondKernel) diamondEndpoint ∧
    pushforward natAddMonoid [0, 1, 2] diamondEndpoint (fun _ => 1) true = 2 ∧
    pushforward natAddMonoid [0, 1] diamondEndpointFromClass (fun _ => 1) true = 1 ∧
    pushforward natAddMonoid [0, 1, 2] diamondClass (fun _ => 1) 0 = 2 := by
  refine ⟨(unary_descends_iff (zeroSetoid diamondKernel) diamondEndpoint).mpr ?_,
          by decide, by decide, by decide⟩
  intro x y hxy
  have hcl : diamondClass x = diamondClass y := eq_of_decide_ne_false hxy
  unfold diamondEndpoint
  rw [hcl]

/-! ## Part 5. Fibre-Constant Descent vs. Fibre Aggregation (`q_* w`, §6.3) -/

/-- Iterative monoid scalar multiple `n • s` (`0 • s = zero`, `(n + 1) • s = s + n • s`). -/
def natScalar {S : Type} (M : CommAddMonoid S) : Nat → S → S
  | 0, _ => M.zero
  | n + 1, s => M.add s (natScalar M n s)

/-- `w : E → S` descends through `q : E → B` iff `w = wBar ∘ q` for some `wBar : B → S`. -/
def DescendsAlong {E B S : Type} (q : E → B) (w : E → S) : Prop :=
  ∃ wBar : B → S, ∀ e : E, wBar (q e) = w e

/-- **Fibre-Constant Descent vs. Fibre Aggregation (`fibre_descent_vs_fibre_aggregation`, §6.3):**
    1. `DescendsAlong q w` implies `w` is constant on every `q`-fibre
       (`q e₁ = q e₂ → w e₁ = w e₂`).
    2. When `w = wBar ∘ q` *does* descend, `(q_* w)(b) = ((q_* 1)(b)) • wBar(b)` (`natScalar`).
    3. Concrete non-constant fibre witness (`q : Bool → Unit`, `w false = 1`, `w true = 2`):
       `¬ DescendsAlong q w` (fibre-constant descent is obstructed!), yet `pushforward natAddMonoid
       [false, true] q w () = 3` is a well-defined function on the base `Unit`. -/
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

/-- Length of the retained ordered witness list `pathListPushforward carrier q b` coincides with
    the commutative `natAddMonoid` unit pushforward `(q_* 1)(b)`. -/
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

/-- **Ordered-List Non-Commutative Grouping Counterexample (`ordered_list_pushforward_noncomm_counterexample`):**
    On `carrier = [0, 1, 2]` with `q(0) = false, q(1) = true, q(2) = false`, intermediate
    duplicate-free carrier `bs = [false, true]`, and `f _ = ()`:
    - Direct filtering along `f ∘ q` retains `[0, 1, 2]`;
    - Grouping by `q` over `bs` and concatenating retains `[0, 2, 1] ≠ [0, 1, 2]`;
    - Both retained lists have cardinality `3 = pushforward natAddMonoid [0, 1, 2] (f ∘ q) (fun _ => 1) ()`. -/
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

end OmegaCodex.Computation.BoundaryProjectionBridge
