/-!
# Ranked Finite Simplicial Complexes, Boundary Nilpotency (`d² = 0`, `δ² = 0`), and `H¹` Quotient

Pure Core Lean 4.33.0 formalization (zero `Std`, zero `Mathlib`, zero `sorry`,
zero custom axioms) of oriented deletion chains and restricted cochains on
arbitrary finite face-closed ranked simplicial complexes `FC V`:
1. Free formal signed expressions `Expr V` and alternating single-deletion
   evaluation `alt f s = ev f (faces s)` with `alt_square : alt (alt f) s = 0`.
2. Ranked face-closed complex `FC V`, quotient chain groups `Chains K n`,
   boundary operator `d` with `dd : d (d x) = zCh K n`.
3. Restricted cell cochains `Co K n`, zero-extension `extC`, coboundary `delta`
   with `delta_sq : delta (delta f) s = 0`, and degree-one cohomology quotient
   `H1 K` (`class_eq_iff`).
4. Decidable `[DecidableEq V]` evaluator `deltaDec` and concrete `FC Nat`
   witnesses comparing the hollow 3-cycle `ring3` (`H1 ring3` non-trivial via
   `ring3_h1_nontrivial`) against the filled 2-simplex `tri3` (`tri3_omega_not_closed`
   and `tri3_h1_trivial`).

Scope boundary: proves boundary/coboundary square-zero and constant-coefficient
degree-one quotient equivalence on finite face-closed ranked vertex-list
complexes over `Int`; does **not** prove subdivision topological invariance,
higher-degree cohomology functoriality, or surface Gauss-Bonnet (which requires
incidence/angle terms).
AuthorityEffect: None.
-/

namespace GR002.SimplicialComplex

universe u
variable {V : Type u}

inductive Expr (V : Type u) where
  | z
  | g (s : List V)
  | sub (x y : Expr V)

def ev (f : List V → Int) : Expr V → Int
  | .z => 0
  | .g s => f s
  | .sub x y => ev f x - ev f y

def bindE (k : List V → Expr V) : Expr V → Expr V
  | .z => .z
  | .g s => k s
  | .sub x y => .sub (bindE k x) (bindE k y)

theorem ev_bind (f : List V → Int) (k : List V → Expr V) (x : Expr V) :
    ev f (bindE k x) = ev (fun s => ev f (k s)) x := by
  induction x with
  | z => rfl
  | g s => rfl
  | sub x y hx hy => simp only [ev, bindE, hx, hy]

theorem ev_zero (x : Expr V) : ev (fun _ => 0) x = 0 := by
  induction x with
  | z => rfl
  | g s => rfl
  | sub x y hx hy => simp [ev, hx, hy]

theorem ev_diff (f g : List V → Int) (x : Expr V) :
    ev (fun s => f s - g s) x = ev f x - ev g x := by
  induction x with
  | z => rfl
  | g s => rfl
  | sub x y hx hy => simp only [ev, hx, hy] <;> omega

def faces : List V → Expr V
  | [] => .z
  | a :: s => .sub (.g s) (bindE (fun t => .g (a :: t)) (faces s))

def alt (f : List V → Int) (s : List V) : Int := ev f (faces s)

theorem alt_nil (f : List V → Int) : alt f [] = 0 := rfl

theorem alt_cons (f : List V → Int) (a : V) (s : List V) :
    alt f (a :: s) = f s - alt (fun t => f (a :: t)) s := by
  change f s - ev f (bindE (fun t => Expr.g (a :: t)) (faces s)) = _
  rw [ev_bind]
  rfl

theorem alt_diff (f g : List V → Int) (s : List V) :
    alt (fun t => f t - g t) s = alt f s - alt g s := ev_diff f g _

theorem triangle (f : List V → Int) (a b c : V) :
    alt f [a, b, c] = f [b, c] - f [a, c] + f [a, b] := by
  simp only [alt_cons, alt_nil] <;> omega

theorem alt_square (f : List V → Int) (s : List V) : alt (alt f) s = 0 := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    have h : (fun t => alt f (a :: t)) = (fun t => f t - alt (fun v => f (a :: v)) t) :=
      funext (fun t => alt_cons f a t)
    calc
      alt (alt f) (a :: s) = alt f s - alt (fun t => alt f (a :: t)) s := alt_cons _ _ _
      _ = alt f s - (alt f s - alt (alt (fun v => f (a :: v))) s) := by rw [h, alt_diff]
      _ = 0 := by rw [ih] <;> omega

inductive Cut {V : Type u} : List V → List V → Prop where
  | head (a : V) (s : List V) : Cut s (a :: s)
  | keep (a : V) {t s : List V} : Cut t s → Cut (a :: t) (a :: s)

theorem cut_size {t s : List V} (h : Cut t s) : t.length + 1 = s.length := by
  induction h <;> simp_all only [List.length_cons] <;> omega

def Only (P : List V → Prop) : Expr V → Prop
  | .z => True
  | .g s => P s
  | .sub x y => Only P x ∧ Only P y

theorem only_bind {P R : List V → Prop} (k : List V → Expr V)
    (hk : ∀ t, P t → Only R (k t)) (x : Expr V) : Only P x → Only R (bindE k x) := by
  induction x with
  | z => exact fun _ => True.intro
  | g s => exact hk s
  | sub x y hx hy => exact fun h => ⟨hx h.1, hy h.2⟩

theorem faces_only (s : List V) (P : List V → Prop) (h : ∀ t, Cut t s → P t) :
    Only P (faces s) := by
  induction s generalizing P with
  | nil => exact True.intro
  | cons a s ih =>
    exact ⟨h s (.head a s), only_bind (P := fun t => P (a :: t)) (R := P)
      (fun t => Expr.g (a :: t)) (fun _ ht => ht) (faces s)
      (ih _ (fun t ht => h _ (.keep a ht)))⟩

structure FC (V : Type u) where
  cells : List (List V)
  rank : V → Nat
  nodup : cells.Nodup
  ordered : ∀ s ∈ cells, s.Pairwise (fun a b => rank a < rank b)
  closed : ∀ {t s : List V}, s ∈ cells → Cut t s → t ∈ cells

def terms (K : FC V) (n : Nat) (s : List V) : Prop := s ∈ K.cells ∧ s.length = n

theorem grade_faces {K : FC V} {n : Nat} {s : List V} (hs : terms K (n + 1) s) :
    Only (terms K n) (faces s) := by
  apply faces_only
  intro t ht
  refine ⟨K.closed hs.1 ht, ?_⟩
  have h₁ := cut_size ht
  have h₂ : s.length = n + 1 := hs.2
  omega

abbrev Rep (K : FC V) (n : Nat) := {x : Expr V // Only (terms K n) x}

def repD {K : FC V} {n : Nat} (x : Rep K (n + 1)) : Rep K n :=
  ⟨bindE faces x.val, only_bind (P := terms K (n + 1)) (R := terms K n) faces
    (fun _ hs => grade_faces hs) x.val x.property⟩

def repEq (K : FC V) (n : Nat) : Setoid (Rep K n) where
  r x y := ∀ f : List V → Int, ev f x.val = ev f y.val
  iseqv := by
    constructor
    · intro x f; rfl
    · intro x y h f; exact (h f).symm
    · intro x y z h g f; exact (h f).trans (g f)

abbrev Chains (K : FC V) (n : Nat) := Quotient (repEq K n)

def zCh (K : FC V) (n : Nat) : Chains K n := Quotient.mk (repEq K n) ⟨.z, True.intro⟩

def d {K : FC V} {n : Nat} : Chains K (n + 1) → Chains K n :=
  Quotient.lift (fun x : Rep K (n + 1) => Quotient.mk (repEq K n) (repD x)) (by
    intro x y h
    apply Quotient.sound
    intro f
    exact (ev_bind f faces x.val).trans ((h (alt f)).trans (ev_bind f faces y.val).symm))

theorem dd {K : FC V} {n : Nat} (x : Chains K ((n + 1) + 1)) :
    d (K := K) (n := n) (d (K := K) (n := n + 1) x) = zCh K n := by
  refine Quotient.inductionOn x ?_
  intro r
  apply Quotient.sound
  intro f
  change ev f (bindE faces (bindE faces r.val)) = 0
  calc
    _ = ev (alt f) (bindE faces r.val) := ev_bind _ _ _
    _ = ev (alt (alt f)) r.val := ev_bind _ _ _
    _ = ev (fun _ => 0) r.val := congrArg (fun g : List V → Int => ev g r.val) (funext (alt_square f))
    _ = 0 := ev_zero _

def boundary0 {K : FC V} (_ : Chains K 1) : Unit := ()

theorem boundary0_d {K : FC V} (x : Chains K 2) : boundary0 (d (K := K) (n := 1) x) = () := rfl

abbrev Cell (K : FC V) (n : Nat) := {s : List V // terms K n s}
abbrev Co (K : FC V) (n : Nat) := Cell K n → Int

noncomputable def extC {K : FC V} {n : Nat} (f : Co K n) (t : List V) : Int := by
  classical
  exact if h : terms K n t then f ⟨t, h⟩ else 0

theorem extC_in {K : FC V} {n : Nat} (f : Co K n) {t : List V} (ht : terms K n t) :
    extC f t = f ⟨t, ht⟩ := by classical simp [extC, ht]

noncomputable def delta {K : FC V} {n : Nat} (f : Co K n) : Co K (n + 1) :=
  fun s => alt (extC f) s.val

theorem ev_congr (P : List V → Prop) (f g : List V → Int) (h : ∀ s, P s → f s = g s)
    (x : Expr V) : Only P x → ev f x = ev g x := by
  induction x with
  | z => intro _; rfl
  | g s => exact h s
  | sub x y hx hy =>
    intro ht
    change ev f x - ev f y = ev g x - ev g y
    rw [hx ht.1, hy ht.2]

theorem delta_sq {K : FC V} {n : Nat} (f : Co K n) (s : Cell K ((n + 1) + 1)) :
    delta (delta f) s = 0 := by
  calc
    delta (delta f) s = ev (alt (extC f)) (faces s.val) :=
      ev_congr (terms K (n + 1)) _ _ (fun t ht => extC_in (delta f) ht) _ (grade_faces s.property)
    _ = 0 := alt_square (extC f) s.val

theorem delta_zero {K : FC V} {n : Nat} (s : Cell K (n + 1)) :
    delta (K := K) (n := n) (fun _ => 0) s = 0 := by
  classical
  have h : extC (K := K) (n := n) (fun _ => 0) = (fun _ => 0) := by
    funext t
    by_cases ht : terms K n t <;> simp [extC, ht]
  change alt (extC (K := K) (n := n) (fun _ => 0)) s.val = 0
  rw [h]
  exact ev_zero _

theorem delta_diff {K : FC V} {n : Nat} (f g : Co K n) (s : Cell K (n + 1)) :
    delta (K := K) (n := n) (fun t => f t - g t) s = delta f s - delta g s := by
  classical
  have h : extC (K := K) (n := n) (fun t => f t - g t) = (fun t => extC f t - extC g t) := by
    funext t
    by_cases ht : terms K n t <;> simp [extC, ht]
  change alt _ s.val = alt _ s.val - alt _ s.val
  rw [h]
  exact alt_diff _ _ _

abbrev Coc (K : FC V) := {x : Co K 2 // ∀ s, delta x s = 0}
noncomputable def cob (K : FC V) (a : Co K 1) : Coc K := ⟨delta a, delta_sq a⟩

def modB (K : FC V) (x y : Coc K) : Prop :=
  ∃ a : Co K 1, ∀ t, x.val t - y.val t = delta a t

def coEq (K : FC V) : Setoid (Coc K) where
  r := modB K
  iseqv := by
    constructor
    · intro x
      refine ⟨fun _ => 0, ?_⟩
      intro t
      rw [delta_zero] <;> omega
    · intro x y h
      obtain ⟨a, ha⟩ := h
      refine ⟨fun u => 0 - a u, ?_⟩
      intro t
      have e := ha t
      rw [delta_diff (fun _ => 0) a, delta_zero] <;> omega
    · intro x y z h g
      obtain ⟨a, ha⟩ := h
      obtain ⟨b, hb⟩ := g
      refine ⟨fun u => a u - (0 - b u), ?_⟩
      intro t
      have e := ha t
      have e' := hb t
      rw [delta_diff a (fun u => 0 - b u), delta_diff (fun _ => 0) b, delta_zero] <;> omega

abbrev H1 (K : FC V) := Quotient (coEq K)
def cls {K : FC V} (x : Coc K) : H1 K := Quotient.mk (coEq K) x

theorem class_eq_iff {K : FC V} (x y : Coc K) :
    cls x = cls y ↔ ∃ a : Co K 1, ∀ t, x.val t - y.val t = delta a t := by
  constructor
  · intro h; exact Quotient.exact h
  · intro h; exact Quotient.sound h

/-! ### Computable `[DecidableEq V]` Helpers and Concrete `ring3` vs `tri3` Witnesses -/

def termsBool [DecidableEq V] (K : FC V) (n : Nat) (s : List V) : Bool :=
  decide (s ∈ K.cells) && decide (s.length = n)

theorem termsBool_eq_true_iff [DecidableEq V] (K : FC V) (n : Nat) (s : List V) :
    termsBool K n s = true ↔ terms K n s := by
  dsimp [termsBool, terms]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

instance [DecidableEq V] (K : FC V) (n : Nat) (t : List V) : Decidable (terms K n t) :=
  inferInstanceAs (Decidable (t ∈ K.cells ∧ t.length = n))

def extCDec [DecidableEq V] {K : FC V} {n : Nat} (f : Co K n) (t : List V) : Int :=
  if h : terms K n t then f ⟨t, h⟩ else 0

theorem extCDec_eq_extC [DecidableEq V] {K : FC V} {n : Nat} (f : Co K n) (t : List V) :
    extCDec f t = extC f t := by
  by_cases ht : terms K n t
  · have h1 : extCDec f t = f ⟨t, ht⟩ := dif_pos ht
    rw [h1, extC_in f ht]
  · have h1 : extCDec f t = 0 := dif_neg ht
    rw [h1]
    classical
    dsimp [extC]
    rw [dif_neg ht]

def deltaDec [DecidableEq V] {K : FC V} {n : Nat} (f : Co K n) : Co K (n + 1) :=
  fun s => alt (extCDec f) s.val

theorem deltaDec_eq_delta [DecidableEq V] {K : FC V} {n : Nat} (f : Co K n) (s : Cell K (n + 1)) :
    deltaDec f s = delta f s := by
  dsimp [deltaDec, delta, alt]
  have hfun : extCDec f = extC f := funext (extCDec_eq_extC f)
  rw [hfun]

theorem delta_edge {K : FC V} (a : Co K 1) {u v : V}
    (huv : terms K 2 [u, v]) (hu : terms K 1 [u]) (hv : terms K 1 [v]) :
    delta a ⟨[u, v], huv⟩ = a ⟨[v], hv⟩ - a ⟨[u], hu⟩ := by
  dsimp [delta]
  have halt : alt (extC a) [u, v] = extC a [v] - extC a [u] := by
    simp only [alt_cons, alt_nil]
    omega
  rw [halt, extC_in a hv, extC_in a hu]

theorem delta_tri {K : FC V} (f : Co K 2) {u v w : V}
    (huvw : terms K 3 [u, v, w])
    (hvw : terms K 2 [v, w]) (huw : terms K 2 [u, w]) (huv : terms K 2 [u, v]) :
    delta f ⟨[u, v, w], huvw⟩ =
      f ⟨[v, w], hvw⟩ - f ⟨[u, w], huw⟩ + f ⟨[u, v], huv⟩ := by
  dsimp [delta]
  rw [triangle, extC_in f hvw, extC_in f huw, extC_in f huv]

private def ring3Cells : List (List Nat) :=
  [[], [0], [1], [2], [0, 1], [1, 2], [0, 2]]

private theorem ring3_closed : ∀ {t s : List Nat},
    s ∈ ring3Cells → Cut t s → t ∈ ring3Cells := by
  intro t s hs hcut
  simp only [ring3Cells, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hcut
  · cases hcut with
    | head => decide
    | keep _ h => cases h
  · cases hcut with
    | head => decide
    | keep _ h => cases h
  · cases hcut with
    | head => decide
    | keep _ h => cases h
  · cases hcut with
    | head => decide
    | keep _ h =>
      cases h with
      | head => decide
      | keep _ h' => cases h'
  · cases hcut with
    | head => decide
    | keep _ h =>
      cases h with
      | head => decide
      | keep _ h' => cases h'
  · cases hcut with
    | head => decide
    | keep _ h =>
      cases h with
      | head => decide
      | keep _ h' => cases h'

/-- Hollow 3-cycle `ring3` on vertices `0, 1, 2` (edges `[0,1], [1,2], [0,2]`, no 2-simplex). -/
def ring3 : FC Nat where
  cells := ring3Cells
  rank := id
  nodup := by decide
  ordered := by decide
  closed := ring3_closed

private def tri3Cells : List (List Nat) :=
  [[], [0], [1], [2], [0, 1], [1, 2], [0, 2], [0, 1, 2]]

private theorem tri3_closed : ∀ {t s : List Nat},
    s ∈ tri3Cells → Cut t s → t ∈ tri3Cells := by
  intro t s hs hcut
  simp only [tri3Cells, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hcut
  · cases hcut with
    | head => decide
    | keep _ h => cases h
  · cases hcut with
    | head => decide
    | keep _ h => cases h
  · cases hcut with
    | head => decide
    | keep _ h => cases h
  · cases hcut with
    | head => decide
    | keep _ h =>
      cases h with
      | head => decide
      | keep _ h' => cases h'
  · cases hcut with
    | head => decide
    | keep _ h =>
      cases h with
      | head => decide
      | keep _ h' => cases h'
  · cases hcut with
    | head => decide
    | keep _ h =>
      cases h with
      | head => decide
      | keep _ h' => cases h'
  · cases hcut with
    | head => decide
    | keep _ h1 =>
      cases h1 with
      | head => decide
      | keep _ h2 =>
        cases h2 with
        | head => decide
        | keep _ h3 => cases h3

/-- Filled triangle `tri3` on vertices `0, 1, 2` (includes `[0, 1, 2]`). -/
def tri3 : FC Nat where
  cells := tri3Cells
  rank := id
  nodup := by decide
  ordered := by decide
  closed := tri3_closed

theorem ring3_no_3cells (s : List Nat) : ¬ terms ring3 3 s := by
  intro hs
  rcases hs with ⟨hmem, hlen⟩
  simp only [ring3, ring3Cells, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hlen

def omegaEdgeFn (t : List Nat) : Int :=
  if t = [1, 2] then 1 else 0

def omegaRing3 : Co ring3 2 := fun s => omegaEdgeFn s.val

def omegaTri3 : Co tri3 2 := fun s => omegaEdgeFn s.val

noncomputable def omegaCocRing3 : Coc ring3 :=
  ⟨omegaRing3, fun s => False.elim (ring3_no_3cells s.val s.property)⟩

/-- On the hollow 3-cycle `ring3`, `omegaRing3` is closed and represents a
non-zero `H1` class (`cls omegaCocRing3 ≠ cls (cob ring3 0)`). -/
theorem ring3_h1_nontrivial :
    cls omegaCocRing3 ≠ cls (cob ring3 (fun _ => 0)) := by
  intro heq
  obtain ⟨a, ha⟩ := (class_eq_iff _ _).mp heq
  have h01 : terms ring3 2 [0, 1] := ⟨by decide, rfl⟩
  have h12 : terms ring3 2 [1, 2] := ⟨by decide, rfl⟩
  have h02 : terms ring3 2 [0, 2] := ⟨by decide, rfl⟩
  have hv0 : terms ring3 1 [0] := ⟨by decide, rfl⟩
  have hv1 : terms ring3 1 [1] := ⟨by decide, rfl⟩
  have hv2 : terms ring3 1 [2] := ⟨by decide, rfl⟩
  have e01 := ha ⟨[0, 1], h01⟩
  have e12 := ha ⟨[1, 2], h12⟩
  have e02 := ha ⟨[0, 2], h02⟩
  have z01 : (cob ring3 (fun _ => 0)).val ⟨[0, 1], h01⟩ = 0 := delta_zero _
  have z12 : (cob ring3 (fun _ => 0)).val ⟨[1, 2], h12⟩ = 0 := delta_zero _
  have z02 : (cob ring3 (fun _ => 0)).val ⟨[0, 2], h02⟩ = 0 := delta_zero _
  rw [z01, delta_edge a h01 hv0 hv1] at e01
  rw [z12, delta_edge a h12 hv1 hv2] at e12
  rw [z02, delta_edge a h02 hv0 hv2] at e02
  have w01 : omegaCocRing3.val ⟨[0, 1], h01⟩ = 0 := rfl
  have w12 : omegaCocRing3.val ⟨[1, 2], h12⟩ = 1 := rfl
  have w02 : omegaCocRing3.val ⟨[0, 2], h02⟩ = 0 := rfl
  omega

/-- On the filled triangle `tri3`, the same edge cochain `omegaTri3` is NOT closed:
`delta omegaTri3 [0, 1, 2] = 1 ≠ 0`. -/
theorem tri3_omega_not_closed :
    let h012 : terms tri3 3 [0, 1, 2] := ⟨by decide, rfl⟩
    delta omegaTri3 ⟨[0, 1, 2], h012⟩ = 1 ∧
    deltaDec omegaTri3 ⟨[0, 1, 2], h012⟩ = 1 ∧
    delta omegaTri3 ⟨[0, 1, 2], h012⟩ ≠ 0 := by
  have h012 : terms tri3 3 [0, 1, 2] := ⟨by decide, rfl⟩
  have h01 : terms tri3 2 [0, 1] := ⟨by decide, rfl⟩
  have h12 : terms tri3 2 [1, 2] := ⟨by decide, rfl⟩
  have h02 : terms tri3 2 [0, 2] := ⟨by decide, rfl⟩
  have hd : delta omegaTri3 ⟨[0, 1, 2], h012⟩ = 1 := by
    rw [delta_tri omegaTri3 h012 h12 h02 h01]
    rfl
  refine ⟨hd, ?_, ?_⟩
  · rw [deltaDec_eq_delta]; exact hd
  · rw [hd]; decide

private theorem tri3_edge_cases {s : List Nat} (hs : terms tri3 2 s) :
    s = [0, 1] ∨ s = [1, 2] ∨ s = [0, 2] := by
  rcases hs with ⟨hmem, hlen⟩
  simp only [tri3, tri3Cells, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · simp at hlen

/-- Every pair of closed 1-cochains on the filled triangle `tri3` represents the
same `H1` class (`H1 tri3` is trivial). -/
theorem tri3_h1_trivial (x y : Coc tri3) : cls x = cls y := by
  apply (class_eq_iff x y).mpr
  have h012 : terms tri3 3 [0, 1, 2] := ⟨by decide, rfl⟩
  have h01 : terms tri3 2 [0, 1] := ⟨by decide, rfl⟩
  have h12 : terms tri3 2 [1, 2] := ⟨by decide, rfl⟩
  have h02 : terms tri3 2 [0, 2] := ⟨by decide, rfl⟩
  have hv0 : terms tri3 1 [0] := ⟨by decide, rfl⟩
  have hv1 : terms tri3 1 [1] := ⟨by decide, rfl⟩
  have hv2 : terms tri3 1 [2] := ⟨by decide, rfl⟩
  let a : Co tri3 1 := fun s =>
    if s.val = [1] then x.val ⟨[0, 1], h01⟩ - y.val ⟨[0, 1], h01⟩
    else if s.val = [2] then x.val ⟨[0, 2], h02⟩ - y.val ⟨[0, 2], h02⟩
    else 0
  refine ⟨a, ?_⟩
  intro t
  have hx := x.property ⟨[0, 1, 2], h012⟩
  have hy := y.property ⟨[0, 1, 2], h012⟩
  rw [delta_tri x.val h012 h12 h02 h01] at hx
  rw [delta_tri y.val h012 h12 h02 h01] at hy
  rcases tri3_edge_cases t.property with h_01 | h_12 | h_02
  · have ht : t = ⟨[0, 1], h01⟩ := Subtype.ext h_01
    rw [ht, delta_edge a h01 hv0 hv1]
    have ha1 : a ⟨[1], hv1⟩ = x.val ⟨[0, 1], h01⟩ - y.val ⟨[0, 1], h01⟩ := rfl
    have ha0 : a ⟨[0], hv0⟩ = 0 := rfl
    rw [ha1, ha0]
    omega
  · have ht : t = ⟨[1, 2], h12⟩ := Subtype.ext h_12
    rw [ht, delta_edge a h12 hv1 hv2]
    have ha2 : a ⟨[2], hv2⟩ = x.val ⟨[0, 2], h02⟩ - y.val ⟨[0, 2], h02⟩ := rfl
    have ha1 : a ⟨[1], hv1⟩ = x.val ⟨[0, 1], h01⟩ - y.val ⟨[0, 1], h01⟩ := rfl
    rw [ha2, ha1]
    omega
  · have ht : t = ⟨[0, 2], h02⟩ := Subtype.ext h_02
    rw [ht, delta_edge a h02 hv0 hv2]
    have ha2 : a ⟨[2], hv2⟩ = x.val ⟨[0, 2], h02⟩ - y.val ⟨[0, 2], h02⟩ := rfl
    have ha0 : a ⟨[0], hv0⟩ = 0 := rfl
    rw [ha2, ha0]
    omega

end GR002.SimplicialComplex
