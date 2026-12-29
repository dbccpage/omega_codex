import Probability.WalkHolonomy
import Aleph.«1.2.0.0.24.FamilyClosureNaturality»

/-!
# GraphTallyCohomology: degree-0 and degree-1 integer graph cohomology, constructive component count, and spanning-forest cycle-basis rank (DER-14500)

Layer: formal distinction and structural obstruction. Nothing here is an operational specification
or a performed witnessing.

Context (Rung 4, Stage 5 Problem 1). `DER-13003` (`OmegaCodex.Reasoning.WalkHolonomy`) showed on a
finite directed graph `G : Graph n m` (`n` places, `m` links) that an integer tally `w` is exact iff
every closed walk tallies zero when a root reaches every place, exhibiting the reunion scream witness
`38` (`m = 3, n = 3`) and exactness on `chain` (`m = 2, n = 3`).

This module develops explicit degree-0 and degree-1 integer graph cohomology over `G : Graph n m`:

1. **Cochains, coboundary `d0`, and abelian quotient `H1Class G`:**
   - `Cochain0 n := Fin n → Int`, `Cochain1 m := Fin m → Int`, and
     `coboundary0 G φ e := φ (G.tgt e) - φ (G.src e)`;
   - `Cohomologous G w1 w2`, `cohomSetoid G`, `H1Class G := Quotient (cohomSetoid G)`, with abelian
     group operations (`zeroClass`, `addClass`, `negClass`);
   - `exact_iff_class_zero : Exact G ↔ classOf G G.w = zeroClass G`, and
     `h0_ker_iff_walk_constant` identifying `ker(coboundary0 G)` with functions constant on
     walk-connected components.
2. **Constructive component count `compCount G` on `Fin n`:**
   - Vertex-indexed transitive closure `reachBool G u v` via bounded Warshall stages up to `n`,
     shown sound and complete against `Nonempty (Walk G u v)` (`reachBool_iff_nonempty_walk`);
   - Canonical minimum-index component representative `compRep G v` (`compRep_eq_iff_walk`) and
     `compCount G` counting fixed points `isCompMin G v = true`.
3. **Constructive spanning-forest chord basis `Bij (H1Class G) (Fin k → Int)`:**
   - `SpanningForestData G c k` (`c = compCount G`, `n + k = m + c`) equips `G` with forest routes
     `treeRoute v : Walk G (rootOf v) v` and `k` chord links `chordLink : Fin k → Fin m`;
   - Closed chord cycles `basisCycle F i` induce a group isomorphism and explicit two-sided bijection
     `h1_chord_basis_bij F : Bij (H1Class G) (Fin k → Int)` of cycle rank `k = m + c - n`.
4. **Decided graph fixtures:**
   - `reunion` (`n = 3, m = 3, c = 1, k = 1`, chord tally `38`, nonzero `H1Class`);
   - `chain` (`n = 3, m = 2, c = 1, k = 0`, single trivial `H1Class`);
   - `twoCompGraph` (`n = 4, m = 3, c = 2, k = 1`, chord tally `7`, two independent `H^0` offsets).

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.GraphTallyCohomology

open OmegaCodex.Reasoning.WalkHolonomy (Graph Walk Exact reunion twoStep direct chain)
open WitnessedDifference.FamilyClosureNaturality (Bij)

/-! ## 1. Cochains, coboundary `d0`, and walk evaluation -/

/-- Integer 0-cochains on `n` places. -/
abbrev Cochain0 (n : Nat) : Type := Fin n → Int

/-- Integer 1-cochains on `m` links. -/
abbrev Cochain1 (m : Nat) : Type := Fin m → Int

/-- Graph coboundary `d0 : C^0(G; Z) → C^1(G; Z)`. -/
def coboundary0 {n m : Nat} (G : Graph n m) (φ : Cochain0 n) : Cochain1 m :=
  fun e => φ (G.tgt e) - φ (G.src e)

/-- Zero 1-cochain. -/
def zeroCochain1 (m : Nat) : Cochain1 m := fun _ => 0

/-- Pointwise sum of 1-cochains. -/
def addCochain1 {m : Nat} (w1 w2 : Cochain1 m) : Cochain1 m := fun e => w1 e + w2 e

/-- Pointwise negation of a 1-cochain. -/
def negCochain1 {m : Nat} (w : Cochain1 m) : Cochain1 m := fun e => - w e

/-- Pointwise difference of 1-cochains. -/
def subCochain1 {m : Nat} (w1 w2 : Cochain1 m) : Cochain1 m := fun e => w1 e - w2 e

/-- Evaluate an arbitrary 1-cochain `w` along a formal walk on `G`. -/
def tallyWith {n m : Nat} {G : Graph n m} (w : Cochain1 m) :
    {u v : Fin n} → Walk G u v → Int
  | _, _, .nil _ => 0
  | _, _, .fwd e p => w e + tallyWith w p
  | _, _, .bwd e p => - w e + tallyWith w p

/-- Evaluating `G.w` via `tallyWith` agrees with `Walk.tally`. -/
theorem tallyWith_self {n m : Nat} {G : Graph n m} {u v : Fin n} (p : Walk G u v) :
    tallyWith G.w p = Walk.tally p := by
  induction p with
  | nil _ => rfl
  | fwd e p ih => simp only [tallyWith, Walk.tally, ih]
  | bwd e p ih => simp only [tallyWith, Walk.tally, ih]

theorem tallyWith_append {n m : Nat} {G : Graph n m} (w : Cochain1 m)
    {u v x : Fin n} (p : Walk G u v) (q : Walk G v x) :
    tallyWith w (Walk.append p q) = tallyWith w p + tallyWith w q := by
  induction p with
  | nil _ => simp [Walk.append, tallyWith]
  | fwd e p ih => simp only [Walk.append, tallyWith, ih]; omega
  | bwd e p ih => simp only [Walk.append, tallyWith, ih]; omega

theorem tallyWith_reverse {n m : Nat} {G : Graph n m} (w : Cochain1 m)
    {u v : Fin n} (p : Walk G u v) :
    tallyWith w (Walk.reverse p) = - tallyWith w p := by
  induction p with
  | nil _ => simp [Walk.reverse, tallyWith]
  | fwd e p ih => simp only [Walk.reverse, tallyWith_append, tallyWith, ih]; omega
  | bwd e p ih => simp only [Walk.reverse, tallyWith_append, tallyWith, ih]; omega

theorem tallyWith_zero {n m : Nat} {G : Graph n m} {u v : Fin n} (p : Walk G u v) :
    tallyWith (zeroCochain1 m) p = 0 := by
  induction p with
  | nil _ => rfl
  | fwd _ p ih => simp only [tallyWith, zeroCochain1, ih]; omega
  | bwd _ p ih => simp only [tallyWith, zeroCochain1, ih]; omega

theorem tallyWith_add {n m : Nat} {G : Graph n m} (w1 w2 : Cochain1 m)
    {u v : Fin n} (p : Walk G u v) :
    tallyWith (addCochain1 w1 w2) p = tallyWith w1 p + tallyWith w2 p := by
  induction p with
  | nil _ => simp [tallyWith]
  | fwd _ p ih => simp only [tallyWith, addCochain1, ih]; omega
  | bwd _ p ih => simp only [tallyWith, addCochain1, ih]; omega

theorem tallyWith_neg {n m : Nat} {G : Graph n m} (w : Cochain1 m)
    {u v : Fin n} (p : Walk G u v) :
    tallyWith (negCochain1 w) p = - tallyWith w p := by
  induction p with
  | nil _ => simp [tallyWith]
  | fwd _ p ih => simp only [tallyWith, negCochain1, ih]; omega
  | bwd _ p ih => simp only [tallyWith, negCochain1, ih]; omega

theorem tallyWith_sub {n m : Nat} {G : Graph n m} (w1 w2 : Cochain1 m)
    {u v : Fin n} (p : Walk G u v) :
    tallyWith (subCochain1 w1 w2) p = tallyWith w1 p - tallyWith w2 p := by
  induction p with
  | nil _ => simp [tallyWith]
  | fwd _ p ih => simp only [tallyWith, subCochain1, ih]; omega
  | bwd _ p ih => simp only [tallyWith, subCochain1, ih]; omega

/-- Telescoping identity for `coboundary0`: `d0 φ` tallies `φ v - φ u` along any walk. -/
theorem tallyWith_coboundary0 {n m : Nat} (G : Graph n m) (φ : Cochain0 n)
    {u v : Fin n} (p : Walk G u v) :
    tallyWith (coboundary0 G φ) p = φ v - φ u := by
  induction p with
  | nil _ => simp [tallyWith]
  | fwd e p ih => simp only [tallyWith, coboundary0, ih]; omega
  | bwd e p ih => simp only [tallyWith, coboundary0, ih]; omega

/-! ## 2. First cohomology `H1Class G`, exactness, and `H^0` kernel -/

/-- Two 1-cochains on `G` are cohomologous when their difference is `coboundary0 G φ`. -/
def Cohomologous {n m : Nat} (G : Graph n m) (w1 w2 : Cochain1 m) : Prop :=
  ∃ φ : Cochain0 n, ∀ e : Fin m, w1 e - w2 e = coboundary0 G φ e

theorem cohomologous_refl {n m : Nat} (G : Graph n m) (w : Cochain1 m) :
    Cohomologous G w w :=
  ⟨fun _ => 0, fun _ => by simp [coboundary0]⟩

theorem cohomologous_symm {n m : Nat} {G : Graph n m} {w1 w2 : Cochain1 m}
    (h : Cohomologous G w1 w2) : Cohomologous G w2 w1 := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun v => - φ v, fun e => ?_⟩
  have he := hφ e
  simp only [coboundary0] at he ⊢
  omega

theorem cohomologous_trans {n m : Nat} {G : Graph n m} {w1 w2 w3 : Cochain1 m}
    (h12 : Cohomologous G w1 w2) (h23 : Cohomologous G w2 w3) :
    Cohomologous G w1 w3 := by
  obtain ⟨φ1, h1⟩ := h12
  obtain ⟨φ2, h2⟩ := h23
  refine ⟨fun v => φ1 v + φ2 v, fun e => ?_⟩
  have he1 := h1 e
  have he2 := h2 e
  simp only [coboundary0] at he1 he2 ⊢
  omega

/-- Setoid of cohomologous 1-cochains on `G`. -/
def cohomSetoid {n m : Nat} (G : Graph n m) : Setoid (Cochain1 m) where
  r := Cohomologous G
  iseqv := ⟨cohomologous_refl G, cohomologous_symm, cohomologous_trans⟩

/-- First integer cohomology group `H^1(G; Z) := C^1(G; Z) / im(d0)`. -/
def H1Class {n m : Nat} (G : Graph n m) : Type :=
  Quotient (cohomSetoid G)

/-- Cohomology class `[w]` of a 1-cochain `w`. -/
def classOf {n m : Nat} (G : Graph n m) (w : Cochain1 m) : H1Class G :=
  Quotient.mk (cohomSetoid G) w

/-- Zero class `[0]` in `H1Class G`. -/
def zeroClass {n m : Nat} (G : Graph n m) : H1Class G :=
  classOf G (zeroCochain1 m)

/-- Addition of cohomology classes in `H1Class G`. -/
def addClass {n m : Nat} (G : Graph n m) : H1Class G → H1Class G → H1Class G :=
  Quotient.lift₂ (fun w1 w2 => classOf G (addCochain1 w1 w2)) (by
    intro a1 a2 b1 b2 ⟨φ1, h1⟩ ⟨φ2, h2⟩
    apply Quotient.sound
    refine ⟨fun v => φ1 v + φ2 v, fun e => ?_⟩
    have he1 := h1 e
    have he2 := h2 e
    simp only [addCochain1, coboundary0] at he1 he2 ⊢
    omega)

/-- Negation of cohomology classes in `H1Class G`. -/
def negClass {n m : Nat} (G : Graph n m) : H1Class G → H1Class G :=
  Quotient.lift (fun w => classOf G (negCochain1 w)) (by
    intro a b ⟨φ, h⟩
    apply Quotient.sound
    refine ⟨fun v => - φ v, fun e => ?_⟩
    have he := h e
    simp only [negCochain1, coboundary0] at he ⊢
    omega)

theorem addClass_assoc {n m : Nat} (G : Graph n m) (a b c : H1Class G) :
    addClass G (addClass G a b) c = addClass G a (addClass G b c) := by
  refine Quotient.inductionOn₃ a b c fun w1 w2 w3 => ?_
  apply Quotient.sound
  refine ⟨fun _ => 0, fun e => ?_⟩
  simp only [addCochain1, coboundary0]
  omega

theorem addClass_comm {n m : Nat} (G : Graph n m) (a b : H1Class G) :
    addClass G a b = addClass G b a := by
  refine Quotient.inductionOn₂ a b fun w1 w2 => ?_
  apply Quotient.sound
  refine ⟨fun _ => 0, fun e => ?_⟩
  simp only [addCochain1, coboundary0]
  omega

theorem zeroClass_add {n m : Nat} (G : Graph n m) (a : H1Class G) :
    addClass G (zeroClass G) a = a := by
  refine Quotient.inductionOn a fun w => ?_
  apply Quotient.sound
  refine ⟨fun _ => 0, fun e => ?_⟩
  simp only [addCochain1, zeroCochain1, coboundary0]
  omega

theorem add_zeroClass {n m : Nat} (G : Graph n m) (a : H1Class G) :
    addClass G a (zeroClass G) = a := by
  rw [addClass_comm]
  exact zeroClass_add G a

theorem add_negClass {n m : Nat} (G : Graph n m) (a : H1Class G) :
    addClass G a (negClass G a) = zeroClass G := by
  refine Quotient.inductionOn a fun w => ?_
  apply Quotient.sound
  refine ⟨fun _ => 0, fun e => ?_⟩
  simp only [addCochain1, negCochain1, zeroCochain1, coboundary0]
  omega

theorem negClass_add {n m : Nat} (G : Graph n m) (a : H1Class G) :
    addClass G (negClass G a) a = zeroClass G := by
  rw [addClass_comm]
  exact add_negClass G a

/-- A graph tally `G.w` is exact iff its cohomology class `[G.w]` equals `zeroClass G`. -/
theorem exact_iff_class_zero {n m : Nat} (G : Graph n m) :
    Exact G ↔ classOf G G.w = zeroClass G := by
  constructor
  · rintro ⟨φ, hφ⟩
    apply Quotient.sound
    refine ⟨φ, fun e => ?_⟩
    simp only [zeroCochain1, coboundary0, hφ e]
    omega
  · intro hcls
    have hcoh : Cohomologous G G.w (zeroCochain1 m) := Quotient.exact hcls
    obtain ⟨φ, hφ⟩ := hcoh
    refine ⟨φ, fun e => ?_⟩
    have he := hφ e
    simp only [zeroCochain1, coboundary0] at he
    omega

/-- Degree-0 cohomology characterization: `coboundary0 G φ = 0` iff `φ` is constant on every
walk-connected component of `G`. -/
theorem h0_ker_iff_walk_constant {n m : Nat} (G : Graph n m) (φ : Cochain0 n) :
    (∀ e : Fin m, coboundary0 G φ e = 0) ↔
      (∀ u v : Fin n, Nonempty (Walk G u v) → φ u = φ v) := by
  constructor
  · intro hker u v ⟨p⟩
    induction p with
    | nil _ => rfl
    | fwd e p ih =>
        have he := hker e
        simp only [coboundary0] at he
        omega
    | bwd e p ih =>
        have he := hker e
        simp only [coboundary0] at he
        omega
  · intro hconst e
    have hw : Nonempty (Walk G (G.src e) (G.tgt e)) :=
      ⟨Walk.fwd e (Walk.nil (G.tgt e))⟩
    have heq := hconst (G.src e) (G.tgt e) hw
    simp only [coboundary0, heq]
    omega

/-! ## 3. Constructive reachability and component count `compCount G` on `Fin n` -/

/-- Existential Boolean scan over `Fin k`. -/
def finAny : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p ⟨0, Nat.zero_lt_succ k⟩ || finAny k (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Conjunction Boolean scan over `Fin k`. -/
def finAll : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p ⟨0, Nat.zero_lt_succ k⟩ && finAll k (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Count indices in `Fin k` satisfying Boolean predicate `p`. -/
def finCount : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, p =>
      (if p ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) +
        finCount k (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem finAny_eq_true_iff :
    ∀ {k : Nat} (p : Fin k → Bool), finAny k p = true ↔ ∃ i : Fin k, p i = true
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | k + 1, p => by
      simp only [finAny, Bool.or_eq_true, finAny_eq_true_iff]
      constructor
      · rintro (h0 | ⟨i, hi⟩)
        · exact ⟨⟨0, Nat.zero_lt_succ k⟩, h0⟩
        · exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩
      · rintro ⟨⟨val, isLt⟩, hv⟩
        cases val with
        | zero => exact Or.inl hv
        | succ val' => exact Or.inr ⟨⟨val', Nat.lt_of_succ_lt_succ isLt⟩, hv⟩

theorem finAll_eq_true_iff :
    ∀ {k : Nat} (p : Fin k → Bool), finAll k p = true ↔ ∀ i : Fin k, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | k + 1, p => by
      simp only [finAll, Bool.and_eq_true, finAll_eq_true_iff]
      constructor
      · rintro ⟨h0, hs⟩ ⟨val, isLt⟩
        cases val with
        | zero => exact h0
        | succ val' => exact hs ⟨val', Nat.lt_of_succ_lt_succ isLt⟩
      · intro hall
        exact ⟨hall ⟨0, Nat.zero_lt_succ k⟩, fun i => hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩⟩

/-- Undirected single-link adjacency test on `G`. -/
def linkStepAdj {n m : Nat} (G : Graph n m) (u v : Fin n) : Bool :=
  finAny m (fun e => (G.src e == u && G.tgt e == v) || (G.tgt e == u && G.src e == v))

theorem walk_of_linkStepAdj {n m : Nat} {G : Graph n m} {u v : Fin n}
    (h : linkStepAdj G u v = true) : Nonempty (Walk G u v) := by
  obtain ⟨e, he⟩ := (finAny_eq_true_iff _).mp h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Walk.fwd e (Walk.nil _)⟩
  · exact ⟨Walk.bwd e (Walk.nil _)⟩

theorem fin_beq_self {n : Nat} (u : Fin n) : (u == u) = true :=
  beq_iff_eq.mpr rfl

theorem linkStepAdj_fwd {n m : Nat} (G : Graph n m) (e : Fin m) :
    linkStepAdj G (G.src e) (G.tgt e) = true := by
  refine (finAny_eq_true_iff _).mpr ⟨e, ?_⟩
  have h1 : (G.src e == G.src e) = true := fin_beq_self _
  have h2 : (G.tgt e == G.tgt e) = true := fin_beq_self _
  rw [h1, h2]
  rfl

theorem linkStepAdj_bwd {n m : Nat} (G : Graph n m) (e : Fin m) :
    linkStepAdj G (G.tgt e) (G.src e) = true := by
  refine (finAny_eq_true_iff _).mpr ⟨e, ?_⟩
  have h1 : (G.tgt e == G.tgt e) = true := fin_beq_self _
  have h2 : (G.src e == G.src e) = true := fin_beq_self _
  rw [h1, h2]
  cases G.src e == G.tgt e <;> cases G.tgt e == G.src e <;> rfl

/-- Bounded Warshall transitive-reflexive closure stages `0 .. k` over `Fin n`. -/
def warshall {n m : Nat} (G : Graph n m) : Nat → Fin n → Fin n → Bool
  | 0, u, v => (u == v) || linkStepAdj G u v
  | k + 1, u, v =>
      warshall G k u v ||
        (if hk : k < n then warshall G k u ⟨k, hk⟩ && warshall G k ⟨k, hk⟩ v else false)

theorem warshall_mono {n m : Nat} (G : Graph n m) (k : Nat) (u v : Fin n)
    (h : warshall G k u v = true) : warshall G (k + 1) u v = true := by
  simp only [warshall, h, Bool.true_or]

theorem warshall_le {n m : Nat} (G : Graph n m) {k1 k2 : Nat} (hle : k1 ≤ k2)
    (u v : Fin n) (h : warshall G k1 u v = true) : warshall G k2 u v = true := by
  induction k2 with
  | zero =>
      have hk0 : k1 = 0 := by omega
      subst hk0
      exact h
  | succ k2 ih =>
      by_cases heq : k1 = k2 + 1
      · subst heq; exact h
      · exact warshall_mono G k2 u v (ih (by omega))

theorem warshall_refl {n m : Nat} (G : Graph n m) (k : Nat) (u : Fin n) :
    warshall G k u u = true := by
  refine warshall_le G (Nat.zero_le k) u u ?_
  have hu : (u == u) = true := fin_beq_self u
  simp only [warshall, hu, Bool.true_or]

theorem walk_of_warshall {n m : Nat} (G : Graph n m) :
    ∀ (k : Nat) {u v : Fin n}, warshall G k u v = true → Nonempty (Walk G u v)
  | 0, u, v, h => by
      simp only [warshall, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | hstep
      · exact ⟨Walk.nil u⟩
      · exact walk_of_linkStepAdj hstep
  | k + 1, u, v, h => by
      simp only [warshall, Bool.or_eq_true] at h
      rcases h with hk | hmid
      · exact walk_of_warshall G k hk
      · split at hmid
        · next hkn =>
            simp only [Bool.and_eq_true] at hmid
            obtain ⟨p1⟩ := walk_of_warshall G k hmid.1
            obtain ⟨p2⟩ := walk_of_warshall G k hmid.2
            exact ⟨Walk.append p1 p2⟩
        · exact Bool.noConfusion hmid

/-- Key transitive closure lemma: `warshall G k` is transitive across any intermediate place `x`
with `x.val < k`. -/
theorem warshall_trans_lt {n m : Nat} (G : Graph n m) :
    ∀ (k : Nat) {u x v : Fin n},
      x.val < k → warshall G k u x = true → warshall G k x v = true → warshall G k u v = true
  | 0, _, _, _, hx, _, _ => absurd hx (Nat.not_lt_zero _)
  | k + 1, u, x, v, hx, hux, hxv => by
      by_cases hkn : k < n
      · simp only [warshall, dif_pos hkn, Bool.or_eq_true, Bool.and_eq_true] at hux hxv ⊢
        let mid : Fin n := ⟨k, hkn⟩
        by_cases hxk : x.val = k
        · have hxmid : x = mid := Fin.ext hxk
          subst hxmid
          have hum : warshall G k u mid = true := by
            rcases hux with h1 | ⟨h1, _⟩ <;> exact h1
          have hmv : warshall G k mid v = true := by
            rcases hxv with h2 | ⟨_, h2⟩ <;> exact h2
          exact Or.inr ⟨hum, hmv⟩
        · have hxlt : x.val < k := by omega
          rcases hux with hux0 | ⟨hum, hmx⟩
          · rcases hxv with hxv0 | ⟨hxm, hmv⟩
            · exact Or.inl (warshall_trans_lt G k hxlt hux0 hxv0)
            · exact Or.inr ⟨warshall_trans_lt G k hxlt hux0 hxm, hmv⟩
          · rcases hxv with hxv0 | ⟨_, hmv⟩
            · exact Or.inr ⟨hum, warshall_trans_lt G k hxlt hmx hxv0⟩
            · exact Or.inr ⟨hum, hmv⟩
      · have hxlt : x.val < k := by
          have := x.isLt
          omega
        simp only [warshall, dif_neg hkn, Bool.or_false] at hux hxv ⊢
        exact warshall_trans_lt G k hxlt hux hxv

/-- Constructive walk-connectivity decision on `Fin n`. -/
def reachBool {n m : Nat} (G : Graph n m) (u v : Fin n) : Bool :=
  warshall G n u v

theorem reachBool_refl {n m : Nat} (G : Graph n m) (u : Fin n) :
    reachBool G u u = true :=
  warshall_refl G n u

theorem reachBool_trans {n m : Nat} (G : Graph n m) {u x v : Fin n}
    (h1 : reachBool G u x = true) (h2 : reachBool G x v = true) :
    reachBool G u v = true :=
  warshall_trans_lt G n x.isLt h1 h2

theorem reachBool_of_walk {n m : Nat} {G : Graph n m} {u v : Fin n}
    (p : Walk G u v) : reachBool G u v = true := by
  induction p with
  | nil u => exact reachBool_refl G u
  | fwd e p ih =>
      have hstep : reachBool G (G.src e) (G.tgt e) = true :=
        warshall_le G (Nat.zero_le n) _ _ (by simp [warshall, linkStepAdj_fwd])
      exact reachBool_trans G hstep ih
  | bwd e p ih =>
      have hstep : reachBool G (G.tgt e) (G.src e) = true :=
        warshall_le G (Nat.zero_le n) _ _ (by simp [warshall, linkStepAdj_bwd])
      exact reachBool_trans G hstep ih

/-- Soundness and completeness of `reachBool` against `Nonempty (Walk G u v)`. -/
theorem reachBool_iff_nonempty_walk {n m : Nat} (G : Graph n m) (u v : Fin n) :
    reachBool G u v = true ↔ Nonempty (Walk G u v) :=
  ⟨walk_of_warshall G n, fun ⟨p⟩ => reachBool_of_walk p⟩

theorem reachBool_symm {n m : Nat} (G : Graph n m) {u v : Fin n}
    (h : reachBool G u v = true) : reachBool G v u = true := by
  obtain ⟨p⟩ := (reachBool_iff_nonempty_walk G u v).mp h
  exact (reachBool_iff_nonempty_walk G v u).mpr ⟨Walk.reverse p⟩

/-- Place `v` is the minimum-index representative of its walk component. -/
def isCompMin {n m : Nat} (G : Graph n m) (v : Fin n) : Bool :=
  finAll n (fun u => !(reachBool G v u) || decide (v.val ≤ u.val))

/-- Constructive connected-component count `β_0(G)` on `Fin n`. -/
def compCount {n m : Nat} (G : Graph n m) : Nat :=
  finCount n (isCompMin G)

theorem isCompMin_iff {n m : Nat} (G : Graph n m) (v : Fin n) :
    isCompMin G v = true ↔ ∀ u : Fin n, Nonempty (Walk G v u) → v.val ≤ u.val := by
  unfold isCompMin
  rw [finAll_eq_true_iff]
  constructor
  · intro hall u hwalk
    have hr : reachBool G v u = true := (reachBool_iff_nonempty_walk G v u).mpr hwalk
    have hu := hall u
    simp only [hr, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hu
    exact hu
  · intro hmin u
    by_cases hr : reachBool G v u = true
    · have hwalk := (reachBool_iff_nonempty_walk G v u).mp hr
      simp [hr, hmin u hwalk]
    · cases hrb : reachBool G v u
      · rfl
      · exact absurd hrb hr

/-- Scan places `< k` to find the minimum-index place reachable from `v`. -/
def minReachAux {n m : Nat} (G : Graph n m) (v : Fin n) : Nat → Fin n
  | 0 => v
  | k + 1 =>
      if hk : k < n then
        if reachBool G v ⟨k, hk⟩ && decide (k < (minReachAux G v k).val) then ⟨k, hk⟩
        else minReachAux G v k
      else minReachAux G v k

/-- Canonical minimum-index representative of the walk component of `v`. -/
def compRep {n m : Nat} (G : Graph n m) (v : Fin n) : Fin n :=
  minReachAux G v n

theorem reachBool_minReachAux {n m : Nat} (G : Graph n m) (v : Fin n) :
    ∀ k : Nat, reachBool G v (minReachAux G v k) = true
  | 0 => reachBool_refl G v
  | k + 1 => by
      dsimp only [minReachAux]
      by_cases hk : k < n
      · rw [dif_pos hk]
        by_cases hc : (reachBool G v ⟨k, hk⟩ && decide (k < (minReachAux G v k).val)) = true
        · rw [if_pos hc]
          simp only [Bool.and_eq_true] at hc
          exact hc.1
        · rw [if_neg hc]
          exact reachBool_minReachAux G v k
      · rw [dif_neg hk]
        exact reachBool_minReachAux G v k

theorem minReachAux_le_prev {n m : Nat} (G : Graph n m) (v : Fin n) (k : Nat) :
    (minReachAux G v (k + 1)).val ≤ (minReachAux G v k).val := by
  dsimp only [minReachAux]
  by_cases hk : k < n
  · rw [dif_pos hk]
    by_cases hc : (reachBool G v ⟨k, hk⟩ && decide (k < (minReachAux G v k).val)) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      dsimp only
      omega
    · rw [if_neg hc]
      exact Nat.le_refl _
  · rw [dif_neg hk]
    exact Nat.le_refl _

theorem minReachAux_le_of_lt {n m : Nat} (G : Graph n m) (v : Fin n) :
    ∀ (k : Nat) {u : Fin n},
      u.val < k → reachBool G v u = true → (minReachAux G v k).val ≤ u.val
  | 0, _, hu, _ => absurd hu (Nat.not_lt_zero _)
  | k + 1, u, hu, hreach => by
      by_cases huk : u.val = k
      · dsimp only [minReachAux]
        have hk : k < n := by have := u.isLt; omega
        rw [dif_pos hk]
        have hcand : (⟨k, hk⟩ : Fin n) = u := Fin.ext huk.symm
        by_cases hlt : k < (minReachAux G v k).val
        · have hcond : (reachBool G v ⟨k, hk⟩ && decide (k < (minReachAux G v k).val)) = true := by
            rw [hcand]
            simp [hreach, hlt]
          rw [if_pos hcond]
          dsimp only
          omega
        · have hcond : ¬ ((reachBool G v ⟨k, hk⟩ && decide (k < (minReachAux G v k).val)) = true) := by
            simp [hlt]
          rw [if_neg hcond]
          omega
      · have hult : u.val < k := by omega
        exact Nat.le_trans (minReachAux_le_prev G v k) (minReachAux_le_of_lt G v k hult hreach)

theorem compRep_walk {n m : Nat} (G : Graph n m) (v : Fin n) :
    Nonempty (Walk G (compRep G v) v) := by
  have hr : reachBool G (compRep G v) v = true :=
    reachBool_symm G (reachBool_minReachAux G v n)
  exact (reachBool_iff_nonempty_walk G (compRep G v) v).mp hr

theorem isCompMin_compRep {n m : Nat} (G : Graph n m) (v : Fin n) :
    isCompMin G (compRep G v) = true := by
  refine (isCompMin_iff G (compRep G v)).mpr ?_
  intro u ⟨pu⟩
  have hrv : reachBool G v (compRep G v) = true := reachBool_minReachAux G v n
  have hru : reachBool G (compRep G v) u = true := reachBool_of_walk pu
  have hvu : reachBool G v u = true := reachBool_trans G hrv hru
  exact minReachAux_le_of_lt G v n u.isLt hvu

theorem compRep_eq_self_iff {n m : Nat} (G : Graph n m) (v : Fin n) :
    compRep G v = v ↔ isCompMin G v = true := by
  constructor
  · intro heq
    rw [← heq]
    exact isCompMin_compRep G v
  · intro hmin
    have h1 : (compRep G v).val ≤ v.val :=
      minReachAux_le_of_lt G v n v.isLt (reachBool_refl G v)
    have h2 : v.val ≤ (compRep G v).val := by
      have hvw : Nonempty (Walk G v (compRep G v)) :=
        (reachBool_iff_nonempty_walk G v (compRep G v)).mp (reachBool_minReachAux G v n)
      exact (isCompMin_iff G v).mp hmin (compRep G v) hvw
    exact Fin.ext (by omega)

/-- Canonical component equivalence: two places share `compRep` iff a formal walk joins them. -/
theorem compRep_eq_iff_walk {n m : Nat} (G : Graph n m) (u v : Fin n) :
    compRep G u = compRep G v ↔ Nonempty (Walk G u v) := by
  constructor
  · intro heq
    obtain ⟨pu⟩ := compRep_walk G u
    obtain ⟨pv⟩ := compRep_walk G v
    rw [heq] at pu
    exact ⟨Walk.append (Walk.reverse pu) pv⟩
  · intro ⟨puv⟩
    have huv : reachBool G u v = true := reachBool_of_walk puv
    have hvu : reachBool G v u = true := reachBool_symm G huv
    have hle1 : (compRep G u).val ≤ (compRep G v).val := by
      have hv_rep : reachBool G v (compRep G v) = true := reachBool_minReachAux G v n
      exact minReachAux_le_of_lt G u n (compRep G v).isLt (reachBool_trans G huv hv_rep)
    have hle2 : (compRep G v).val ≤ (compRep G u).val := by
      have hu_rep : reachBool G u (compRep G u) = true := reachBool_minReachAux G u n
      exact minReachAux_le_of_lt G v n (compRep G u).isLt (reachBool_trans G hvu hu_rep)
    exact Fin.ext (by omega)

/-! ## 4. Constructive spanning-forest chord basis `Bij (H1Class G) (Fin k → Int)` -/

/-- Transport the start endpoint of a walk along an equality of places. -/
def castWalk {n m : Nat} {G : Graph n m} {r1 r2 v : Fin n}
    (h : r1 = r2) (p : Walk G r2 v) : Walk G r1 v :=
  h ▸ p

theorem tallyWith_castWalk {n m : Nat} {G : Graph n m} (w : Cochain1 m)
    {r1 r2 v : Fin n} (h : r1 = r2) (p : Walk G r2 v) :
    tallyWith w (castWalk h p) = tallyWith w p := by
  cases h
  rfl

/-- Check that a walk traverses solely forest links (`chordLookup e = none`). -/
def usesOnlyForest {n m k : Nat} {G : Graph n m} (chordLookup : Fin m → Option (Fin k)) :
    {u v : Fin n} → Walk G u v → Bool
  | _, _, .nil _ => true
  | _, _, .fwd e p => (chordLookup e).isNone && usesOnlyForest chordLookup p
  | _, _, .bwd e p => (chordLookup e).isNone && usesOnlyForest chordLookup p

/-- Constructive spanning-forest and chord-link presentation of `G` with `c = compCount G`
components and `k` chord links (`n + k = m + c`). -/
structure SpanningForestData {n m : Nat} (G : Graph n m) (c k : Nat) where
  comp_eq : c = compCount G
  rank_eq : n + k = m + c
  rootOf : Fin n → Fin n
  sameRoot : ∀ e : Fin m, rootOf (G.src e) = rootOf (G.tgt e)
  treeRoute : ∀ v : Fin n, Walk G (rootOf v) v
  chordLink : Fin k → Fin m
  chordLookup : Fin m → Option (Fin k)
  chordLookup_chordLink : ∀ i : Fin k, chordLookup (chordLink i) = some i
  chordLink_of_some : ∀ (e : Fin m) (i : Fin k), chordLookup e = some i → chordLink i = e
  treeRoute_forest : ∀ v : Fin n, usesOnlyForest chordLookup (treeRoute v) = true
  forest_tree_step : ∀ e : Fin m, chordLookup e = none →
    (treeRoute (G.tgt e) =
      Walk.append (castWalk (sameRoot e).symm (treeRoute (G.src e))) (Walk.fwd e (Walk.nil (G.tgt e)))) ∨
    (treeRoute (G.src e) =
      Walk.append (castWalk (sameRoot e) (treeRoute (G.tgt e))) (Walk.bwd e (Walk.nil (G.src e))))

/-- Closed basis cycle for chord `i : Fin k`: forest route to `src`, chord step `e`, reverse forest
route from `tgt` back to the component root. -/
def basisCycle {n m c k : Nat} {G : Graph n m} (F : SpanningForestData G c k) (i : Fin k) :
    Walk G (F.rootOf (G.src (F.chordLink i))) (F.rootOf (G.src (F.chordLink i))) :=
  let e := F.chordLink i
  Walk.append (F.treeRoute (G.src e))
    (Walk.fwd e (Walk.reverse (castWalk (F.sameRoot e) (F.treeRoute (G.tgt e)))))

theorem tallyWith_basisCycle {n m c k : Nat} {G : Graph n m}
    (F : SpanningForestData G c k) (w : Cochain1 m) (i : Fin k) :
    tallyWith w (basisCycle F i) =
      tallyWith w (F.treeRoute (G.src (F.chordLink i))) + w (F.chordLink i) -
        tallyWith w (F.treeRoute (G.tgt (F.chordLink i))) := by
  unfold basisCycle
  dsimp only
  rw [tallyWith_append]
  simp only [tallyWith, tallyWith_reverse, tallyWith_castWalk]
  omega

theorem basisCycle_vanishes_on_coboundary0 {n m c k : Nat} {G : Graph n m}
    (F : SpanningForestData G c k) (φ : Cochain0 n) (i : Fin k) :
    tallyWith (coboundary0 G φ) (basisCycle F i) = 0 := by
  rw [tallyWith_coboundary0]
  omega

/-- Forward map of the `H^1` cycle-basis bijection: evaluate `[w]` on the `k` basis chord cycles. -/
def chordTallies {n m c k : Nat} {G : Graph n m} (F : SpanningForestData G c k) :
    H1Class G → (Fin k → Int) :=
  Quotient.lift (fun w i => tallyWith w (basisCycle F i)) (by
    intro w1 w2 ⟨φ, hφ⟩
    funext i
    have hdiff : subCochain1 w1 w2 = coboundary0 G φ := funext hφ
    have hsub := tallyWith_sub w1 w2 (basisCycle F i)
    rw [hdiff, basisCycle_vanishes_on_coboundary0] at hsub
    omega)

/-- Canonical 1-cochain representative assigning `y i` on chord `i` and `0` on all forest links. -/
def cochainOfChords {n m c k : Nat} {G : Graph n m} (F : SpanningForestData G c k)
    (y : Fin k → Int) : Cochain1 m :=
  fun e => match F.chordLookup e with
    | some i => y i
    | none => 0

/-- Backward map of the `H^1` cycle-basis bijection. -/
def classOfChords {n m c k : Nat} {G : Graph n m} (F : SpanningForestData G c k)
    (y : Fin k → Int) : H1Class G :=
  classOf G (cochainOfChords F y)

theorem tallyWith_cochainOfChords_forest {n m c k : Nat} {G : Graph n m}
    (F : SpanningForestData G c k) (y : Fin k → Int) :
    ∀ {u v : Fin n} (p : Walk G u v),
      usesOnlyForest F.chordLookup p = true → tallyWith (cochainOfChords F y) p = 0
  | _, _, .nil _, _ => rfl
  | _, _, .fwd e p, hf => by
      simp only [usesOnlyForest, Bool.and_eq_true, Option.isNone_iff_eq_none] at hf
      have ih := tallyWith_cochainOfChords_forest F y p hf.2
      simp only [tallyWith, cochainOfChords, hf.1, ih]
      omega
  | _, _, .bwd e p, hf => by
      simp only [usesOnlyForest, Bool.and_eq_true, Option.isNone_iff_eq_none] at hf
      have ih := tallyWith_cochainOfChords_forest F y p hf.2
      simp only [tallyWith, cochainOfChords, hf.1, ih]
      omega

theorem forest_step_tally {n m c k : Nat} {G : Graph n m}
    (F : SpanningForestData G c k) (w : Cochain1 m) (e : Fin m)
    (hnone : F.chordLookup e = none) :
    w e = tallyWith w (F.treeRoute (G.tgt e)) - tallyWith w (F.treeRoute (G.src e)) := by
  rcases F.forest_tree_step e hnone with hfwd | hbwd
  · have ht := congrArg (tallyWith w) hfwd
    rw [tallyWith_append, tallyWith_castWalk] at ht
    simp only [tallyWith] at ht
    omega
  · have hs := congrArg (tallyWith w) hbwd
    rw [tallyWith_append, tallyWith_castWalk] at hs
    simp only [tallyWith] at hs
    omega

theorem chordTallies_classOfChords {n m c k : Nat} {G : Graph n m}
    (F : SpanningForestData G c k) (y : Fin k → Int) :
    chordTallies F (classOfChords F y) = y := by
  funext i
  change tallyWith (cochainOfChords F y) (basisCycle F i) = y i
  rw [tallyWith_basisCycle]
  have hs : tallyWith (cochainOfChords F y) (F.treeRoute (G.src (F.chordLink i))) = 0 :=
    tallyWith_cochainOfChords_forest F y _ (F.treeRoute_forest _)
  have ht : tallyWith (cochainOfChords F y) (F.treeRoute (G.tgt (F.chordLink i))) = 0 :=
    tallyWith_cochainOfChords_forest F y _ (F.treeRoute_forest _)
  have hc : cochainOfChords F y (F.chordLink i) = y i := by
    simp [cochainOfChords, F.chordLookup_chordLink i]
  omega

theorem classOfChords_chordTallies {n m c k : Nat} {G : Graph n m}
    (F : SpanningForestData G c k) (cls : H1Class G) :
    classOfChords F (chordTallies F cls) = cls := by
  refine Quotient.inductionOn cls fun w => ?_
  apply Quotient.sound
  apply cohomologous_symm
  refine ⟨fun v => tallyWith w (F.treeRoute v), fun e => ?_⟩
  cases hlook : F.chordLookup e with
  | none =>
      have hf := forest_step_tally F w e hlook
      simp only [cochainOfChords, hlook, coboundary0]
      omega
  | some i =>
      have he : F.chordLink i = e := F.chordLink_of_some e i hlook
      have hrhs :
          tallyWith w (F.treeRoute (G.src (F.chordLink i))) + w (F.chordLink i) -
              tallyWith w (F.treeRoute (G.tgt (F.chordLink i))) =
            tallyWith w (F.treeRoute (G.src e)) + w e -
              tallyWith w (F.treeRoute (G.tgt e)) := by
        rw [he]
      have hb : tallyWith w (basisCycle F i) =
          tallyWith w (F.treeRoute (G.src e)) + w e -
            tallyWith w (F.treeRoute (G.tgt e)) :=
        (tallyWith_basisCycle F w i).trans hrhs
      have hcoch : cochainOfChords F (chordTallies F (Quotient.mk (cohomSetoid G) w)) e =
          tallyWith w (basisCycle F i) := by
        change cochainOfChords F (fun j => tallyWith w (basisCycle F j)) e = tallyWith w (basisCycle F i)
        simp [cochainOfChords, hlook]
      rw [hcoch, hb, coboundary0]
      omega

/-- Explicit two-sided bijection `H1Class G ↔ (Fin k → Int)` of cycle rank `k = m + c - n`. -/
def h1_chord_basis_bij {n m c k : Nat} {G : Graph n m}
    (F : SpanningForestData G c k) : Bij (H1Class G) (Fin k → Int) where
  fwd := chordTallies F
  bwd := classOfChords F
  fwd_bwd := chordTallies_classOfChords F
  bwd_fwd := classOfChords_chordTallies F

theorem chordTallies_addClass {n m c k : Nat} {G : Graph n m}
    (F : SpanningForestData G c k) (a b : H1Class G) (i : Fin k) :
    chordTallies F (addClass G a b) i = chordTallies F a i + chordTallies F b i := by
  refine Quotient.inductionOn₂ a b fun w1 w2 => ?_
  exact tallyWith_add w1 w2 (basisCycle F i)

theorem chordTallies_zeroClass {n m c k : Nat} {G : Graph n m}
    (F : SpanningForestData G c k) (i : Fin k) :
    chordTallies F (zeroClass G) i = 0 :=
  tallyWith_zero (basisCycle F i)

/-! ## 5. Decided fixtures: `reunion`, `chain`, and disconnected `twoCompGraph` -/

theorem reunion_compCount : compCount reunion = 1 := by decide

/-- Spanning tree of `reunion` (`n = 3, m = 3, c = 1, k = 1`): forest links `0, 1`, chord link `2`. -/
def reunionForest : SpanningForestData reunion 1 1 where
  comp_eq := reunion_compCount.symm
  rank_eq := rfl
  rootOf := fun _ => 0
  sameRoot := fun _ => rfl
  treeRoute
    | ⟨0, _⟩ => Walk.nil (G := reunion) 0
    | ⟨1, _⟩ => Walk.fwd (G := reunion) 0 (Walk.nil 1)
    | ⟨2, _⟩ => Walk.fwd (G := reunion) 0 (Walk.fwd (G := reunion) 1 (Walk.nil 2))
  chordLink := fun _ => 2
  chordLookup := fun e => if e.val = 2 then some ⟨0, Nat.zero_lt_one⟩ else none
  chordLookup_chordLink := by decide
  chordLink_of_some := by decide
  treeRoute_forest := fun v =>
    match v with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨q + 3, hlt⟩ => False.elim (by omega)
  forest_tree_step := fun e hnone =>
    match e with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inl rfl
    | ⟨2, _⟩ => False.elim (by simp only [ ↓reduceIte ] at hnone; nomatch hnone)
    | ⟨q + 3, hlt⟩ => False.elim (by omega)

def reunion_h1_bij : Bij (H1Class reunion) (Fin 1 → Int) :=
  h1_chord_basis_bij reunionForest

/-- The single chord basis cycle of `reunion` evaluates `[reunion.w]` to the scream witness `38`. -/
theorem reunion_chord_tally :
    chordTallies reunionForest (classOf reunion reunion.w) ⟨0, Nat.zero_lt_one⟩ = 38 := by
  change tallyWith reunion.w (basisCycle reunionForest ⟨0, Nat.zero_lt_one⟩) = 38
  rw [tallyWith_basisCycle]
  decide

theorem reunion_class_nonzero :
    classOf reunion reunion.w ≠ zeroClass reunion := by
  intro heq
  have h := congrArg (fun cls => chordTallies reunionForest cls ⟨0, Nat.zero_lt_one⟩) heq
  rw [reunion_chord_tally, chordTallies_zeroClass] at h
  omega

theorem chain_compCount : compCount chain = 1 := by decide

/-- Spanning tree of `chain` (`n = 3, m = 2, c = 1, k = 0`): zero chord links. -/
def chainForest : SpanningForestData chain 1 0 where
  comp_eq := chain_compCount.symm
  rank_eq := rfl
  rootOf := fun _ => 0
  sameRoot := fun _ => rfl
  treeRoute
    | ⟨0, _⟩ => Walk.nil (G := chain) 0
    | ⟨1, _⟩ => Walk.fwd (G := chain) 0 (Walk.nil 1)
    | ⟨2, _⟩ => Walk.fwd (G := chain) 0 (Walk.fwd (G := chain) 1 (Walk.nil 2))
  chordLink := fun i => Fin.elim0 i
  chordLookup := fun _ => none
  chordLookup_chordLink := fun i => Fin.elim0 i
  chordLink_of_some := fun _ i _ => Fin.elim0 i
  treeRoute_forest := fun v =>
    match v with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨q + 3, hlt⟩ => False.elim (by omega)
  forest_tree_step := fun e _ =>
    match e with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inl rfl
    | ⟨q + 2, hlt⟩ => False.elim (by omega)

def chain_h1_bij : Bij (H1Class chain) (Fin 0 → Int) :=
  h1_chord_basis_bij chainForest

/-- Because `chain` has `k = 0` chords, every 1-cochain class in `H1Class chain` is `zeroClass chain`. -/
theorem chain_all_classes_zero (cls : H1Class chain) :
    cls = zeroClass chain := by
  have heq : chain_h1_bij.fwd cls = chain_h1_bij.fwd (zeroClass chain) :=
    funext fun i => Fin.elim0 i
  exact (chain_h1_bij.bwd_fwd cls).symm.trans
    ((congrArg chain_h1_bij.bwd heq).trans (chain_h1_bij.bwd_fwd (zeroClass chain)))

/-- Disconnected 2-component graph (`n = 4, m = 3, c = 2, k = 1`):
component `{0, 1}` carries parallel links `0` (tally `3`) and `1` (tally `10`);
component `{2, 3}` carries link `2` (tally `5`). -/
def twoCompGraph : Graph 4 3 where
  src := fun e => if e.val = 2 then 2 else 0
  tgt := fun e => if e.val = 2 then 3 else 1
  w := fun e => if e.val = 0 then 3 else if e.val = 1 then 10 else 5

theorem twoComp_compCount : compCount twoCompGraph = 2 := by decide

/-- Spanning forest of `twoCompGraph` (`c = 2, k = 1`): roots `0` and `2`, chord link `1`. -/
def twoCompForest : SpanningForestData twoCompGraph 2 1 where
  comp_eq := twoComp_compCount.symm
  rank_eq := rfl
  rootOf := fun v => if v.val < 2 then 0 else 2
  sameRoot := fun e =>
    match e with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨q + 3, hlt⟩ => False.elim (by omega)
  treeRoute
    | ⟨0, _⟩ => Walk.nil (G := twoCompGraph) 0
    | ⟨1, _⟩ => Walk.fwd (G := twoCompGraph) 0 (Walk.nil 1)
    | ⟨2, _⟩ => Walk.nil (G := twoCompGraph) 2
    | ⟨3, _⟩ => Walk.fwd (G := twoCompGraph) 2 (Walk.nil 3)
  chordLink := fun _ => 1
  chordLookup := fun e => if e.val = 1 then some ⟨0, Nat.zero_lt_one⟩ else none
  chordLookup_chordLink := by decide
  chordLink_of_some := by decide
  treeRoute_forest := fun v =>
    match v with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  forest_tree_step := fun e hnone =>
    match e with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => False.elim (by simp only [ ↓reduceIte ] at hnone; nomatch hnone)
    | ⟨2, _⟩ => Or.inl rfl
    | ⟨q + 3, hlt⟩ => False.elim (by omega)

def twoComp_h1_bij : Bij (H1Class twoCompGraph) (Fin 1 → Int) :=
  h1_chord_basis_bij twoCompForest

theorem twoComp_chord_tally_and_nonzero :
    chordTallies twoCompForest (classOf twoCompGraph twoCompGraph.w) ⟨0, Nat.zero_lt_one⟩ = 7 ∧
    classOf twoCompGraph twoCompGraph.w ≠ zeroClass twoCompGraph := by
  have h7 : chordTallies twoCompForest (classOf twoCompGraph twoCompGraph.w) ⟨0, Nat.zero_lt_one⟩ = 7 := by
    change tallyWith twoCompGraph.w (basisCycle twoCompForest ⟨0, Nat.zero_lt_one⟩) = 7
    rw [tallyWith_basisCycle]
    decide
  refine ⟨h7, ?_⟩
  intro heq
  have h := congrArg (fun cls => chordTallies twoCompForest cls ⟨0, Nat.zero_lt_one⟩) heq
  rw [h7, chordTallies_zeroClass] at h
  omega

/-- On `twoCompGraph`, `H^0` cocycles (`coboundary0 = 0`) have two independent component values
`φ 0` and `φ 2` (`rank H^0 = 2`). -/
theorem twoComp_h0_two_constants (φ : Cochain0 4) :
    (∀ e : Fin 3, coboundary0 twoCompGraph φ e = 0) ↔ (φ 1 = φ 0 ∧ φ 3 = φ 2) := by
  constructor
  · intro h
    have h0 : φ 1 - φ 0 = 0 := h ⟨0, by decide⟩
    have h2 : φ 3 - φ 2 = 0 := h ⟨2, by decide⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h10, h32⟩ e
    match e with
    | ⟨0, _⟩ => change φ 1 - φ 0 = 0; omega
    | ⟨1, _⟩ => change φ 1 - φ 0 = 0; omega
    | ⟨2, _⟩ => change φ 3 - φ 2 = 0; omega
    | ⟨q + 3, hlt⟩ => exact False.elim (by omega)

end WitnessedDifference.GraphTallyCohomology
