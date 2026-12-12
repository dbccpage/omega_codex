import FiniteQuantum.LggrFiniteResults
import ObserverPresheaf.ObserverPresheafReceiptLimits

/-!
# Observer Presheaf Pilot Slice (`tfq_2520` / `tfq_2513` / `LIB-001079`)

Core-only Lean 4.33.0 formalization of bounded obligations from `tfq_2520`
(`OPS-LEAN-GAP`) and sibling `OBSERVER_PRESHEAF` nodes, combined with Caru's
`(2, 2, 4)` possibilistic and probabilistic counterexample (`arXiv:1701.00656v1`,
`LIB-001079`).

Rules:
- Core Lean 4.33.0 only (no Mathlib, no `Classical.choice`, no `sorry`, no `native_decide`).
- Axioms allowed: `{propext, Quot.sound}` only.
- Uses `Terms` / `Receipt` terminology (`omega_codex/AGENTS.md`) and Claim Hygiene.
-/

set_option autoImplicit false

namespace Experiment.ObserverPresheafPilot

/-! ## 1. Finite Sums and Bell (2, 2, k) Measurement Scenario -/

def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ + sumFinInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ + sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

inductive BellCtx
  | a1b1
  | a1b2
  | a2b1
  | a2b2
  deriving DecidableEq, Repr

inductive OverlapEdge
  | edgeA1
  | edgeA2
  | edgeB1
  | edgeB2
  deriving DecidableEq, Repr

def BellModel (k : Nat) := BellCtx → Fin k → Fin k → Int

def NatBellModel (k : Nat) := BellCtx → Fin k → Fin k → Nat

def margA {k : Nat} (e : BellModel k) (c : BellCtx) (x : Fin k) : Int :=
  sumFinInt k (fun y => e c x y)

def margB {k : Nat} (e : BellModel k) (c : BellCtx) (y : Fin k) : Int :=
  sumFinInt k (fun x => e c x y)

def delta0 {k : Nat} (e : BellModel k) : OverlapEdge → Fin k → Int
  | .edgeA1, x => margA e .a1b1 x - margA e .a1b2 x
  | .edgeA2, x => margA e .a2b1 x - margA e .a2b2 x
  | .edgeB1, y => margB e .a1b1 y - margB e .a2b1 y
  | .edgeB2, y => margB e .a1b2 y - margB e .a2b2 y

def NoSignalling {k : Nat} (e : BellModel k) : Prop :=
  (∀ x, margA e .a1b1 x = margA e .a1b2 x) ∧
  (∀ x, margA e .a2b1 x = margA e .a2b2 x) ∧
  (∀ y, margB e .a1b1 y = margB e .a2b1 y) ∧
  (∀ y, margB e .a1b2 y = margB e .a2b2 y)

theorem delta0_eq_zero_iff_noSignalling (k : Nat) (e : BellModel k) :
    (∀ edge x, delta0 e edge x = 0) ↔ NoSignalling e := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro v
    · exact Int.sub_eq_zero.mp (h .edgeA1 v)
    · exact Int.sub_eq_zero.mp (h .edgeA2 v)
    · exact Int.sub_eq_zero.mp (h .edgeB1 v)
    · exact Int.sub_eq_zero.mp (h .edgeB2 v)
  · intro h edge v
    rcases h with ⟨hA1, hA2, hB1, hB2⟩
    cases edge with
    | edgeA1 => exact Int.sub_eq_zero.mpr (hA1 v)
    | edgeA2 => exact Int.sub_eq_zero.mpr (hA2 v)
    | edgeB1 => exact Int.sub_eq_zero.mpr (hB1 v)
    | edgeB2 => exact Int.sub_eq_zero.mpr (hB2 v)

def delta0Mod2 {k : Nat} (e : BellModel k) (edge : OverlapEdge) (x : Fin k) : Int :=
  (delta0 e edge x) % 2

def NoSignallingMod2 {k : Nat} (e : BellModel k) : Prop :=
  ∀ edge x, delta0Mod2 e edge x = 0

/-! ### 1b. Single-triple 3-context nerve `{0,1}, {0,2}, {0,3}` overlapping on `{0}` (`tfq_2509`) -/

inductive TripleCtx
  | c01
  | c02
  | c03
  deriving DecidableEq, Repr

inductive TripleEdge
  | e12
  | e13
  | e23
  deriving DecidableEq, Repr

def delta0Triple {k : Nat} (alpha : TripleCtx → Fin k → Int) : TripleEdge → Fin k → Int
  | .e12, x => alpha .c01 x - alpha .c02 x
  | .e13, x => alpha .c01 x - alpha .c03 x
  | .e23, x => alpha .c02 x - alpha .c03 x

def delta1Triple {k : Nat} (beta : TripleEdge → Fin k → Int) (x : Fin k) : Int :=
  beta .e23 x - beta .e13 x + beta .e12 x

theorem delta1Triple_comp_delta0Triple_eq_zero {k : Nat}
    (alpha : TripleCtx → Fin k → Int) (x : Fin k) :
    delta1Triple (delta0Triple alpha) x = 0 := by
  dsimp [delta1Triple, delta0Triple]
  omega

theorem coboundary_shift_diff_eq {k : Nat}
    (omega : TripleEdge → Fin k → Int)
    (alpha beta : TripleCtx → Fin k → Int) (edge : TripleEdge) (x : Fin k) :
    (omega edge x - delta0Triple beta edge x) - delta0Triple alpha edge x =
      omega edge x - delta0Triple (fun c y => alpha c y + beta c y) edge x := by
  cases edge <;> dsimp [delta0Triple] <;> omega

/-! ### 1c. Zero-cocycle blindness on Bell(2,2,2) (`tfq_2510`) -/

abbrev GlobalAssign (k : Nat) := Fin k × Fin k × Fin k × Fin k

def projCtx {k : Nat} : BellCtx → GlobalAssign k → Fin k × Fin k
  | .a1b1, (a1, _, b1, _) => (a1, b1)
  | .a1b2, (a1, _, _, b2) => (a1, b2)
  | .a2b1, (_, a2, b1, _) => (a2, b1)
  | .a2b2, (_, a2, _, b2) => (a2, b2)

def natToIntModel {k : Nat} (e : NatBellModel k) : BellModel k :=
  fun c x y => Int.ofNat (e c x y)

def bellNC2 : NatBellModel 2
  | .a1b1, ⟨0, _⟩, ⟨0, _⟩ => 1
  | .a1b1, ⟨1, _⟩, ⟨0, _⟩ => 1
  | .a1b2, ⟨0, _⟩, ⟨0, _⟩ => 1
  | .a1b2, ⟨1, _⟩, ⟨1, _⟩ => 1
  | .a2b1, ⟨0, _⟩, ⟨0, _⟩ => 2
  | .a2b2, ⟨0, _⟩, ⟨0, _⟩ => 1
  | .a2b2, ⟨0, _⟩, ⟨1, _⟩ => 1
  | _, _, _ => 0

def prBox2 : NatBellModel 2
  | .a1b1, ⟨0, _⟩, ⟨0, _⟩ => 1
  | .a1b1, ⟨1, _⟩, ⟨1, _⟩ => 1
  | .a1b2, ⟨0, _⟩, ⟨0, _⟩ => 1
  | .a1b2, ⟨1, _⟩, ⟨1, _⟩ => 1
  | .a2b1, ⟨0, _⟩, ⟨0, _⟩ => 1
  | .a2b1, ⟨1, _⟩, ⟨1, _⟩ => 1
  | .a2b2, ⟨0, _⟩, ⟨1, _⟩ => 1
  | .a2b2, ⟨1, _⟩, ⟨0, _⟩ => 1
  | _, _, _ => 0

def InGlobalSupport {k : Nat} (e : NatBellModel k) (g : GlobalAssign k) : Prop :=
  ∀ c : BellCtx, 0 < e c (projCtx c g).1 (projCtx c g).2

instance decidableInGlobalSupport {k : Nat} (e : NatBellModel k) (g : GlobalAssign k) :
    Decidable (InGlobalSupport e g) :=
  decidable_of_iff
    (0 < e .a1b1 (projCtx .a1b1 g).1 (projCtx .a1b1 g).2 ∧
     0 < e .a1b2 (projCtx .a1b2 g).1 (projCtx .a1b2 g).2 ∧
     0 < e .a2b1 (projCtx .a2b1 g).1 (projCtx .a2b1 g).2 ∧
     0 < e .a2b2 (projCtx .a2b2 g).1 (projCtx .a2b2 g).2)
    ⟨fun ⟨h1, h2, h3, h4⟩ c => match c with
       | .a1b1 => h1 | .a1b2 => h2 | .a2b1 => h3 | .a2b2 => h4,
     fun h => ⟨h .a1b1, h .a1b2, h .a2b1, h .a2b2⟩⟩

private theorem fin2_elim {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ x : Fin 2, P x := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 _) hv)

private theorem fin4_elim {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ x : Fin 4, P x := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 4 _) hv)

def all4Fin2 (P : GlobalAssign 2 → Bool) : Bool :=
  (List.finRange 2).all fun a1 =>
    (List.finRange 2).all fun a2 =>
      (List.finRange 2).all fun b1 =>
        (List.finRange 2).all fun b2 =>
          P (a1, a2, b1, b2)

theorem all4Fin2_eq_true_iff (P : GlobalAssign 2 → Bool) :
    all4Fin2 P = true ↔ ∀ g : GlobalAssign 2, P g = true := by
  constructor
  · intro h ⟨a1, a2, b1, b2⟩
    unfold all4Fin2 at h
    have ha1 := (List.all_eq_true.mp h) a1 (List.mem_finRange a1)
    have ha2 := (List.all_eq_true.mp ha1) a2 (List.mem_finRange a2)
    have hb1 := (List.all_eq_true.mp ha2) b1 (List.mem_finRange b1)
    exact (List.all_eq_true.mp hb1) b2 (List.mem_finRange b2)
  · intro h
    unfold all4Fin2
    apply List.all_eq_true.mpr; intro a1 _
    apply List.all_eq_true.mpr; intro a2 _
    apply List.all_eq_true.mpr; intro b1 _
    apply List.all_eq_true.mpr; intro b2 _
    exact h (a1, a2, b1, b2)

theorem bellNC2_delta0_zero :
    ∀ edge : OverlapEdge, ∀ x : Fin 2, delta0 (natToIntModel bellNC2) edge x = 0 := by
  intro edge
  apply fin2_elim
  · cases edge <;> decide
  · cases edge <;> decide

theorem prBox2_delta0_zero :
    ∀ edge : OverlapEdge, ∀ x : Fin 2, delta0 (natToIntModel prBox2) edge x = 0 := by
  intro edge
  apply fin2_elim
  · cases edge <;> decide
  · cases edge <;> decide

theorem zero_cocycle_blind_on_bell2 :
    (∀ edge x, delta0 (natToIntModel bellNC2) edge x = 0) ∧
    (∀ edge x, delta0 (natToIntModel prBox2) edge x = 0) ∧
    InGlobalSupport bellNC2 (0, 0, 0, 0) ∧
    (∀ g : GlobalAssign 2, ¬ InGlobalSupport prBox2 g) := by
  refine ⟨bellNC2_delta0_zero, prBox2_delta0_zero, ?_, ?_⟩
  · decide
  · have hall : all4Fin2 (fun g => !decide (InGlobalSupport prBox2 g)) = true := by decide
    have hfor := (all4Fin2_eq_true_iff _).mp hall
    intro g hg
    have hne := hfor g
    simp at hne
    exact hne hg

/-! ## 2. Strong Contextuality iff Zero Feasible Noncontextual Weight (`tfq_2520`, `tfq_2504`) -/

def PointwiseFeasible {k : Nat} (e : NatBellModel k) (lam : GlobalAssign k → Nat) : Prop :=
  ∀ c : BellCtx, ∀ g : GlobalAssign k, lam g ≤ e c (projCtx c g).1 (projCtx c g).2

theorem exists_bad_ctx_of_not_inGlobalSupport {k : Nat} (e : NatBellModel k) (g : GlobalAssign k)
    (hnot : ¬ InGlobalSupport e g) :
    ∃ c : BellCtx, e c (projCtx c g).1 (projCtx c g).2 = 0 := by
  by_cases h1 : 0 < e .a1b1 (projCtx .a1b1 g).1 (projCtx .a1b1 g).2
  · by_cases h2 : 0 < e .a1b2 (projCtx .a1b2 g).1 (projCtx .a1b2 g).2
    · by_cases h3 : 0 < e .a2b1 (projCtx .a2b1 g).1 (projCtx .a2b1 g).2
      · by_cases h4 : 0 < e .a2b2 (projCtx .a2b2 g).1 (projCtx .a2b2 g).2
        · exfalso; apply hnot; intro c; cases c <;> assumption
        · exact ⟨.a2b2, Nat.eq_zero_of_not_pos h4⟩
      · exact ⟨.a2b1, Nat.eq_zero_of_not_pos h3⟩
    · exact ⟨.a1b2, Nat.eq_zero_of_not_pos h2⟩
  · exact ⟨.a1b1, Nat.eq_zero_of_not_pos h1⟩

private def min4 (a b c d : Nat) : Nat :=
  Nat.min (Nat.min a b) (Nat.min c d)

private theorem min4_pos_of_pos {a b c d : Nat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : 0 < min4 a b c d :=
  Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨ha, hb⟩, Nat.lt_min.mpr ⟨hc, hd⟩⟩

private theorem min4_le_components (a b c d : Nat) :
    min4 a b c d ≤ a ∧ min4 a b c d ≤ b ∧ min4 a b c d ≤ c ∧ min4 a b c d ≤ d :=
  ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left a b),
   Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right a b),
   Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left c d),
   Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right c d)⟩

theorem strongContextuality_iff_no_positive_subdist {k : Nat} (e : NatBellModel k) :
    (∀ g : GlobalAssign k, ¬ InGlobalSupport e g) ↔
    (∀ lam : GlobalAssign k → Nat, PointwiseFeasible e lam → ∀ g : GlobalAssign k, lam g = 0) := by
  constructor
  · intro hsc lam hfeas g
    obtain ⟨c, hc0⟩ := exists_bad_ctx_of_not_inGlobalSupport e g (hsc g)
    have hle := hfeas c g
    rw [hc0] at hle
    exact Nat.le_zero.mp hle
  · intro hzero g hg
    let w : Nat := min4
      (e .a1b1 (projCtx .a1b1 g).1 (projCtx .a1b1 g).2)
      (e .a1b2 (projCtx .a1b2 g).1 (projCtx .a1b2 g).2)
      (e .a2b1 (projCtx .a2b1 g).1 (projCtx .a2b1 g).2)
      (e .a2b2 (projCtx .a2b2 g).1 (projCtx .a2b2 g).2)
    let lam : GlobalAssign k → Nat := fun h => if decide (h = g) then w else 0
    have hfeas : PointwiseFeasible e lam := by
      intro c h
      by_cases heq : h = g
      · subst heq
        have hdec : decide (h = h) = true := decide_eq_true rfl
        dsimp [lam]
        rw [hdec]
        have hcomp := min4_le_components
          (e .a1b1 (projCtx .a1b1 h).1 (projCtx .a1b1 h).2)
          (e .a1b2 (projCtx .a1b2 h).1 (projCtx .a1b2 h).2)
          (e .a2b1 (projCtx .a2b1 h).1 (projCtx .a2b1 h).2)
          (e .a2b2 (projCtx .a2b2 h).1 (projCtx .a2b2 h).2)
        cases c with
        | a1b1 => exact hcomp.1
        | a1b2 => exact hcomp.2.1
        | a2b1 => exact hcomp.2.2.1
        | a2b2 => exact hcomp.2.2.2
      · have hdec : decide (h = g) = false := decide_eq_false heq
        dsimp [lam]
        rw [hdec]
        exact Nat.zero_le _
    have hw0 := hzero lam hfeas g
    have hdec : decide (g = g) = true := decide_eq_true rfl
    dsimp [lam] at hw0
    rw [hdec] at hw0
    change w = 0 at hw0
    have hwpos : 0 < w := min4_pos_of_pos (hg .a1b1) (hg .a1b2) (hg .a2b1) (hg .a2b2)
    rw [hw0] at hwpos
    exact Nat.lt_irrefl 0 hwpos

theorem no_positive_joint_meas_of_strongContextuality {k : Nat}
    (e : NatBellModel k)
    (hsc : ∀ g : GlobalAssign k, ¬ InGlobalSupport e g)
    (q : LggrFiniteResults.Meas (GlobalAssign k))
    (hsupp : ∀ c : BellCtx, ∀ p : Fin k × Fin k, e c p.1 p.2 = 0 →
      LggrFiniteResults.weightAt (LggrFiniteResults.push (projCtx c) q) p = 0) :
    LggrFiniteResults.mass q = 0 := by
  by_cases hpos : 0 < LggrFiniteResults.mass q
  · exfalso
    obtain ⟨elem, helem, hp⟩ := LggrFiniteResults.exists_positive_entry q hpos
    obtain ⟨c, hc0⟩ := exists_bad_ctx_of_not_inGlobalSupport e elem.1 (hsc elem.1)
    have hz := hsupp c (projCtx c elem.1) hc0
    have hmem : (projCtx c elem.1, elem.2) ∈ LggrFiniteResults.push (projCtx c) q :=
      List.mem_map.mpr ⟨elem, helem, rfl⟩
    have h0 := LggrFiniteResults.entry_weight_zero_of_weightAt_zero _ _ hz _ hmem rfl
    omega
  · exact Nat.eq_zero_of_not_pos hpos

/-! ## 3. Maximal-Cover Unique Gluing vs. Arc-Cover `NoGlobalExtension` (`tfq_2506`–`tfq_2508`) -/

def SupportTable (k : Nat) := BellCtx → Fin k → Fin k → Bool

structure MaximalFamily {k : Nat} (S : SupportTable k) where
  s11 : Fin k × Fin k
  s12 : Fin k × Fin k
  s21 : Fin k × Fin k
  s22 : Fin k × Fin k
  valid11 : S .a1b1 s11.1 s11.2 = true
  valid12 : S .a1b2 s12.1 s12.2 = true
  valid21 : S .a2b1 s21.1 s21.2 = true
  valid22 : S .a2b2 s22.1 s22.2 = true
  matchA1 : s11.1 = s12.1
  matchA2 : s21.1 = s22.1
  matchB1 : s11.2 = s21.2
  matchB2 : s12.2 = s22.2

def IsSupportGlobal {k : Nat} (S : SupportTable k) (g : GlobalAssign k) : Prop :=
  ∀ c : BellCtx, S c (projCtx c g).1 (projCtx c g).2 = true

theorem maximal_family_unique_global_extension {k : Nat} (S : SupportTable k)
    (fam : MaximalFamily S) :
    ∃ g : GlobalAssign k,
      IsSupportGlobal S g ∧
      projCtx .a1b1 g = fam.s11 ∧
      projCtx .a1b2 g = fam.s12 ∧
      projCtx .a2b1 g = fam.s21 ∧
      projCtx .a2b2 g = fam.s22 ∧
      ∀ g' : GlobalAssign k,
        (projCtx .a1b1 g' = fam.s11 ∧ projCtx .a1b2 g' = fam.s12 ∧
         projCtx .a2b1 g' = fam.s21 ∧ projCtx .a2b2 g' = fam.s22) → g' = g := by
  let g : GlobalAssign k := (fam.s11.1, fam.s21.1, fam.s11.2, fam.s12.2)
  refine ⟨g, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro c
    cases c with
    | a1b1 => exact fam.valid11
    | a1b2 =>
      dsimp [projCtx, g]
      rw [fam.matchA1]
      exact fam.valid12
    | a2b1 =>
      dsimp [projCtx, g]
      rw [fam.matchB1]
      exact fam.valid21
    | a2b2 =>
      dsimp [projCtx, g]
      rw [fam.matchA2, fam.matchB2]
      exact fam.valid22
  · dsimp [projCtx, g]
    rw [fam.matchA1]
  · dsimp [projCtx, g]
    rw [fam.matchB1]
  · dsimp [projCtx, g]
    rw [fam.matchA2, fam.matchB2]
  · intro ⟨a1', a2', b1', b2'⟩ ⟨h11, h12, h21, _⟩
    dsimp [projCtx] at h11 h12 h21
    have ha1 : a1' = fam.s11.1 := congrArg Prod.fst h11
    have ha2 : a2' = fam.s21.1 := congrArg Prod.fst h21
    have hb1 : b1' = fam.s11.2 := congrArg Prod.snd h11
    have hb2 : b2' = fam.s12.2 := congrArg Prod.snd h12
    subst ha1 ha2 hb1 hb2
    rfl

def bellNCSupport : SupportTable 2
  | c, x, y => decide (0 < bellNC2 c x y)

abbrev TripleAssign := Fin 2 × Fin 2 × Fin 2

def leftArcAllowed (t : TripleAssign) : Bool :=
  bellNCSupport .a1b1 t.1 t.2.2 && bellNCSupport .a2b1 t.2.1 t.2.2

def rightArcAllowed (t : TripleAssign) : Bool :=
  bellNCSupport .a2b1 t.1 t.2.1 && bellNCSupport .a2b2 t.1 t.2.2

def isArcMatching (L R : TripleAssign) : Bool :=
  leftArcAllowed L && rightArcAllowed R && decide (L.2.1 = R.1) && decide (L.2.2 = R.2.1)

def arcExtendsGlobally (L R : TripleAssign) : Bool :=
  isArcMatching L R && bellNCSupport .a1b2 L.1 R.2.2

def allFin2Triples : List TripleAssign :=
  (List.finRange 2).flatMap fun x =>
    (List.finRange 2).flatMap fun y =>
      (List.finRange 2).map fun z => (x, y, z)

def matchingArcPairs : List (TripleAssign × TripleAssign) :=
  allFin2Triples.flatMap fun L =>
    (allFin2Triples.filter fun R => isArcMatching L R).map fun R => (L, R)

def extendableArcPairs : List (TripleAssign × TripleAssign) :=
  matchingArcPairs.filter fun p => arcExtendsGlobally p.1 p.2

def ngeArcPairs : List (TripleAssign × TripleAssign) :=
  matchingArcPairs.filter fun p => !arcExtendsGlobally p.1 p.2

theorem arc_cover_nge_witness_counts :
    matchingArcPairs.length = 4 ∧
    extendableArcPairs.length = 2 ∧
    ngeArcPairs.length = 2 ∧
    isArcMatching (0, 0, 0) (0, 0, 1) = true ∧
    arcExtendsGlobally (0, 0, 0) (0, 0, 1) = false ∧
    isArcMatching (1, 0, 0) (0, 0, 0) = true ∧
    arcExtendsGlobally (1, 0, 0) (0, 0, 0) = false := by
  decide

/-! ## 4. Caru's (2, 2, 4) Counterexample (`LIB-001079` Appendix A + Section 4, `tfq_2513`, `tfq_2520`) -/

def caruTable1 : SupportTable 4
  | .a1b1, ⟨0, _⟩, ⟨0, _⟩ => true
  | .a1b1, ⟨1, _⟩, ⟨1, _⟩ => true
  | .a1b1, ⟨2, _⟩, ⟨2, _⟩ => true
  | .a1b1, ⟨3, _⟩, ⟨3, _⟩ => true
  | .a1b2, ⟨0, _⟩, ⟨0, _⟩ => true
  | .a1b2, ⟨1, _⟩, ⟨0, _⟩ => true
  | .a1b2, ⟨1, _⟩, ⟨1, _⟩ => true
  | .a1b2, ⟨2, _⟩, ⟨1, _⟩ => true
  | .a1b2, ⟨2, _⟩, ⟨2, _⟩ => true
  | .a1b2, ⟨3, _⟩, ⟨2, _⟩ => true
  | .a1b2, ⟨3, _⟩, ⟨3, _⟩ => true
  | .a2b1, ⟨0, _⟩, ⟨0, _⟩ => true
  | .a2b1, ⟨1, _⟩, ⟨0, _⟩ => true
  | .a2b1, ⟨1, _⟩, ⟨1, _⟩ => true
  | .a2b1, ⟨2, _⟩, ⟨1, _⟩ => true
  | .a2b1, ⟨2, _⟩, ⟨2, _⟩ => true
  | .a2b1, ⟨3, _⟩, ⟨2, _⟩ => true
  | .a2b1, ⟨3, _⟩, ⟨3, _⟩ => true
  | .a2b2, ⟨0, _⟩, ⟨1, _⟩ => true
  | .a2b2, ⟨1, _⟩, ⟨2, _⟩ => true
  | .a2b2, ⟨2, _⟩, ⟨3, _⟩ => true
  | .a2b2, ⟨3, _⟩, ⟨0, _⟩ => true
  | _, _, _ => false

/-- Strictly positive integer-weighted no-signalling model on `caruTable1` (total mass 10 per context). -/
def caru10 : NatBellModel 4
  | .a1b1, ⟨0, _⟩, ⟨0, _⟩ => 3
  | .a1b1, ⟨1, _⟩, ⟨1, _⟩ => 2
  | .a1b1, ⟨2, _⟩, ⟨2, _⟩ => 2
  | .a1b1, ⟨3, _⟩, ⟨3, _⟩ => 3
  | .a1b2, ⟨0, _⟩, ⟨0, _⟩ => 3
  | .a1b2, ⟨1, _⟩, ⟨0, _⟩ => 1
  | .a1b2, ⟨1, _⟩, ⟨1, _⟩ => 1
  | .a1b2, ⟨2, _⟩, ⟨1, _⟩ => 1
  | .a1b2, ⟨2, _⟩, ⟨2, _⟩ => 1
  | .a1b2, ⟨3, _⟩, ⟨2, _⟩ => 1
  | .a1b2, ⟨3, _⟩, ⟨3, _⟩ => 2
  | .a2b1, ⟨0, _⟩, ⟨0, _⟩ => 2
  | .a2b1, ⟨1, _⟩, ⟨0, _⟩ => 1
  | .a2b1, ⟨1, _⟩, ⟨1, _⟩ => 1
  | .a2b1, ⟨2, _⟩, ⟨1, _⟩ => 1
  | .a2b1, ⟨2, _⟩, ⟨2, _⟩ => 1
  | .a2b1, ⟨3, _⟩, ⟨2, _⟩ => 1
  | .a2b1, ⟨3, _⟩, ⟨3, _⟩ => 3
  | .a2b2, ⟨0, _⟩, ⟨1, _⟩ => 2
  | .a2b2, ⟨1, _⟩, ⟨2, _⟩ => 2
  | .a2b2, ⟨2, _⟩, ⟨3, _⟩ => 2
  | .a2b2, ⟨3, _⟩, ⟨0, _⟩ => 4
  | _, _, _ => 0

def all4Fin4 (P : GlobalAssign 4 → Bool) : Bool :=
  (List.finRange 4).all fun a1 =>
    (List.finRange 4).all fun a2 =>
      (List.finRange 4).all fun b1 =>
        (List.finRange 4).all fun b2 =>
          P (a1, a2, b1, b2)

theorem all4Fin4_eq_true_iff (P : GlobalAssign 4 → Bool) :
    all4Fin4 P = true ↔ ∀ g : GlobalAssign 4, P g = true := by
  constructor
  · intro h ⟨a1, a2, b1, b2⟩
    unfold all4Fin4 at h
    have ha1 := (List.all_eq_true.mp h) a1 (List.mem_finRange a1)
    have ha2 := (List.all_eq_true.mp ha1) a2 (List.mem_finRange a2)
    have hb1 := (List.all_eq_true.mp ha2) b1 (List.mem_finRange b1)
    exact (List.all_eq_true.mp hb1) b2 (List.mem_finRange b2)
  · intro h
    unfold all4Fin4
    apply List.all_eq_true.mpr; intro a1 _
    apply List.all_eq_true.mpr; intro a2 _
    apply List.all_eq_true.mpr; intro b1 _
    apply List.all_eq_true.mpr; intro b2 _
    exact h (a1, a2, b1, b2)

def allFin4 (Q : Fin 4 → Bool) : Bool :=
  Q 0 && Q 1 && Q 2 && Q 3

theorem allFin4_eq_true_iff (Q : Fin 4 → Bool) :
    allFin4 Q = true ↔ ∀ i : Fin 4, Q i = true := by
  constructor
  · intro h
    unfold allFin4 at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact fin4_elim h0 h1 h2 h3
  · intro h
    unfold allFin4
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

def allCtxFin4 (P : BellCtx → Fin 4 → Fin 4 → Bool) : Bool :=
  allFin4 (fun x => allFin4 (P .a1b1 x)) &&
  allFin4 (fun x => allFin4 (P .a1b2 x)) &&
  allFin4 (fun x => allFin4 (P .a2b1 x)) &&
  allFin4 (fun x => allFin4 (P .a2b2 x))

theorem allCtxFin4_eq_true_iff (P : BellCtx → Fin 4 → Fin 4 → Bool) :
    allCtxFin4 P = true ↔ ∀ c x y, P c x y = true := by
  constructor
  · intro h c x y
    unfold allCtxFin4 at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    cases c with
    | a1b1 => exact (allFin4_eq_true_iff _).mp ((allFin4_eq_true_iff _).mp h1 x) y
    | a1b2 => exact (allFin4_eq_true_iff _).mp ((allFin4_eq_true_iff _).mp h2 x) y
    | a2b1 => exact (allFin4_eq_true_iff _).mp ((allFin4_eq_true_iff _).mp h3 x) y
    | a2b2 => exact (allFin4_eq_true_iff _).mp ((allFin4_eq_true_iff _).mp h4 x) y
  · intro h
    unfold allCtxFin4
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · apply (allFin4_eq_true_iff _).mpr; intro x; apply (allFin4_eq_true_iff _).mpr; intro y; exact h .a1b1 x y
    · apply (allFin4_eq_true_iff _).mpr; intro x; apply (allFin4_eq_true_iff _).mpr; intro y; exact h .a1b2 x y
    · apply (allFin4_eq_true_iff _).mpr; intro x; apply (allFin4_eq_true_iff _).mpr; intro y; exact h .a2b1 x y
    · apply (allFin4_eq_true_iff _).mpr; intro x; apply (allFin4_eq_true_iff _).mpr; intro y; exact h .a2b2 x y

theorem caru10_pos_iff_table1 :
    ∀ c : BellCtx, ∀ x y : Fin 4, (0 < caru10 c x y) ↔ caruTable1 c x y = true := by
  have hall : allCtxFin4 (fun c x y => decide (0 < caru10 c x y) == caruTable1 c x y) = true := by decide
  have hfor := (allCtxFin4_eq_true_iff _).mp hall
  intro c x y
  have hxy : decide (0 < caru10 c x y) = caruTable1 c x y := beq_iff_eq.mp (hfor c x y)
  constructor
  · intro hpos
    have hd : decide (0 < caru10 c x y) = true := decide_eq_true hpos
    rw [hd] at hxy
    exact hxy.symm
  · intro ht
    rw [ht] at hxy
    exact of_decide_eq_true hxy

def ctxMassNat {k : Nat} (e : NatBellModel k) (c : BellCtx) : Nat :=
  sumFinNat k (fun x => sumFinNat k (fun y => e c x y))

theorem caru10_mass_ten : ∀ c : BellCtx, ctxMassNat caru10 c = 10 := by
  intro c
  cases c <;> decide

theorem caru10_noSignalling : NoSignalling (natToIntModel caru10) := by
  rw [← delta0_eq_zero_iff_noSignalling]
  intro edge
  apply fin4_elim
  · cases edge <;> decide
  · cases edge <;> decide
  · cases edge <;> decide
  · cases edge <;> decide

theorem caru10_strongly_contextual : ∀ g : GlobalAssign 4, ¬ InGlobalSupport caru10 g := by
  have hall : all4Fin4 (fun g => !decide (InGlobalSupport caru10 g)) = true := by decide
  have hfor := (all4Fin4_eq_true_iff _).mp hall
  intro g hg
  have hne := hfor g
  simp at hne
  exact hne hg

theorem caru10_every_feasible_meas_mass_zero
    (q : LggrFiniteResults.Meas (GlobalAssign 4))
    (hsupp : ∀ c : BellCtx, ∀ p : Fin 4 × Fin 4, caru10 c p.1 p.2 = 0 →
      LggrFiniteResults.weightAt (LggrFiniteResults.push (projCtx c) q) p = 0) :
    LggrFiniteResults.mass q = 0 :=
  no_positive_joint_meas_of_strongContextuality caru10 caru10_strongly_contextual q hsupp

/-! ### 4b. Audit of LIB-001079 Section 4 subscript defect and all 22 `F_Z S` / `F_{Z_2} S` witnesses -/

theorem caru_section4_literal_subscript_refuted :
    caruTable1 .a1b1 1 0 = false ∧ caruTable1 .a1b2 1 0 = true := by
  decide

private def zUp1 (x y : Fin 4) : Int :=
  if (x = 0 ∧ y = 0) then 1 else if (x = 1 ∧ y = 0) then -1 else if (x = 1 ∧ y = 1) then 1 else 0

private def zUp2 (x y : Fin 4) : Int :=
  if (x = 1 ∧ y = 1) then 1 else if (x = 2 ∧ y = 1) then -1 else if (x = 2 ∧ y = 2) then 1 else 0

private def zUp3 (x y : Fin 4) : Int :=
  if (x = 2 ∧ y = 2) then 1 else if (x = 3 ∧ y = 2) then -1 else if (x = 3 ∧ y = 3) then 1 else 0

private def zDown01 (x y : Fin 4) : Int :=
  if (x = 1 ∧ y = 0) then 1 else if (x = 1 ∧ y = 1) then -1
  else if (x = 2 ∧ y = 1) then 1 else if (x = 2 ∧ y = 2) then -1
  else if (x = 3 ∧ y = 2) then 1 else 0

private def zDown12 (x y : Fin 4) : Int :=
  if (x = 2 ∧ y = 1) then 1 else if (x = 2 ∧ y = 2) then -1
  else if (x = 3 ∧ y = 2) then 1 else 0

private def zUp12 (x y : Fin 4) : Int :=
  if (x = 0 ∧ y = 0) then 1 else if (x = 1 ∧ y = 0) then -1 else if (x = 1 ∧ y = 1) then 1
  else if (x = 2 ∧ y = 1) then -1 else if (x = 2 ∧ y = 2) then 1 else 0

private def zUp23 (x y : Fin 4) : Int :=
  if (x = 1 ∧ y = 1) then 1 else if (x = 2 ∧ y = 1) then -1 else if (x = 2 ∧ y = 2) then 1
  else if (x = 3 ∧ y = 2) then -1 else if (x = 3 ∧ y = 3) then 1 else 0

private def zUp01 (x y : Fin 4) : Int :=
  if (x = 1 ∧ y = 0) then 1 else if (x = 1 ∧ y = 1) then -1 else if (x = 2 ∧ y = 1) then 1 else 0

private def point (px py : Fin 4) (x y : Fin 4) : Int :=
  if x = px ∧ y = py then 1 else 0

/-- Exact verified {-1,0,1} compatible family on `caruTable1` for every `(c0, x0, y0)` in `caruTable1`. -/
def caruWitnessZ (c0 : BellCtx) (x0 y0 : Fin 4) : BellModel 4 :=
  fun c x y =>
    if c0 = .a1b1 ∧ x0 = 0 ∧ y0 = 0 then
      match c with
      | .a1b1 => point 0 0 x y | .a1b2 => zUp1 x y | .a2b1 => point 0 0 x y | .a2b2 => point 0 1 x y
    else if (c0 = .a1b1 ∧ x0 = 1 ∧ y0 = 1) ∨ (c0 = .a1b2 ∧ x0 = 1 ∧ y0 = 1) ∨ (c0 = .a2b2 ∧ x0 = 0 ∧ y0 = 1) then
      match c with
      | .a1b1 => point 1 1 x y | .a1b2 => point 1 1 x y | .a2b1 => zUp1 x y | .a2b2 => point 0 1 x y
    else if (c0 = .a1b1 ∧ x0 = 2 ∧ y0 = 2) ∨ (c0 = .a1b2 ∧ x0 = 2 ∧ y0 = 2) ∨ (c0 = .a2b2 ∧ x0 = 1 ∧ y0 = 2) then
      match c with
      | .a1b1 => point 2 2 x y | .a1b2 => point 2 2 x y | .a2b1 => zUp2 x y | .a2b2 => point 1 2 x y
    else if (c0 = .a1b1 ∧ x0 = 3 ∧ y0 = 3) ∨ (c0 = .a1b2 ∧ x0 = 3 ∧ y0 = 3) ∨ (c0 = .a2b2 ∧ x0 = 2 ∧ y0 = 3) then
      match c with
      | .a1b1 => point 3 3 x y | .a1b2 => point 3 3 x y | .a2b1 => zUp3 x y | .a2b2 => point 2 3 x y
    else if c0 = .a1b2 ∧ x0 = 0 ∧ y0 = 0 then
      match c with
      | .a1b1 => point 0 0 x y | .a1b2 => point 0 0 x y | .a2b1 => zDown01 x y | .a2b2 => point 3 0 x y
    else if c0 = .a1b2 ∧ x0 = 1 ∧ y0 = 0 then
      match c with
      | .a1b1 => point 1 1 x y | .a1b2 => point 1 0 x y | .a2b1 => zDown12 x y | .a2b2 => point 3 0 x y
    else if c0 = .a1b2 ∧ x0 = 2 ∧ y0 = 1 then
      match c with
      | .a1b1 => point 2 2 x y | .a1b2 => point 2 1 x y | .a2b1 => zUp12 x y | .a2b2 => point 0 1 x y
    else if c0 = .a1b2 ∧ x0 = 3 ∧ y0 = 2 then
      match c with
      | .a1b1 => point 3 3 x y | .a1b2 => point 3 2 x y | .a2b1 => zUp23 x y | .a2b2 => point 1 2 x y
    else if c0 = .a2b1 ∧ x0 = 0 ∧ y0 = 0 then
      match c with
      | .a1b1 => point 0 0 x y | .a1b2 => zUp1 x y | .a2b1 => point 0 0 x y | .a2b2 => point 0 1 x y
    else if c0 = .a2b1 ∧ x0 = 1 ∧ y0 = 0 then
      match c with
      | .a1b1 => point 0 0 x y | .a1b2 => zUp12 x y | .a2b1 => point 1 0 x y | .a2b2 => point 1 2 x y
    else if c0 = .a2b1 ∧ x0 = 1 ∧ y0 = 1 then
      match c with
      | .a1b1 => point 1 1 x y | .a1b2 => zUp2 x y | .a2b1 => point 1 1 x y | .a2b2 => point 1 2 x y
    else if c0 = .a2b1 ∧ x0 = 2 ∧ y0 = 1 then
      match c with
      | .a1b1 => point 1 1 x y | .a1b2 => zUp23 x y | .a2b1 => point 2 1 x y | .a2b2 => point 2 3 x y
    else if c0 = .a2b1 ∧ x0 = 2 ∧ y0 = 2 then
      match c with
      | .a1b1 => point 2 2 x y | .a1b2 => zUp3 x y | .a2b1 => point 2 2 x y | .a2b2 => point 2 3 x y
    else if (c0 = .a2b1 ∧ x0 = 3 ∧ y0 = 2) ∨ (c0 = .a2b2 ∧ x0 = 3 ∧ y0 = 0) then
      match c with
      | .a1b1 => point 2 2 x y | .a1b2 => zUp01 x y | .a2b1 => point 3 2 x y | .a2b2 => point 3 0 x y
    else if c0 = .a2b1 ∧ x0 = 3 ∧ y0 = 3 then
      match c with
      | .a1b1 => point 3 3 x y | .a1b2 => zDown01 x y | .a2b1 => point 3 3 x y | .a2b2 => point 3 0 x y
    else 0

def inSupportBool (w : BellModel 4) : Bool :=
  allCtxFin4 fun c x y => if caruTable1 c x y then true else decide (w c x y = 0)

def isUnitAtBool (w : BellModel 4) (c0 : BellCtx) (x0 y0 : Fin 4) : Bool :=
  allFin4 fun x => allFin4 fun y =>
    decide (w c0 x y = if x = x0 ∧ y = y0 then 1 else 0)

def isDelta0ZeroBool (w : BellModel 4) : Bool :=
  allFin4 fun v =>
    decide (delta0 w .edgeA1 v = 0) &&
    decide (delta0 w .edgeA2 v = 0) &&
    decide (delta0 w .edgeB1 v = 0) &&
    decide (delta0 w .edgeB2 v = 0)

def isDelta0Mod2ZeroBool (w : BellModel 4) : Bool :=
  allFin4 fun v =>
    decide (delta0Mod2 w .edgeA1 v = 0) &&
    decide (delta0Mod2 w .edgeA2 v = 0) &&
    decide (delta0Mod2 w .edgeB1 v = 0) &&
    decide (delta0Mod2 w .edgeB2 v = 0)

def caruWitnessCheck (c0 : BellCtx) (x0 y0 : Fin 4) : Bool :=
  if caruTable1 c0 x0 y0 then
    let w := caruWitnessZ c0 x0 y0
    inSupportBool w && isUnitAtBool w c0 x0 y0 && isDelta0ZeroBool w && isDelta0Mod2ZeroBool w
  else true

theorem caru_all_22_sections_check :
    allCtxFin4 caruWitnessCheck = true := by
  decide

def SupportedOn {k : Nat} (S : SupportTable k) (w : BellModel k) : Prop :=
  ∀ c x y, S c x y = false → w c x y = 0

def AnchoredAt {k : Nat} (w : BellModel k) (c0 : BellCtx) (x0 y0 : Fin k) : Prop :=
  ∀ x y, w c0 x y = if x = x0 ∧ y = y0 then 1 else 0

theorem caru10_all_22_sections_extend_in_FZ_and_FZ2 :
    ∀ c0 : BellCtx, ∀ x0 y0 : Fin 4, caruTable1 c0 x0 y0 = true →
      ∃ w : BellModel 4,
        SupportedOn caruTable1 w ∧
        AnchoredAt w c0 x0 y0 ∧
        NoSignalling w ∧
        NoSignallingMod2 w := by
  intro c0 x0 y0 hcell
  refine ⟨caruWitnessZ c0 x0 y0, ?_, ?_, ?_, ?_⟩
  · have hchk : caruWitnessCheck c0 x0 y0 = true :=
      (allCtxFin4_eq_true_iff caruWitnessCheck).mp caru_all_22_sections_check c0 x0 y0
    unfold caruWitnessCheck at hchk
    simp only [hcell, ↓reduceIte, Bool.and_eq_true] at hchk
    have hsupp := (allCtxFin4_eq_true_iff _).mp hchk.1.1.1
    intro c x y hfalse
    have hxy := hsupp c x y
    simp only [hfalse] at hxy
    exact of_decide_eq_true hxy
  · have hchk : caruWitnessCheck c0 x0 y0 = true :=
      (allCtxFin4_eq_true_iff caruWitnessCheck).mp caru_all_22_sections_check c0 x0 y0
    unfold caruWitnessCheck at hchk
    simp only [hcell, ↓reduceIte, Bool.and_eq_true] at hchk
    have hunit := (allFin4_eq_true_iff _).mp hchk.1.1.2
    intro x y
    exact of_decide_eq_true ((allFin4_eq_true_iff _).mp (hunit x) y)
  · have hchk : caruWitnessCheck c0 x0 y0 = true :=
      (allCtxFin4_eq_true_iff caruWitnessCheck).mp caru_all_22_sections_check c0 x0 y0
    unfold caruWitnessCheck at hchk
    simp only [hcell, ↓reduceIte, Bool.and_eq_true] at hchk
    have hd0 := (allFin4_eq_true_iff _).mp hchk.1.2
    rw [← delta0_eq_zero_iff_noSignalling]
    intro edge v
    have hv := hd0 v
    simp only [Bool.and_eq_true] at hv
    cases edge with
    | edgeA1 => exact of_decide_eq_true hv.1.1.1
    | edgeA2 => exact of_decide_eq_true hv.1.1.2
    | edgeB1 => exact of_decide_eq_true hv.1.2
    | edgeB2 => exact of_decide_eq_true hv.2
  · have hchk : caruWitnessCheck c0 x0 y0 = true :=
      (allCtxFin4_eq_true_iff caruWitnessCheck).mp caru_all_22_sections_check c0 x0 y0
    unfold caruWitnessCheck at hchk
    simp only [hcell, ↓reduceIte, Bool.and_eq_true] at hchk
    have hm2 := (allFin4_eq_true_iff _).mp hchk.2
    intro edge v
    have hv := hm2 v
    simp only [Bool.and_eq_true] at hv
    cases edge with
    | edgeA1 => exact of_decide_eq_true hv.1.1.1
    | edgeA2 => exact of_decide_eq_true hv.1.1.2
    | edgeB1 => exact of_decide_eq_true hv.1.2
    | edgeB2 => exact of_decide_eq_true hv.2

theorem naive_cohomological_completeness_refuted :
    ¬ (∀ (e : NatBellModel 4),
        NoSignalling (natToIntModel e) →
        (∀ c0 x0 y0, 0 < e c0 x0 y0 →
          ∃ w : BellModel 4,
            SupportedOn (fun c x y => decide (0 < e c x y)) w ∧
            AnchoredAt w c0 x0 y0 ∧
            NoSignalling w ∧
            NoSignallingMod2 w) →
        ∃ g : GlobalAssign 4, InGlobalSupport e g) := by
  intro hclaim
  obtain ⟨g, hg⟩ := hclaim caru10 caru10_noSignalling (by
    intro c0 x0 y0 hpos
    have hcell : caruTable1 c0 x0 y0 = true := (caru10_pos_iff_table1 c0 x0 y0).mp hpos
    obtain ⟨w, hsupp, hunit, hns, hm2⟩ := caru10_all_22_sections_extend_in_FZ_and_FZ2 c0 x0 y0 hcell
    refine ⟨w, ?_, hunit, hns, hm2⟩
    intro c x y hfalse
    apply hsupp c x y
    by_cases ht : caruTable1 c x y = true
    · have hp := (caru10_pos_iff_table1 c x y).mpr ht
      have hd : decide (0 < caru10 c x y) = true := decide_eq_true hp
      dsimp at hfalse
      rw [hd] at hfalse
      cases hfalse
    · exact Bool.eq_false_iff.mpr ht)
  exact caru10_strongly_contextual g hg

end Experiment.ObserverPresheafPilot

#print axioms Experiment.ObserverPresheafPilot.delta0_eq_zero_iff_noSignalling
#print axioms Experiment.ObserverPresheafPilot.delta1Triple_comp_delta0Triple_eq_zero
#print axioms Experiment.ObserverPresheafPilot.coboundary_shift_diff_eq
#print axioms Experiment.ObserverPresheafPilot.bellNC2_delta0_zero
#print axioms Experiment.ObserverPresheafPilot.prBox2_delta0_zero
#print axioms Experiment.ObserverPresheafPilot.zero_cocycle_blind_on_bell2
#print axioms Experiment.ObserverPresheafPilot.exists_bad_ctx_of_not_inGlobalSupport
#print axioms Experiment.ObserverPresheafPilot.strongContextuality_iff_no_positive_subdist
#print axioms Experiment.ObserverPresheafPilot.no_positive_joint_meas_of_strongContextuality
#print axioms Experiment.ObserverPresheafPilot.maximal_family_unique_global_extension
#print axioms Experiment.ObserverPresheafPilot.arc_cover_nge_witness_counts
#print axioms Experiment.ObserverPresheafPilot.caru10_pos_iff_table1
#print axioms Experiment.ObserverPresheafPilot.caru10_mass_ten
#print axioms Experiment.ObserverPresheafPilot.caru10_noSignalling
#print axioms Experiment.ObserverPresheafPilot.caru10_strongly_contextual
#print axioms Experiment.ObserverPresheafPilot.caru10_every_feasible_meas_mass_zero
#print axioms Experiment.ObserverPresheafPilot.caru_section4_literal_subscript_refuted
#print axioms Experiment.ObserverPresheafPilot.caru_all_22_sections_check
#print axioms Experiment.ObserverPresheafPilot.caru10_all_22_sections_extend_in_FZ_and_FZ2
#print axioms Experiment.ObserverPresheafPilot.naive_cohomological_completeness_refuted
