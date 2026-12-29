import WitnessedDifference.QuadraticPathSum
import WitnessedDifference.GraphTallyCohomology

/-!
# QuadraticPathHolonomy: Multiplicative walk-phase transport, degree-1 H1Class interference holonomy, and time-sliced quadratic middle sums (DER-14602)

Layer: formal distinction and algebraic bridge between turn-periodic phase sums and integer graph
cohomology. Nothing here stakes any generic sign-problem statement, any continuum path integral, or
any numerical or physical value of a turn unit.

Context (`B-PHYS`, Stage 6 Problem 3):
1. **Walk-phase transport and Stage 5 `H1Class` holonomy:**
   - `walkPhase C z turnLen G γ := iph C z turnLen (Walk.tally γ)` maps formal graph walks to
     elements of any `PhaseCarrier A`.
   - When `0 < turnLen` and `C.pow z turnLen = C.one`, `walkPhase_append` is a monoid homomorphism
     on walk concatenation, `walkPhase_exact_indep` shows zero `H1Class` (`classOf G G.w = zeroClass G`)
     makes `walkPhase` depend solely on endpoints `(u, v)`, and `relative_phase_eq_loop_tally`
     expresses the relative phase between `γ1, γ2 : Walk G u v` via the closed-loop tally
     `Walk.tally (Walk.append γ1 (Walk.reverse γ2))`.
2. **Explicit 2-step quadratic diamond step graph (`quadDiamondGraph a`):**
   - `4` places `(t = 0, x = 0)`, `(t = 1, x = 0)`, `(t = 1, x = 1)`, `(t = 2, x = 0)` and `4`
     directed links (`0, 0` along `x = 0` vs `a, a` through `x = 1`), equipped with constructive
     `SpanningForestData (quadDiamondGraph a) 1 1` (`n = 4, m = 4, c = 1, k = 1`);
   - Its Stage 5 `H1Class` chord coordinate equals `2 * a` (`quadDiamond_h1_coord`), certifying
     `quadDiamond_h1_nonzero` whenever `a ≠ 0` and `quadDiamond_exact_iff_a_zero`.
3. **Time-sliced `m`-branch middle-sum bridge to `QuadraticPathSum`:**
   - `quadMiddleGraph m a x0 x2` (`m + 2` places, `2 * m` links) encodes all `m` two-step branches
     `(t = 0, x0) → (t = 1, x) → (t = 2, x2)` (`x < m`), and summing `walkPhase` across those `m`
     walks reproduces `QuadraticPathSum.quadratic_middle_sum_general` (and its odd-turn and
     2-unit specializations).

Terms used: `S0_lean_core_host`, `path_amplitude_carrier`.
-/

set_option autoImplicit false

namespace WitnessedDifference.QuadraticPathHolonomy

open OmegaCodex.Reasoning
open WitnessedDifference.PathAction
open WitnessedDifference.PathSum
open WitnessedDifference.QuadraticPathSum
open WitnessedDifference.GraphTallyCohomology
open WitnessedDifference.FamilyClosureNaturality (Bij)

universe g

/-! ## 1. Multiplicative walk-phase transport and closed-loop holonomy -/

/-- Multiplicative phase transport along a formal walk `γ : Walk G u v`, reading `Walk.tally γ`
modulo `turnLen` in `PhaseCarrier A`. -/
def walkPhase {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (G : WalkHolonomy.Graph V E) {u v : Fin V} (γ : WalkHolonomy.Walk G u v) : A :=
  iph C z turnLen (WalkHolonomy.Walk.tally γ)

theorem walkPhase_nil {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (G : WalkHolonomy.Graph V E) (u : Fin V) :
    walkPhase C z turnLen G (WalkHolonomy.Walk.nil u) = C.one := by
  unfold walkPhase WalkHolonomy.Walk.tally iph
  have hz : ((0 : Int) % (turnLen : Int)).toNat = 0 := by simp
  rw [hz]
  rfl

/-- Walk concatenation maps to carrier multiplication when `0 < turnLen` and `pow z turnLen = one`. -/
theorem walkPhase_append {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (pos : 0 < turnLen) (turn : C.pow z turnLen = C.one)
    (G : WalkHolonomy.Graph V E) {u v x : Fin V}
    (γ1 : WalkHolonomy.Walk G u v) (γ2 : WalkHolonomy.Walk G v x) :
    walkPhase C z turnLen G (WalkHolonomy.Walk.append γ1 γ2) =
      C.mul (walkPhase C z turnLen G γ1) (walkPhase C z turnLen G γ2) := by
  unfold walkPhase
  rw [WalkHolonomy.Walk.tally_append, iph_add C z turnLen pos turn]

/-- When `[G.w] = 0` in `H1Class G`, `walkPhase` depends solely on the endpoints `u, v`. -/
theorem walkPhase_exact_indep {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (G : WalkHolonomy.Graph V E) (hcls : classOf G G.w = zeroClass G)
    {u v : Fin V} (γ1 γ2 : WalkHolonomy.Walk G u v) :
    walkPhase C z turnLen G γ1 = walkPhase C z turnLen G γ2 := by
  obtain ⟨φ, hφ⟩ := (exact_iff_class_zero G).mpr hcls
  unfold walkPhase
  rw [WalkHolonomy.exact_tally G φ hφ γ1, WalkHolonomy.exact_tally G φ hφ γ2]

/-- Relative walk phase equals the closed-loop holonomy phase of `append γ1 (reverse γ2)`. -/
theorem relative_phase_eq_loop_tally {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A)
    (turnLen : Nat) (pos : 0 < turnLen) (turn : C.pow z turnLen = C.one)
    (G : WalkHolonomy.Graph V E) {u v : Fin V}
    (γ1 γ2 : WalkHolonomy.Walk G u v) :
    walkPhase C z turnLen G γ1 =
      C.mul
        (iph C z turnLen
          (WalkHolonomy.Walk.tally (WalkHolonomy.Walk.append γ1 (WalkHolonomy.Walk.reverse γ2))))
        (walkPhase C z turnLen G γ2) := by
  unfold walkPhase
  rw [← iph_add C z turnLen pos turn, WalkHolonomy.Walk.tally_append, WalkHolonomy.Walk.tally_reverse]
  have hid : WalkHolonomy.Walk.tally γ1 + -WalkHolonomy.Walk.tally γ2 + WalkHolonomy.Walk.tally γ2 =
      WalkHolonomy.Walk.tally γ1 := by omega
  rw [hid]

/-- Cohomologous 1-cochains on `G` assign identical phases to every closed loop `γ : Walk G u u`. -/
theorem loop_phase_cohomologous_eq {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A)
    (turnLen : Nat) (G : WalkHolonomy.Graph V E) (w1 w2 : Cochain1 E)
    (hcoh : Cohomologous G w1 w2) {u : Fin V} (γ : WalkHolonomy.Walk G u u) :
    iph C z turnLen (tallyWith w1 γ) = iph C z turnLen (tallyWith w2 γ) := by
  obtain ⟨φ, hφ⟩ := hcoh
  have hdiff : subCochain1 w1 w2 = coboundary0 G φ := funext hφ
  have hsub := tallyWith_sub w1 w2 γ
  rw [hdiff, tallyWith_coboundary0] at hsub
  have heq : tallyWith w1 γ = tallyWith w2 γ := by omega
  rw [heq]

/-! ## 2. Explicit 2-step quadratic diamond step graph `quadDiamondGraph` (`n = 4, m = 4`) -/

/-- Two-step quadratic diamond graph on `4` places:
`0 = (t=0, x=0)`, `1 = (t=1, x=0)`, `2 = (t=1, x=1)`, `3 = (t=2, x=0)`;
links `0 : 0 → 1` (`0`), `1 : 1 → 3` (`0`), `2 : 0 → 2` (`a`), `3 : 2 → 3` (`a`). -/
def quadDiamondGraph (a : Int) : WalkHolonomy.Graph 4 4 where
  src
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 2
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  tgt
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 3
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  w
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => a
    | ⟨3, _⟩ => a
    | ⟨q + 4, hlt⟩ => False.elim (by omega)

theorem quadDiamond_compCount (a : Int) : compCount (quadDiamondGraph a) = 1 := rfl

/-- Constructive spanning tree of `quadDiamondGraph a` (`n = 4, m = 4, c = 1, k = 1`):
forest links `0, 1, 2` and single chord link `3` (`2 → 3`). -/
def quadDiamondForest (a : Int) : SpanningForestData (quadDiamondGraph a) 1 1 where
  comp_eq := (quadDiamond_compCount a).symm
  rank_eq := rfl
  rootOf := fun _ => 0
  sameRoot := fun _ => rfl
  treeRoute
    | ⟨0, _⟩ => WalkHolonomy.Walk.nil (G := quadDiamondGraph a) 0
    | ⟨1, _⟩ => WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 0 (WalkHolonomy.Walk.nil 1)
    | ⟨2, _⟩ => WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 2 (WalkHolonomy.Walk.nil 2)
    | ⟨3, _⟩ =>
        WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 0
          (WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 1 (WalkHolonomy.Walk.nil 3))
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  chordLink := fun _ => 3
  chordLookup := fun e => if e.val = 3 then some ⟨0, Nat.zero_lt_one⟩ else none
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
    | ⟨1, _⟩ => Or.inl rfl
    | ⟨2, _⟩ => Or.inl rfl
    | ⟨3, _⟩ => False.elim (by simp only [↓reduceIte] at hnone; nomatch hnone)
    | ⟨q + 4, hlt⟩ => False.elim (by omega)

def quadDiamond_h1_bij (a : Int) : Bij (H1Class (quadDiamondGraph a)) (Fin 1 → Int) :=
  h1_chord_basis_bij (quadDiamondForest a)

/-- Direct (`x = 0`) and displaced (`x = 1`) two-step paths across `quadDiamondGraph a`. -/
def quadDiamondLowerWalk (a : Int) : WalkHolonomy.Walk (quadDiamondGraph a) 0 3 :=
  WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 0
    (WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 1 (WalkHolonomy.Walk.nil 3))

def quadDiamondUpperWalk (a : Int) : WalkHolonomy.Walk (quadDiamondGraph a) 0 3 :=
  WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 2
    (WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 3 (WalkHolonomy.Walk.nil 3))

/-- The Stage 5 `H1Class` chord coordinate of `quadDiamondGraph a` equals `2 * a`, matching the
relative tally `tally upperWalk - tally lowerWalk`. -/
theorem quadDiamond_h1_coord (a : Int) :
    chordTallies (quadDiamondForest a)
      (classOf (quadDiamondGraph a) (quadDiamondGraph a).w) ⟨0, Nat.zero_lt_one⟩ = 2 * a ∧
    WalkHolonomy.Walk.tally
      (WalkHolonomy.Walk.append (quadDiamondUpperWalk a)
        (WalkHolonomy.Walk.reverse (quadDiamondLowerWalk a))) = 2 * a := by
  refine ⟨?_, ?_⟩
  · change tallyWith (quadDiamondGraph a).w
      (basisCycle (quadDiamondForest a) ⟨0, Nat.zero_lt_one⟩) = 2 * a
    rw [tallyWith_basisCycle]
    dsimp [quadDiamondForest, quadDiamondGraph, tallyWith]
    omega
  · rw [WalkHolonomy.Walk.tally_append, WalkHolonomy.Walk.tally_reverse]
    dsimp [quadDiamondUpperWalk, quadDiamondLowerWalk, quadDiamondGraph, WalkHolonomy.Walk.tally]
    omega

/-- Whenever `a ≠ 0`, `quadDiamondGraph a` carries a nonzero Stage 5 cohomology class in `H1Class`. -/
theorem quadDiamond_h1_nonzero (a : Int) (ha : a ≠ 0) :
    classOf (quadDiamondGraph a) (quadDiamondGraph a).w ≠ zeroClass (quadDiamondGraph a) := by
  intro heq
  have h := congrArg (fun cls => chordTallies (quadDiamondForest a) cls ⟨0, Nat.zero_lt_one⟩) heq
  rw [(quadDiamond_h1_coord a).1, chordTallies_zeroClass] at h
  omega

/-- Exactness characterization on `quadDiamondGraph a`: `[w] = 0` iff `a = 0`. -/
theorem quadDiamond_exact_iff_a_zero (a : Int) :
    classOf (quadDiamondGraph a) (quadDiamondGraph a).w = zeroClass (quadDiamondGraph a) ↔
      a = 0 := by
  constructor
  · intro heq
    have h := congrArg (fun cls => chordTallies (quadDiamondForest a) cls ⟨0, Nat.zero_lt_one⟩) heq
    rw [(quadDiamond_h1_coord a).1, chordTallies_zeroClass] at h
    omega
  · intro ha0
    subst ha0
    let hbij := quadDiamond_h1_bij 0
    have hcoords :
        hbij.fwd (classOf (quadDiamondGraph 0) (quadDiamondGraph 0).w) =
        hbij.fwd (zeroClass (quadDiamondGraph 0)) := by
      funext idx
      have hidx : idx = ⟨0, Nat.zero_lt_one⟩ := by
        cases idx with
        | mk v hv =>
            cases v with
            | zero => rfl
            | succ q => exact False.elim (by omega)
      rw [hidx]
      change chordTallies (quadDiamondForest 0)
          (classOf (quadDiamondGraph 0) (quadDiamondGraph 0).w) ⟨0, Nat.zero_lt_one⟩ =
        chordTallies (quadDiamondForest 0) (zeroClass (quadDiamondGraph 0)) ⟨0, Nat.zero_lt_one⟩
      rw [(quadDiamond_h1_coord 0).1, chordTallies_zeroClass]
      omega
    exact (hbij.bwd_fwd _).symm.trans
      ((congrArg hbij.bwd hcoords).trans (hbij.bwd_fwd _))

/-! ## 3. Time-sliced `m`-branch middle step graph bridged to `QuadraticPathSum` -/

/-- Start place `(t = 0, x0)` in `quadMiddleGraph m a x0 x2`. -/
def midStartPlace (m : Nat) : Fin (m + 2) := ⟨0, by omega⟩

/-- End place `(t = 2, x2)` in `quadMiddleGraph m a x0 x2`. -/
def midEndPlace (m : Nat) : Fin (m + 2) := ⟨1, by omega⟩

/-- Middle-slice place `(t = 1, x)` (`x < m`) in `quadMiddleGraph m a x0 x2`. -/
def midSlicePlace {m : Nat} (x : Nat) (hx : x < m) : Fin (m + 2) := ⟨x + 2, by omega⟩

/-- Time-sliced 2-step quadratic step graph with `m` middle configurations:
links `0 .. m-1` step `start → mid x` with cost `a * (x - x0)^2`;
links `m .. 2m-1` step `mid x → end` with cost `a * (x2 - x)^2`. -/
def quadMiddleGraph (m : Nat) (a x0 x2 : Int) : WalkHolonomy.Graph (m + 2) (2 * m) where
  src := fun e =>
    if h : e.val < m then midStartPlace m
    else midSlicePlace (e.val - m) (by have := e.isLt; omega)
  tgt := fun e =>
    if h : e.val < m then midSlicePlace e.val h
    else midEndPlace m
  w := fun e =>
    if e.val < m then
      a * (((e.val : Int) - x0) * ((e.val : Int) - x0))
    else
      let x : Nat := e.val - m
      a * ((x2 - (x : Int)) * (x2 - (x : Int)))

/-- Two-step formal walk through middle configuration `x < m` on `quadMiddleGraph m a x0 x2`. -/
def midBranchWalk (m : Nat) (a x0 x2 : Int) (x : Nat) (hx : x < m) :
    WalkHolonomy.Walk (quadMiddleGraph m a x0 x2) (midStartPlace m) (midEndPlace m) :=
  let e1 : Fin (2 * m) := ⟨x, by omega⟩
  let e2 : Fin (2 * m) := ⟨x + m, by omega⟩
  have hsrc1 : (quadMiddleGraph m a x0 x2).src e1 = midStartPlace m := by
    dsimp [quadMiddleGraph, e1]; rw [dif_pos hx]
  have htgt1 : (quadMiddleGraph m a x0 x2).tgt e1 = midSlicePlace x hx := by
    dsimp [quadMiddleGraph, e1]; rw [dif_pos hx]
  have hsrc2 : (quadMiddleGraph m a x0 x2).src e2 = midSlicePlace x hx := by
    dsimp [quadMiddleGraph, e2, midSlicePlace]
    have hnot : ¬ (x + m < m) := by omega
    rw [dif_neg hnot]
    apply Fin.ext
    dsimp
    omega
  have htgt2 : (quadMiddleGraph m a x0 x2).tgt e2 = midEndPlace m := by
    dsimp [quadMiddleGraph, e2]
    have hnot : ¬ (x + m < m) := by omega
    rw [dif_neg hnot]
  hsrc1 ▸ WalkHolonomy.Walk.fwd e1
    (htgt1.symm ▸ hsrc2 ▸ WalkHolonomy.Walk.fwd e2
      (htgt2.symm ▸ WalkHolonomy.Walk.nil (midEndPlace m)))

private theorem tally_eq_rec_left {n k : Nat} {G : WalkHolonomy.Graph n k}
    {u1 u2 v : Fin n} (h : u1 = u2) (p : WalkHolonomy.Walk G u1 v) :
    WalkHolonomy.Walk.tally (h ▸ p) = WalkHolonomy.Walk.tally p := by
  cases h
  rfl

/-- `midBranchWalk` has tally equal to the two-step quadratic action `a * ((x - x0)^2 + (x2 - x)^2)`. -/
theorem midBranchWalk_tally (m : Nat) (a x0 x2 : Int) (x : Nat) (hx : x < m) :
    WalkHolonomy.Walk.tally (midBranchWalk m a x0 x2 x hx) =
      a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))) := by
  unfold midBranchWalk
  dsimp only
  rw [tally_eq_rec_left]
  simp only [WalkHolonomy.Walk.tally]
  rw [tally_eq_rec_left, tally_eq_rec_left]
  simp only [WalkHolonomy.Walk.tally]
  rw [tally_eq_rec_left]
  simp only [WalkHolonomy.Walk.tally]
  have hw1 : (quadMiddleGraph m a x0 x2).w ⟨x, by omega⟩ =
      a * (((x : Int) - x0) * ((x : Int) - x0)) := by
    dsimp [quadMiddleGraph]
    rw [if_pos hx]
  have hw2 : (quadMiddleGraph m a x0 x2).w ⟨x + m, by omega⟩ =
      a * ((x2 - (x : Int)) * (x2 - (x : Int))) := by
    dsimp [quadMiddleGraph]
    have hnot : ¬ (x + m < m) := by omega
    rw [if_neg hnot]
    have hsub : x + m - m = x := by omega
    rw [hsub]
  rw [hw1, hw2, Int.mul_add]
  omega

/-- Summing `walkPhase` across the `m` branches of `quadMiddleGraph m a x0 x2` equals the factored
quadratic middle sum of `QuadraticPathSum.quadratic_middle_sum_general`. -/
theorem quadMiddleGraph_sum_eq_quadratic_middle_sum_general {A : Type g}
    (C : AmpCarrier A) (z : A) (m : Nat) (pos : 0 < m)
    (turn : C.pow z m = C.one) (a x0 x2 v t : Int)
    (hv : a * ((v + v - 1) + (v + v - 1)) = (m : Int) * t) :
    sum C (List.range m) (fun x =>
      if hx : x < m then
        walkPhase C.toPhaseCarrier z m (quadMiddleGraph m a x0 x2)
          (midBranchWalk m a x0 x2 x hx)
      else C.zero) =
    C.mul (iph C.toPhaseCarrier z m
        (a * ((v * v + v * v - (v + v) + 1) * ((x2 - x0) * (x2 - x0)))))
      (sum C (List.range m) (fun y =>
        iph C.toPhaseCarrier z m (a * ((y : Int) * (y : Int) + (y : Int) * (y : Int))))) := by
  have hcongr :
      sum C (List.range m) (fun x =>
        if hx : x < m then
          walkPhase C.toPhaseCarrier z m (quadMiddleGraph m a x0 x2)
            (midBranchWalk m a x0 x2 x hx)
        else C.zero) =
      sum C (List.range m) (fun x =>
        iph C.toPhaseCarrier z m
          (a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) := by
    apply sum_congr_mem
    intro x hmem
    have hx : x < m := List.mem_range.mp hmem
    rw [dif_pos hx]
    unfold walkPhase
    rw [midBranchWalk_tally]
  rw [hcongr]
  exact quadratic_middle_sum_general C z m pos turn a x0 x2 v t hv

end WitnessedDifference.QuadraticPathHolonomy
