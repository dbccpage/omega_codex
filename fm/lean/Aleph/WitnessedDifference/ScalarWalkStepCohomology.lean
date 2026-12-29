import WitnessedDifference.ScalarWalkNoMixing
import WitnessedDifference.GraphTallyCohomology

/-!
# ScalarWalkStepCohomology: Scalar vs two-component walk step-graph cohomology (DER-14702)

Layer: formal step-graph cycle-rank obstruction and two-component Gaussian-rational walk
construction. Nothing here stakes physical relativistic spinor dynamics, Dirac continuum limits, or
empirical probabilities.

Context (`B-PHYS`, Stage 7 Problem 3, retiring `OWE-10601` `declared_scalar_walk_terms` as
`NEEDED DER-14702`):
1. **Single-branch step graph of any 1-component norm-preserving walk (`b1 = 0`):**
   - By `ScalarWalkNoMixing.no_mixing` (`DER-12602`), every 1-component translation-invariant
     nearest-neighbour walk on `Z/p` (`p ≥ 5`) keeping point-mass norm reduces to a single unit-norm
     tap (`scalar_unitary_walk_single_branch`).
   - For any `p ≥ 1`, horizon `T : Nat`, and spatial shift `d : Int`, the active `T`-step shift
     graph `detShiftGraph p hp T d : Graph ((T + 1) * p) (T * p)` decomposes into `c = p` isolated
     spatial trajectories (`detShiftGraph_compCount`), admitting a constructive `SpanningForestData`
     with `k = 0` chords (`detShiftForest`), a bijection `H1Class ↔ (Fin 0 → Int)` (`detShift_h1_bij`),
     and vanishing cohomology class `[w] = zeroClass` for EVERY link tally `w`
     (`detShiftGraph_all_h1_zero`, `detShiftGraph_every_tally_exact`).
2. **Unitary two-component coined/spinor walk with diamond interference loops (`b1 = 1`):**
   - Over `TwoCompState := Int → G × G` (`G = GaussianRat`), `spinorWalk` combines the exact
     rational Pythagorean coin `[[3/5, 4/5], [-4/5, 3/5]]` with opposite spatial shifts
     `(x - 1, x + 1)`.
   - `spinorWalk` preserves `p`-periodicity (`spinorWalk_periodic`), satisfies two-sided operator
     unitarity `adjSpinorWalk (spinorWalk ψ) y = ψ y` and `spinorWalk (adjSpinorWalk φ) y = φ y`
     for EVERY state (`spinorWalk_left_unitary`, `spinorWalk_right_unitary`), preserves local coin
     norm (`pythCoin_preserves_norm`), and mixes a localized state at `x = 0` onto two distinct
     sites `x = 1` and `x = -1` on `Z/p` (`p ≥ 5`) (`spinorWalk_nontrivial_mixing`), recombining at
     `x = 0` at step `2` (`spinorWalk_two_step_recombines`).
   - Its 2-step active transition diamond `spinorDiamondGraph : Graph 4 4` has `c = 1` component,
     cycle rank `k = 1` (`spinorDiamondForest`), and admits a link tally with nonzero `H1Class`
     (`spinorDiamond_nonzero_h1`), pricing the 1-component `declared_scalar_walk_terms`
     architecture as `NEEDED DER-14702`.

Terms used: `S0_lean_core_host`, `declared_scalar_walk_terms` (`OWE-10601`).
-/

set_option autoImplicit false

namespace WitnessedDifference.ScalarWalkStepCohomology

open OmegaCodex.Reasoning.WalkHolonomy (Graph Walk Exact)
open WitnessedDifference.FamilyClosureNaturality (Bij)
open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ScalarWalkNoMixing
open WitnessedDifference.GraphTallyCohomology

/-! ## 1. Single-branch reduction of 1-component unitary walks (`DER-12602` bridge) -/

/-- By `ScalarWalkNoMixing.no_mixing` and `surviving_norm`, any 1-component nearest-neighbour walk
on `Z/p` (`p ≥ 5`) unitary on `delta p` acts on every state `f` as a single spatial shift
`x ↦ f (x - d)` (`d ∈ {-1, 0, 1}`) multiplied by one unit-norm Gaussian-rational scalar. -/
theorem scalar_unitary_walk_single_branch {a b c : G} {p : Int} (hp : 5 ≤ p)
    (hU : ∀ y, adjWalk a b c (walk a b c (delta p)) y = delta p y) :
    ∃ d : Int, (-1 ≤ d ∧ d ≤ 1) ∧ ∃ coeff : G, gnorm coeff = 1 ∧
      ∀ (f : Int → G) (x : Int), walk a b c f x = gmul coeff (f (x - d)) := by
  have hnorm := surviving_norm hp hU
  have hz0 : gnorm gzero = 0 := rfl
  rcases no_mixing hp hU with ⟨hb, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hb⟩
  · subst hb; subst hc
    refine ⟨1, ⟨by omega, by omega⟩, a, ?_, fun f x => ?_⟩
    · rw [hz0, Q.add_zero, Q.add_zero] at hnorm
      exact hnorm
    · simp only [walk]
      have hid : gmul gzero (f x) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      have hid2 : gmul gzero (f (x + 1)) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      rw [hid, hid2, gadd_gzero, gadd_gzero]
  · subst ha; subst hc
    refine ⟨0, ⟨by omega, by omega⟩, b, ?_, fun f x => ?_⟩
    · rw [hz0, Q.zero_add, Q.add_zero] at hnorm
      exact hnorm
    · simp only [walk]
      have hid1 : gmul gzero (f (x - 1)) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      have hid2 : gmul gzero (f (x + 1)) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      have hx0 : x - 0 = x := by omega
      rw [hid1, hid2, gzero_gadd, gadd_gzero, hx0]
  · subst ha; subst hb
    refine ⟨-1, ⟨by omega, by omega⟩, c, ?_, fun f x => ?_⟩
    · rw [hz0, Q.zero_add, Q.zero_add] at hnorm
      exact hnorm
    · simp only [walk]
      have hid1 : gmul gzero (f (x - 1)) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      have hid2 : gmul gzero (f x) = gzero := by
        apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring
      have hxm1 : x - -1 = x + 1 := by omega
      rw [hid1, hid2, gzero_gadd, gzero_gadd, hxm1]

/-! ## 2. Deterministic 1-branch shift graph `detShiftGraph` has `b1 = 0` and trivial `H1Class` -/

/-- Modular shift `x ↦ (x + step) mod p` on `Fin p` (`0 < p`). -/
def modShift (p : Nat) (hp : 0 < p) (x : Fin p) (step : Int) : Fin p :=
  have hp_int : (0 : Int) < (p : Int) := by omega
  have hnonneg : 0 ≤ ((x.val : Int) + step) % (p : Int) :=
    Int.emod_nonneg _ (by omega)
  have hlt : ((x.val : Int) + step) % (p : Int) < (p : Int) :=
    Int.emod_lt_of_pos _ hp_int
  ⟨(((x.val : Int) + step) % (p : Int)).toNat, by omega⟩

private theorem modShift_val_int (p : Nat) (hp : 0 < p) (x : Fin p) (step : Int) :
    (((modShift p hp x step).val : Nat) : Int) = ((x.val : Int) + step) % (p : Int) := by
  unfold modShift
  dsimp only
  have hnonneg : 0 ≤ ((x.val : Int) + step) % (p : Int) :=
    Int.emod_nonneg _ (by omega)
  exact Int.toNat_of_nonneg hnonneg

private theorem modShift_zero (p : Nat) (hp : 0 < p) (x : Fin p) :
    modShift p hp x 0 = x := by
  apply Fin.ext
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [modShift_val_int]
  have hxlt : (x.val : Int) < (p : Int) := by have := x.isLt; omega
  rw [Int.add_zero, Int.emod_eq_of_lt (by omega) hxlt]

private theorem modShift_add (p : Nat) (hp : 0 < p) (x : Fin p) (s1 s2 : Int) :
    modShift p hp (modShift p hp x s1) s2 = modShift p hp x (s1 + s2) := by
  apply Fin.ext
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [modShift_val_int, modShift_val_int, modShift_val_int]
  rw [Int.add_emod (((x.val : Int) + s1) % (p : Int)) s2 (p : Int), Int.emod_emod,
    ← Int.add_emod, Int.add_assoc]

/-- Trajectory position `(x0 + t * d) mod p` at time `t`. -/
def shiftPos (p : Nat) (hp : 0 < p) (x0 : Fin p) (t : Nat) (d : Int) : Fin p :=
  modShift p hp x0 ((t : Int) * d)

/-- Initial residue `(x - t * d) mod p` of site `x` at time `t`. -/
def initSiteAt (p : Nat) (hp : 0 < p) (x : Fin p) (t : Nat) (d : Int) : Fin p :=
  modShift p hp x (- ((t : Int) * d))

private theorem initSiteAt_shiftPos (p : Nat) (hp : 0 < p) (x0 : Fin p) (t : Nat) (d : Int) :
    initSiteAt p hp (shiftPos p hp x0 t d) t d = x0 := by
  unfold initSiteAt shiftPos
  rw [modShift_add]
  have hz : (t : Int) * d + -((t : Int) * d) = 0 := by omega
  rw [hz, modShift_zero]

private theorem shiftPos_initSiteAt (p : Nat) (hp : 0 < p) (x : Fin p) (t : Nat) (d : Int) :
    shiftPos p hp (initSiteAt p hp x t d) t d = x := by
  unfold initSiteAt shiftPos
  rw [modShift_add]
  have hz : -((t : Int) * d) + (t : Int) * d = 0 := by omega
  rw [hz, modShift_zero]

private theorem shiftPos_succ (p : Nat) (hp : 0 < p) (x0 : Fin p) (t : Nat) (d : Int) :
    modShift p hp (shiftPos p hp x0 t d) d = shiftPos p hp x0 (t + 1) d := by
  unfold shiftPos
  rw [modShift_add]
  have hid : (t : Int) * d + d = ((t + 1 : Nat) : Int) * d := by
    have hc : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
    rw [hc, Int.add_mul, Int.one_mul]
  rw [hid]

private theorem vert_lt {p T t : Nat} (ht : t ≤ T) (x : Fin p) :
    t * p + x.val < (T + 1) * p := by
  have h1 : t * p + x.val < t * p + p := Nat.add_lt_add_left x.isLt (t * p)
  have h2 : t * p + p = (t + 1) * p := by rw [Nat.succ_mul]
  have h3 : (t + 1) * p ≤ (T + 1) * p := Nat.mul_le_mul_right p (Nat.succ_le_succ ht)
  omega

private theorem link_lt {p T s : Nat} (hs : s < T) (x : Fin p) :
    s * p + x.val < T * p := by
  have h1 : s * p + x.val < s * p + p := Nat.add_lt_add_left x.isLt (s * p)
  have h2 : s * p + p = (s + 1) * p := by rw [Nat.succ_mul]
  have h3 : (s + 1) * p ≤ T * p := Nat.mul_le_mul_right p hs
  omega

private theorem div_lt_of_lt_mul {a k p : Nat} (_hp : 0 < p) (hlt : a < k * p) :
    a / p < k := by
  if hge : k ≤ a / p then
    have hmul : k * p ≤ (a / p) * p := Nat.mul_le_mul_right p hge
    have hdiv : (a / p) * p + a % p = a := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod a p
    omega
  else
    omega

/-- Time-sliced deterministic shift graph on `Fin p` over `T` steps: `(T + 1) * p` vertices and
`T * p` links carrying `(s, x) → (s + 1, (x + d) mod p)`. -/
def detShiftGraph (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) :
    Graph ((T + 1) * p) (T * p) where
  src e :=
    let s := e.val / p
    let x : Fin p := ⟨e.val % p, Nat.mod_lt e.val hp⟩
    have hs : s < T := div_lt_of_lt_mul hp e.isLt
    ⟨s * p + x.val, vert_lt (Nat.le_of_lt hs) x⟩
  tgt e :=
    let s := e.val / p
    let x : Fin p := ⟨e.val % p, Nat.mod_lt e.val hp⟩
    have hs : s < T := div_lt_of_lt_mul hp e.isLt
    ⟨(s + 1) * p + (modShift p hp x d).val, vert_lt hs (modShift p hp x d)⟩
  w := fun _ => 0

/-- Trajectory invariant `x0(v) : Fin p` assigning every vertex `v` its time-`0` ancestor. -/
def detRootFin (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (v : Fin ((T + 1) * p)) : Fin p :=
  initSiteAt p hp ⟨v.val % p, Nat.mod_lt v.val hp⟩ (v.val / p) d

/-- Time-`0` root vertex `0 * p + x0(v) < p` in `Fin ((T + 1) * p)`. -/
def detRootOf (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (v : Fin ((T + 1) * p)) : Fin ((T + 1) * p) :=
  let x0 := detRootFin p hp T d v
  ⟨x0.val, by
    have h0 : 0 * p + x0.val < (T + 1) * p := vert_lt (Nat.zero_le T) x0
    simpa using h0⟩

private theorem add_mul_div_right_local (t p r : Nat) (hp : 0 < p) (hr : r < p) :
    (t * p + r) / p = t := by
  have h1 : (r + t * p) / p = r / p + t := Nat.add_mul_div_right r t hp
  have hr0 : r / p = 0 := Nat.div_eq_of_lt hr
  rw [Nat.add_comm] at h1
  omega

private theorem add_mul_mod_right_local (t p r : Nat) (hr : r < p) :
    (t * p + r) % p = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hr

private theorem detRootFin_mk (p : Nat) (hp : 0 < p) (T t : Nat) (ht : t ≤ T)
    (d : Int) (x : Fin p) :
    detRootFin p hp T d ⟨t * p + x.val, vert_lt ht x⟩ = initSiteAt p hp x t d := by
  unfold detRootFin
  dsimp only
  have hdiv : (t * p + x.val) / p = t := add_mul_div_right_local t p x.val hp x.isLt
  have hmod : (⟨(t * p + x.val) % p, Nat.mod_lt _ hp⟩ : Fin p) = x := by
    apply Fin.ext
    exact add_mul_mod_right_local t p x.val x.isLt
  rw [hdiv, hmod]

theorem detRootOf_same_link (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (e : Fin (T * p)) :
    detRootOf p hp T d ((detShiftGraph p hp T d).src e) =
      detRootOf p hp T d ((detShiftGraph p hp T d).tgt e) := by
  let s := e.val / p
  let x : Fin p := ⟨e.val % p, Nat.mod_lt e.val hp⟩
  have hs : s < T := div_lt_of_lt_mul hp e.isLt
  unfold detRootOf
  apply Fin.ext
  dsimp only [detShiftGraph]
  rw [detRootFin_mk p hp T s (Nat.le_of_lt hs) d x,
      detRootFin_mk p hp T (s + 1) hs d (modShift p hp x d)]
  have hx : x = shiftPos p hp (initSiteAt p hp x s d) s d :=
    (shiftPos_initSiteAt p hp x s d).symm
  have hstep : modShift p hp x d = shiftPos p hp (initSiteAt p hp x s d) (s + 1) d := by
    conv => lhs; rw [hx]
    exact shiftPos_succ p hp (initSiteAt p hp x s d) s d
  rw [hstep, initSiteAt_shiftPos]

theorem detRootOf_walk_invariant (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    {u v : Fin ((T + 1) * p)} (wlk : Walk (detShiftGraph p hp T d) u v) :
    detRootOf p hp T d u = detRootOf p hp T d v := by
  induction wlk with
  | nil _ => rfl
  | fwd e _ ih => exact (detRootOf_same_link p hp T d e).trans ih
  | bwd e _ ih => exact (detRootOf_same_link p hp T d e).symm.trans ih

/-- Single step of `trajWalk` from slice `t` to slice `t + 1` (`t < T`). -/
def trajStepWalk (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) (x0 : Fin p)
    (t : Nat) (ht : t < T) :
    Walk (detShiftGraph p hp T d)
      ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt (Nat.le_of_lt ht) (shiftPos p hp x0 t d)⟩
      ⟨(t + 1) * p + (shiftPos p hp x0 (t + 1) d).val,
        vert_lt ht (shiftPos p hp x0 (t + 1) d)⟩ :=
  let xt := shiftPos p hp x0 t d
  let e : Fin (T * p) := ⟨t * p + xt.val, link_lt ht xt⟩
  have hsrc : (detShiftGraph p hp T d).src e =
      ⟨t * p + xt.val, vert_lt (Nat.le_of_lt ht) xt⟩ := by
    apply Fin.ext
    dsimp only [detShiftGraph, e]
    have hdiv : (t * p + xt.val) / p = t := add_mul_div_right_local t p xt.val hp xt.isLt
    have hmod : (t * p + xt.val) % p = xt.val := add_mul_mod_right_local t p xt.val xt.isLt
    rw [hdiv, hmod]
  have htgt : (detShiftGraph p hp T d).tgt e =
      ⟨(t + 1) * p + (shiftPos p hp x0 (t + 1) d).val,
        vert_lt ht (shiftPos p hp x0 (t + 1) d)⟩ := by
    apply Fin.ext
    dsimp only [detShiftGraph, e]
    have hdiv : (t * p + xt.val) / p = t := add_mul_div_right_local t p xt.val hp xt.isLt
    have hmod : (⟨(t * p + xt.val) % p, Nat.mod_lt _ hp⟩ : Fin p) = xt := by
      apply Fin.ext
      exact add_mul_mod_right_local t p xt.val xt.isLt
    rw [hdiv, hmod, shiftPos_succ p hp x0 t d]
  hsrc ▸ (htgt ▸ Walk.fwd (G := detShiftGraph p hp T d) e (Walk.nil _))

/-- Constructive trajectory walk from `(0, x0)` to `(t, shiftPos x0 t d)` in `detShiftGraph`. -/
def trajWalk (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) (x0 : Fin p) :
    (t : Nat) → (ht : t ≤ T) →
      Walk (detShiftGraph p hp T d)
        ⟨x0.val, by have h0 := vert_lt (T := T) (Nat.zero_le T) x0; simpa using h0⟩
        ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩
  | 0, ht => by
      have hz : shiftPos p hp x0 0 d = x0 := by
        unfold shiftPos
        simpa using modShift_zero p hp x0
      have hv : (⟨0 * p + (shiftPos p hp x0 0 d).val, vert_lt ht (shiftPos p hp x0 0 d)⟩ :
          Fin ((T + 1) * p)) =
          ⟨x0.val, by have h0 := vert_lt (T := T) (Nat.zero_le T) x0; simpa using h0⟩ := by
        apply Fin.ext
        dsimp only
        rw [hz]
        omega
      exact hv ▸ Walk.nil _
  | t + 1, ht =>
      Walk.append (trajWalk p hp T d x0 t (Nat.le_of_lt ht)) (trajStepWalk p hp T d x0 t ht)

private theorem vert_eq_traj (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (v : Fin ((T + 1) * p)) :
    (⟨(v.val / p) * p + (shiftPos p hp (detRootFin p hp T d v) (v.val / p) d).val,
      vert_lt (Nat.le_of_lt_succ (div_lt_of_lt_mul hp v.isLt))
        (shiftPos p hp (detRootFin p hp T d v) (v.val / p) d)⟩ :
        Fin ((T + 1) * p)) = v := by
  apply Fin.ext
  dsimp only [detRootFin]
  rw [shiftPos_initSiteAt p hp ⟨v.val % p, Nat.mod_lt v.val hp⟩ (v.val / p) d]
  dsimp only
  rw [Nat.mul_comm (v.val / p) p]
  exact Nat.div_add_mod v.val p

/-- Transport the target endpoint of a walk along an equality of places. -/
def castWalkTgt {n m : Nat} {G : Graph n m} {r v1 v2 : Fin n}
    (h : v1 = v2) (wlk : Walk G r v1) : Walk G r v2 :=
  h ▸ wlk

/-- Forest route from `detRootOf v` to `v` in `detShiftGraph`. -/
def detTreeRoute (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (v : Fin ((T + 1) * p)) :
    Walk (detShiftGraph p hp T d) (detRootOf p hp T d v) v :=
  castWalkTgt (vert_eq_traj p hp T d v)
    (trajWalk p hp T d (detRootFin p hp T d v) (v.val / p)
      (Nat.le_of_lt_succ (div_lt_of_lt_mul hp v.isLt)))

private theorem usesOnlyForest_none {n m k : Nat} {G : Graph n m}
    {u v : Fin n} (wlk : Walk G u v) :
    usesOnlyForest (fun _ : Fin m => (none : Option (Fin k))) wlk = true := by
  induction wlk with
  | nil _ => rfl
  | fwd _ _ ih => simp [usesOnlyForest, ih]
  | bwd _ _ ih => simp [usesOnlyForest, ih]

private theorem isCompMin_detShiftGraph (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (v : Fin ((T + 1) * p)) :
    isCompMin (detShiftGraph p hp T d) v = decide (v.val < p) := by
  by_cases hv : v.val < p
  · rw [decide_eq_true hv]
    refine (isCompMin_iff _ v).mpr fun u ⟨wlk⟩ => ?_
    by_cases hu : u.val < p
    · have hroot := detRootOf_walk_invariant p hp T d wlk
      have hrv : (detRootOf p hp T d v).val = v.val := by
        unfold detRootOf detRootFin initSiteAt
        dsimp only
        have hdiv : v.val / p = 0 := Nat.div_eq_of_lt hv
        have hmod : v.val % p = v.val := Nat.mod_eq_of_lt hv
        simp only [hdiv, hmod]
        have hz : -(((0 : Nat) : Int) * d) = 0 := by omega
        rw [hz, modShift_zero]
      have hru : (detRootOf p hp T d u).val = u.val := by
        unfold detRootOf detRootFin initSiteAt
        dsimp only
        have hdiv : u.val / p = 0 := Nat.div_eq_of_lt hu
        have hmod : u.val % p = u.val := Nat.mod_eq_of_lt hu
        simp only [hdiv, hmod]
        have hz : -(((0 : Nat) : Int) * d) = 0 := by omega
        rw [hz, modShift_zero]
      have hval := congrArg Fin.val hroot
      omega
    · omega
  · rw [decide_eq_false hv]
    cases hb : isCompMin (detShiftGraph p hp T d) v
    · rfl
    · have hmin := (isCompMin_iff _ v).mp hb
      have hw : Nonempty (Walk (detShiftGraph p hp T d) v (detRootOf p hp T d v)) :=
        ⟨Walk.reverse (detTreeRoute p hp T d v)⟩
      have hle := hmin (detRootOf p hp T d v) hw
      have hlt : (detRootOf p hp T d v).val < p := by
        unfold detRootOf
        exact (detRootFin p hp T d v).isLt
      omega

private theorem finCount_lt_prefix :
    ∀ (k off p : Nat),
      finCount k (fun i : Fin k => decide (off + i.val < p)) =
        (if k ≤ p - off then k else p - off)
  | 0, off, p => by simp [finCount]
  | k + 1, off, p => by
      simp only [finCount]
      have hshift :
          (fun i : Fin k => decide (off + (i.val + 1) < p)) =
            (fun i : Fin k => decide ((off + 1) + i.val < p)) := by
        funext i
        have heq : off + (i.val + 1) = (off + 1) + i.val := by omega
        rw [heq]
      rw [hshift, finCount_lt_prefix k (off + 1) p]
      change (if decide (off + 0 < p) = true then 1 else 0) +
          (if k ≤ p - (off + 1) then k else p - (off + 1)) =
          (if k + 1 ≤ p - off then k + 1 else p - off)
      by_cases hoff : off < p
      · rw [decide_eq_true (by omega : off + 0 < p), if_pos rfl]
        by_cases hk : k ≤ p - (off + 1) <;> by_cases hk1 : k + 1 ≤ p - off
        · rw [if_pos hk, if_pos hk1]; omega
        · rw [if_pos hk, if_neg hk1]; omega
        · rw [if_neg hk, if_pos hk1]; omega
        · rw [if_neg hk, if_neg hk1]; omega
      · rw [decide_eq_false (by omega : ¬ (off + 0 < p)), if_neg Bool.false_ne_true]
        have hz1 : p - (off + 1) = 0 := by omega
        have hz2 : p - off = 0 := by omega
        rw [hz1, hz2, if_neg (by omega : ¬ (k + 1 ≤ 0))]
        by_cases hk0 : k ≤ 0
        · rw [if_pos hk0]; omega
        · rw [if_neg hk0]

/-- Connected-component count of `detShiftGraph p hp T d` equals `p` (one isolated chain per
initial residue in `Fin p`). -/
theorem detShiftGraph_compCount (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) :
    compCount (detShiftGraph p hp T d) = p := by
  unfold compCount
  have hpred : isCompMin (detShiftGraph p hp T d) =
      (fun v : Fin ((T + 1) * p) => decide (0 + v.val < p)) := by
    funext v
    rw [isCompMin_detShiftGraph, Nat.zero_add]
  rw [hpred, finCount_lt_prefix ((T + 1) * p) 0 p, Nat.sub_zero]
  have hle : p ≤ (T + 1) * p := by
    have h1 : 1 * p ≤ (T + 1) * p := Nat.mul_le_mul_right p (Nat.succ_le_succ (Nat.zero_le T))
    omega
  by_cases hcond : (T + 1) * p ≤ p
  · rw [if_pos hcond]; omega
  · rw [if_neg hcond]

private theorem walk_fwd_heq {n m : Nat} {G : Graph n m}
    {e1 e2 : Fin m} {u1 v1 u2 v2 : Fin n}
    {s1 : G.src e1 = u1} {t1 : G.tgt e1 = v1}
    {s2 : G.src e2 = u2} {t2 : G.tgt e2 = v2}
    (he : e1 = e2) (hu : u1 = u2) (hv : v1 = v2) :
    HEq (s1 ▸ (t1 ▸ Walk.fwd e1 (Walk.nil (G.tgt e1))) : Walk G u1 v1)
        (s2 ▸ (t2 ▸ Walk.fwd e2 (Walk.nil (G.tgt e2))) : Walk G u2 v2) := by
  cases he
  cases hu
  cases hv
  cases s1
  cases t1
  rfl

private theorem detTreeRoute_traj_heq (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (x0 : Fin p) (t : Nat) (ht : t ≤ T) :
    HEq (detTreeRoute p hp T d
          ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩)
        (trajWalk p hp T d x0 t ht) := by
  unfold detTreeRoute
  have hdiv : (t * p + (shiftPos p hp x0 t d).val) / p = t :=
    add_mul_div_right_local t p _ hp (shiftPos p hp x0 t d).isLt
  have hr : detRootFin p hp T d
      ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩ = x0 := by
    rw [detRootFin_mk p hp T t ht d (shiftPos p hp x0 t d), initSiteAt_shiftPos]
  let v : Fin ((T + 1) * p) := ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩
  have hlt_div : v.val / p ≤ T :=
    Nat.le_of_lt_succ (div_lt_of_lt_mul hp v.isLt)
  have hvt := vert_eq_traj p hp T d v
  change HEq (castWalkTgt hvt (trajWalk p hp T d (detRootFin p hp T d v) (v.val / p) hlt_div))
    (trajWalk p hp T d x0 t ht)
  revert hlt_div hvt
  change ∀ (hlt_div : (t * p + (shiftPos p hp x0 t d).val) / p ≤ T)
    (hvt : (⟨((t * p + (shiftPos p hp x0 t d).val) / p) * p +
      (shiftPos p hp
        (detRootFin p hp T d ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht _⟩)
        ((t * p + (shiftPos p hp x0 t d).val) / p) d).val,
      vert_lt hlt_div _⟩ : Fin ((T + 1) * p)) =
      ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩),
    HEq (castWalkTgt hvt
      (trajWalk p hp T d
        (detRootFin p hp T d ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht _⟩)
        ((t * p + (shiftPos p hp x0 t d).val) / p) hlt_div))
      (trajWalk p hp T d x0 t ht)
  generalize (t * p + (shiftPos p hp x0 t d).val) / p = q at hdiv
  generalize detRootFin p hp T d
    ⟨t * p + (shiftPos p hp x0 t d).val, vert_lt ht (shiftPos p hp x0 t d)⟩ = r at hr
  subst hdiv
  subst hr
  intro hlt_div hvt
  have hht : hlt_div = ht := Subsingleton.elim _ _
  subst hht
  rw [Subsingleton.elim hvt rfl]
  exact HEq.rfl

private theorem castWalk_heq {n m : Nat} {G : Graph n m}
    {r1 r2 v : Fin n} (h : r1 = r2) (wlk : Walk G r2 v) :
    HEq (castWalk h wlk) wlk := by
  cases h
  exact HEq.rfl

private theorem walk_append_left_heq {n m : Nat} {G : Graph n m}
    {r1 r2 u v : Fin n} {w1 : Walk G r1 u} {w2 : Walk G r2 u}
    (hr : r1 = r2) (hw : HEq w1 w2) (step : Walk G u v) :
    HEq (Walk.append w1 step) (Walk.append w2 step) := by
  cases hr
  cases hw
  exact HEq.rfl

private theorem detTreeRoute_step_aux (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (e : Fin (T * p)) (u_src u_tgt : Fin ((T + 1) * p))
    (hs_src : (detShiftGraph p hp T d).src e = u_src)
    (hs_tgt : (detShiftGraph p hp T d).tgt e = u_tgt)
    (hsame : detRootOf p hp T d u_src = detRootOf p hp T d u_tgt) :
    detTreeRoute p hp T d u_tgt =
      Walk.append
        (castWalk hsame.symm (detTreeRoute p hp T d u_src))
        (hs_src ▸ (hs_tgt ▸ Walk.fwd e (Walk.nil ((detShiftGraph p hp T d).tgt e)))) := by
  let s := e.val / p
  let x : Fin p := ⟨e.val % p, Nat.mod_lt e.val hp⟩
  have hs' : s < T := div_lt_of_lt_mul hp e.isLt
  let x0 := initSiteAt p hp x s d
  have he_eq' : e = ⟨s * p + x.val, link_lt hs' x⟩ := by
    apply Fin.ext
    dsimp only [s, x]
    rw [Nat.mul_comm (e.val / p) p]
    exact (Nat.div_add_mod e.val p).symm
  have hx_eq' : x = shiftPos p hp x0 s d :=
    (shiftPos_initSiteAt p hp x s d).symm
  have hu_src_eq : u_src = ⟨s * p + (shiftPos p hp x0 s d).val,
      vert_lt (Nat.le_of_lt hs') (shiftPos p hp x0 s d)⟩ := by
    rw [← hs_src]
    apply Fin.ext
    change s * p + x.val = s * p + (shiftPos p hp x0 s d).val
    rw [hx_eq']
  have hu_tgt_eq : u_tgt = ⟨(s + 1) * p + (shiftPos p hp x0 (s + 1) d).val,
      vert_lt hs' (shiftPos p hp x0 (s + 1) d)⟩ := by
    rw [← hs_tgt]
    apply Fin.ext
    change (s + 1) * p + (modShift p hp x d).val = (s + 1) * p + (shiftPos p hp x0 (s + 1) d).val
    rw [hx_eq', shiftPos_succ p hp x0 s d]
  have he_traj : e = ⟨s * p + (shiftPos p hp x0 s d).val,
      link_lt hs' (shiftPos p hp x0 s d)⟩ := by
    apply Fin.ext
    rw [he_eq', ← hx_eq']
  subst hu_src_eq
  subst hu_tgt_eq
  revert hs_src hs_tgt hsame
  rw [he_traj]
  intro hs_src hs_tgt hsame
  apply eq_of_heq
  refine HEq.trans (detTreeRoute_traj_heq p hp T d x0 (s + 1) hs') ?_
  dsimp only [trajWalk]
  have hleft :
      HEq (castWalk hsame.symm
            (detTreeRoute p hp T d
              ⟨s * p + (shiftPos p hp x0 s d).val,
                vert_lt (Nat.le_of_lt hs') (shiftPos p hp x0 s d)⟩))
          (trajWalk p hp T d x0 s (Nat.le_of_lt hs')) :=
    HEq.trans (castWalk_heq hsame.symm _)
      (detTreeRoute_traj_heq p hp T d x0 s (Nat.le_of_lt hs'))
  have hstep_eq :
      (hs_src ▸ (hs_tgt ▸ Walk.fwd
        ⟨s * p + (shiftPos p hp x0 s d).val, link_lt hs' (shiftPos p hp x0 s d)⟩
        (Walk.nil _)) :
        Walk (detShiftGraph p hp T d)
          ⟨s * p + (shiftPos p hp x0 s d).val, vert_lt (Nat.le_of_lt hs') _⟩
          ⟨(s + 1) * p + (shiftPos p hp x0 (s + 1) d).val, vert_lt hs' _⟩) =
      trajStepWalk p hp T d x0 s hs' := by
    unfold trajStepWalk
    exact eq_of_heq (walk_fwd_heq rfl rfl rfl)
  rw [hstep_eq]
  have hr_eq :
      (⟨x0.val, by have h0 := vert_lt (T := T) (Nat.zero_le T) x0; simpa using h0⟩ :
        Fin ((T + 1) * p)) =
      detRootOf p hp T d
        ⟨(s + 1) * p + (shiftPos p hp x0 (s + 1) d).val,
          vert_lt hs' (shiftPos p hp x0 (s + 1) d)⟩ := by
    unfold detRootOf
    apply Fin.ext
    dsimp only
    rw [detRootFin_mk p hp T (s + 1) hs' d (shiftPos p hp x0 (s + 1) d), initSiteAt_shiftPos]
  exact walk_append_left_heq hr_eq hleft.symm (trajStepWalk p hp T d x0 s hs')

private theorem detTreeRoute_step (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (e : Fin (T * p)) :
    detTreeRoute p hp T d ((detShiftGraph p hp T d).tgt e) =
      Walk.append
        (castWalk (detRootOf_same_link p hp T d e).symm
          (detTreeRoute p hp T d ((detShiftGraph p hp T d).src e)))
        (Walk.fwd e (Walk.nil ((detShiftGraph p hp T d).tgt e))) :=
  detTreeRoute_step_aux p hp T d e _ _ rfl rfl (detRootOf_same_link p hp T d e)

/-- Constructive chord-free spanning forest (`c = p`, `k = 0`) on `detShiftGraph p hp T d`. -/
def detShiftForest (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) :
    SpanningForestData (detShiftGraph p hp T d) p 0 where
  comp_eq := (detShiftGraph_compCount p hp T d).symm
  rank_eq := by rw [Nat.succ_mul]; omega
  rootOf := detRootOf p hp T d
  sameRoot := detRootOf_same_link p hp T d
  treeRoute := detTreeRoute p hp T d
  chordLink := fun i => Fin.elim0 i
  chordLookup := fun _ => none
  chordLookup_chordLink := fun i => Fin.elim0 i
  chordLink_of_some := fun _ i _ => Fin.elim0 i
  treeRoute_forest := fun v => usesOnlyForest_none (detTreeRoute p hp T d v)
  forest_tree_step := fun e _ => Or.inl (detTreeRoute_step p hp T d e)

/-- Explicit bijection `H1Class (detShiftGraph p hp T d) ↔ (Fin 0 → Int)` of cycle rank `0`. -/
def detShift_h1_bij (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) :
    Bij (H1Class (detShiftGraph p hp T d)) (Fin 0 → Int) :=
  h1_chord_basis_bij (detShiftForest p hp T d)

/-- Every 1-cochain on `detShiftGraph p hp T d` represents `zeroClass` in `H1Class`. -/
theorem detShiftGraph_all_h1_zero (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (w : Cochain1 (T * p)) :
    classOf (detShiftGraph p hp T d) w = zeroClass (detShiftGraph p hp T d) := by
  let B := detShift_h1_bij p hp T d
  have hfun : B.fwd (classOf (detShiftGraph p hp T d) w) =
      B.fwd (zeroClass (detShiftGraph p hp T d)) := by
    funext i
    exact Fin.elim0 i
  calc classOf (detShiftGraph p hp T d) w
      = B.bwd (B.fwd (classOf (detShiftGraph p hp T d) w)) := (B.bwd_fwd _).symm
    _ = B.bwd (B.fwd (zeroClass (detShiftGraph p hp T d))) := by rw [hfun]
    _ = zeroClass (detShiftGraph p hp T d) := B.bwd_fwd _

/-- Every integer link tally on `detShiftGraph p hp T d` is exact (`w = d0 φ`). -/
theorem detShiftGraph_every_tally_exact (p : Nat) (hp : 0 < p) (T : Nat) (d : Int)
    (w : Cochain1 (T * p)) :
    Exact { (detShiftGraph p hp T d) with w := w } := by
  have hcls := detShiftGraph_all_h1_zero p hp T d w
  obtain ⟨φ, hφ⟩ := Quotient.exact hcls
  refine ⟨φ, fun e => ?_⟩
  have he := hφ e
  simp only [zeroCochain1, coboundary0, detShiftGraph] at he ⊢
  omega

/-! ## 3. Unitary two-component Pythagorean spinor/coin walk and diamond `H1Class ≠ 0` -/

/-- Two-component Gaussian-rational lattice state `Int → G × G`. -/
abbrev TwoCompState : Type := Int → G × G

def c35 : G := ⟨3 / 5, 0⟩
def s45 : G := ⟨4 / 5, 0⟩
def ms45 : G := ⟨-(4 / 5), 0⟩

/-- Exact Gaussian-rational Pythagorean coin `[[3/5, 4/5], [-4/5, 3/5]]`. -/
def pythCoin (uv : G × G) : G × G :=
  (gadd (gmul c35 uv.1) (gmul s45 uv.2),
   gadd (gmul ms45 uv.1) (gmul c35 uv.2))

/-- Adjoint coin `[[3/5, -4/5], [4/5, 3/5]]`. -/
def adjPythCoin (uv : G × G) : G × G :=
  (gadd (gmul c35 uv.1) (gmul ms45 uv.2),
   gadd (gmul s45 uv.1) (gmul c35 uv.2))

private theorem orth_pair_sq (c s a b : Q) (h1 : c * c + s * s = 1) :
    (c * a + s * b) * (c * a + s * b) + (-s * a + c * b) * (-s * a + c * b) =
      a * a + b * b := by
  calc (c * a + s * b) * (c * a + s * b) + (-s * a + c * b) * (-s * a + c * b)
      = (c * c + s * s) * (a * a + b * b) := by rat_ring
    _ = 1 * (a * a + b * b) := by rw [h1]
    _ = a * a + b * b := Q.one_mul _

private theorem add_four_rearrange (p1 q1 p2 q2 : Q) :
    (p1 + q1) + (p2 + q2) = (p1 + p2) + (q1 + q2) := by
  rat_ring

/-- Local norm conservation of `pythCoin`: `|u'|^2 + |v'|^2 = |u|^2 + |v|^2`. -/
theorem pythCoin_preserves_norm (uv : G × G) :
    gnorm (pythCoin uv).1 + gnorm (pythCoin uv).2 = gnorm uv.1 + gnorm uv.2 := by
  rcases uv with ⟨⟨ur, ui⟩, ⟨vr, vi⟩⟩
  have h9_16 : (3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5) = 1 := by decide +kernel
  unfold pythCoin gnorm gadd gmul c35 s45 ms45
  dsimp only
  simp only [Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  rw [add_four_rearrange, orth_pair_sq (3 / 5) (4 / 5) ur vr h9_16,
      orth_pair_sq (3 / 5) (4 / 5) ui vi h9_16, add_four_rearrange]

theorem adjPythCoin_pythCoin (uv : G × G) : adjPythCoin (pythCoin uv) = uv := by
  rcases uv with ⟨⟨ur, ui⟩, ⟨vr, vi⟩⟩
  have h9_16 : (3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5) = 1 := by decide +kernel
  have hcross : (3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5) = 0 := by decide +kernel
  unfold adjPythCoin pythCoin gadd gmul c35 s45 ms45
  dsimp only
  apply Prod.ext
  · apply gaussian_ext <;> dsimp only
    · calc 3 / 5 * (3 / 5 * ur - 0 * ui + (4 / 5 * vr - 0 * vi)) -
            0 * (3 / 5 * ui + 0 * ur + (4 / 5 * vi + 0 * vr)) +
            (-(4 / 5) * (-(4 / 5) * ur - 0 * ui + (3 / 5 * vr - 0 * vi)) -
            0 * (-(4 / 5) * ui + 0 * ur + (3 / 5 * vi + 0 * vr)))
          = ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * ur +
            ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * vr := by rat_ring
        _ = 1 * ur + 0 * vr := by rw [h9_16, hcross]
        _ = ur := by rat_ring
    · calc 3 / 5 * (3 / 5 * ui + 0 * ur + (4 / 5 * vi + 0 * vr)) +
            0 * (3 / 5 * ur - 0 * ui + (4 / 5 * vr - 0 * vi)) +
            (-(4 / 5) * (-(4 / 5) * ui + 0 * ur + (3 / 5 * vi + 0 * vr)) +
            0 * (-(4 / 5) * ur - 0 * ui + (3 / 5 * vr - 0 * vi)))
          = ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * ui +
            ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * vi := by rat_ring
        _ = 1 * ui + 0 * vi := by rw [h9_16, hcross]
        _ = ui := by rat_ring
  · apply gaussian_ext <;> dsimp only
    · calc 4 / 5 * (3 / 5 * ur - 0 * ui + (4 / 5 * vr - 0 * vi)) -
            0 * (3 / 5 * ui + 0 * ur + (4 / 5 * vi + 0 * vr)) +
            (3 / 5 * (-(4 / 5) * ur - 0 * ui + (3 / 5 * vr - 0 * vi)) -
            0 * (-(4 / 5) * ui + 0 * ur + (3 / 5 * vi + 0 * vr)))
          = ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * ur +
            ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * vr := by rat_ring
        _ = 0 * ur + 1 * vr := by rw [hcross, h9_16]
        _ = vr := by rat_ring
    · calc 4 / 5 * (3 / 5 * ui + 0 * ur + (4 / 5 * vi + 0 * vr)) +
            0 * (3 / 5 * ur - 0 * ui + (4 / 5 * vr - 0 * vi)) +
            (3 / 5 * (-(4 / 5) * ui + 0 * ur + (3 / 5 * vi + 0 * vr)) +
            0 * (-(4 / 5) * ur - 0 * ui + (3 / 5 * vr - 0 * vi)))
          = ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * ui +
            ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * vi := by rat_ring
        _ = 0 * ui + 1 * vi := by rw [hcross, h9_16]
        _ = vi := by rat_ring

theorem pythCoin_adjPythCoin (uv : G × G) : pythCoin (adjPythCoin uv) = uv := by
  rcases uv with ⟨⟨ur, ui⟩, ⟨vr, vi⟩⟩
  have h9_16 : (3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5) = 1 := by decide +kernel
  have hcross : (3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5) = 0 := by decide +kernel
  unfold pythCoin adjPythCoin gadd gmul c35 s45 ms45
  dsimp only
  apply Prod.ext
  · apply gaussian_ext <;> dsimp only
    · calc 3 / 5 * (3 / 5 * ur - 0 * ui + (-(4 / 5) * vr - 0 * vi)) -
            0 * (3 / 5 * ui + 0 * ur + (-(4 / 5) * vi + 0 * vr)) +
            (4 / 5 * (4 / 5 * ur - 0 * ui + (3 / 5 * vr - 0 * vi)) -
            0 * (4 / 5 * ui + 0 * ur + (3 / 5 * vi + 0 * vr)))
          = ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * ur +
            ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * vr := by rat_ring
        _ = 1 * ur + 0 * vr := by rw [h9_16, hcross]
        _ = ur := by rat_ring
    · calc 3 / 5 * (3 / 5 * ui + 0 * ur + (-(4 / 5) * vi + 0 * vr)) +
            0 * (3 / 5 * ur - 0 * ui + (-(4 / 5) * vr - 0 * vi)) +
            (4 / 5 * (4 / 5 * ui + 0 * ur + (3 / 5 * vi + 0 * vr)) +
            0 * (4 / 5 * ur - 0 * ui + (3 / 5 * vr - 0 * vi)))
          = ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * ui +
            ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * vi := by rat_ring
        _ = 1 * ui + 0 * vi := by rw [h9_16, hcross]
        _ = ui := by rat_ring
  · apply gaussian_ext <;> dsimp only
    · calc -(4 / 5) * (3 / 5 * ur - 0 * ui + (-(4 / 5) * vr - 0 * vi)) -
            0 * (3 / 5 * ui + 0 * ur + (-(4 / 5) * vi + 0 * vr)) +
            (3 / 5 * (4 / 5 * ur - 0 * ui + (3 / 5 * vr - 0 * vi)) -
            0 * (4 / 5 * ui + 0 * ur + (3 / 5 * vi + 0 * vr)))
          = ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * ur +
            ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * vr := by rat_ring
        _ = 0 * ur + 1 * vr := by rw [hcross, h9_16]
        _ = vr := by rat_ring
    · calc -(4 / 5) * (3 / 5 * ui + 0 * ur + (-(4 / 5) * vi + 0 * vr)) +
            0 * (3 / 5 * ur - 0 * ui + (-(4 / 5) * vr - 0 * vi)) +
            (3 / 5 * (4 / 5 * ui + 0 * ur + (3 / 5 * vi + 0 * vr)) +
            0 * (4 / 5 * ur - 0 * ui + (3 / 5 * vr - 0 * vi)))
          = ((3 / 5 : Q) * (4 / 5) + -(4 / 5) * (3 / 5)) * ui +
            ((3 / 5 : Q) * (3 / 5) + (4 / 5) * (4 / 5)) * vi := by rat_ring
        _ = 0 * ui + 1 * vi := by rw [hcross, h9_16]
        _ = vi := by rat_ring

/-- Two-component coined walk: apply `pythCoin` at each site, then shift sector 1 right (`x - 1`)
and sector 2 left (`x + 1`). -/
def spinorWalk (ψ : TwoCompState) (x : Int) : G × G :=
  ((pythCoin (ψ (x - 1))).1, (pythCoin (ψ (x + 1))).2)

/-- Exact two-sided inverse / adjoint walk of `spinorWalk`. -/
def adjSpinorWalk (φ : TwoCompState) (y : Int) : G × G :=
  adjPythCoin ((φ (y + 1)).1, (φ (y - 1)).2)

theorem spinorWalk_periodic (p : Int) (ψ : TwoCompState)
    (hper : ∀ x : Int, ψ (x + p) = ψ x) (x : Int) :
    spinorWalk ψ (x + p) = spinorWalk ψ x := by
  unfold spinorWalk
  have e1 : x + p - 1 = (x - 1) + p := by omega
  have e2 : x + p + 1 = (x + 1) + p := by omega
  rw [e1, e2, hper (x - 1), hper (x + 1)]

/-- Left unitarity `U* U ψ = ψ` for EVERY two-component state `ψ` and site `y`. -/
theorem spinorWalk_left_unitary (ψ : TwoCompState) (y : Int) :
    adjSpinorWalk (spinorWalk ψ) y = ψ y := by
  unfold adjSpinorWalk spinorWalk
  have e1 : y + 1 - 1 = y := by omega
  have e2 : y - 1 + 1 = y := by omega
  rw [e1, e2]
  exact adjPythCoin_pythCoin (ψ y)

/-- Right unitarity `U U* φ = φ` for EVERY two-component state `φ` and site `x`. -/
theorem spinorWalk_right_unitary (φ : TwoCompState) (x : Int) :
    spinorWalk (adjSpinorWalk φ) x = φ x := by
  unfold spinorWalk adjSpinorWalk
  have e1 : x - 1 + 1 = x := by omega
  have e2 : x + 1 - 1 = x := by omega
  have h1 := congrArg Prod.fst (pythCoin_adjPythCoin ((φ x).1, (φ (x - 1 - 1)).2))
  have h2 := congrArg Prod.snd (pythCoin_adjPythCoin ((φ (x + 1 + 1)).1, (φ x).2))
  dsimp only at h1 h2
  apply Prod.ext
  · rw [e1]; exact h1
  · rw [e2]; exact h2

/-- Localized two-component point mass `(1, 0)` at residue `0` mod `p`. -/
def deltaSpinor (p : Int) (y : Int) : G × G :=
  if y % p = 0 then (gone, gzero) else (gzero, gzero)

/-- Unlike 1-component walks (`ScalarWalkNoMixing.no_mixing`), `spinorWalk` is unitary and splits
`deltaSpinor p` (`p ≥ 5`) across two distinct sites `x = 1` and `x = -1` in one step with
preserved total norm `9/25 + 16/25 = 1`. -/
theorem spinorWalk_nontrivial_mixing {p : Int} (hp : 5 ≤ p) :
    spinorWalk (deltaSpinor p) 1 = (c35, gzero) ∧
    spinorWalk (deltaSpinor p) (-1) = (gzero, ms45) ∧
    (spinorWalk (deltaSpinor p) 1).1 ≠ gzero ∧
    (spinorWalk (deltaSpinor p) (-1)).2 ≠ gzero ∧
    (gnorm (spinorWalk (deltaSpinor p) 1).1 + gnorm (spinorWalk (deltaSpinor p) 1).2) +
      (gnorm (spinorWalk (deltaSpinor p) (-1)).1 + gnorm (spinorWalk (deltaSpinor p) (-1)).2) = 1 := by
  have hd0 : deltaSpinor p 0 = (gone, gzero) := by simp [deltaSpinor]
  have hd2 : deltaSpinor p 2 = (gzero, gzero) := by
    simp only [deltaSpinor, if_neg (emod_ne_zero_of_pos (p := p) (k := 2) (by omega) (by omega))]
  have hdm2 : deltaSpinor p (-2) = (gzero, gzero) := by
    simp only [deltaSpinor, if_neg (emod_ne_zero_of_neg (p := p) (k := 2) (by omega) (by omega))]
  have hs1 : spinorWalk (deltaSpinor p) 1 = (c35, gzero) := by
    unfold spinorWalk
    have e1 : (1 : Int) - 1 = 0 := by omega
    have e2 : (1 : Int) + 1 = 2 := by omega
    rw [e1, e2, hd0, hd2]
    apply Prod.ext <;> (apply gaussian_ext <;> simp only [pythCoin, gadd, gmul, gone, gzero, c35, s45, ms45] <;> rat_ring)
  have hsm1 : spinorWalk (deltaSpinor p) (-1) = (gzero, ms45) := by
    unfold spinorWalk
    have e1 : (-1 : Int) - 1 = -2 := by omega
    have e2 : (-1 : Int) + 1 = 0 := by omega
    rw [e1, e2, hdm2, hd0]
    apply Prod.ext <;> (apply gaussian_ext <;> simp only [pythCoin, gadd, gmul, gone, gzero, c35, s45, ms45] <;> rat_ring)
  refine ⟨hs1, hsm1, ?_, ?_, ?_⟩
  · rw [hs1]; decide +kernel
  · rw [hsm1]; decide +kernel
  · rw [hs1, hsm1]; decide +kernel

/-- At step `2` (`p ≥ 5`), both active branches `(0 → +1 → 0)` and `(0 → -1 → 0)` recombine with
nonzero amplitudes `(-16/25, -12/25)` at `x = 0`, realizing a 4-vertex, 4-link diamond. -/
theorem spinorWalk_two_step_recombines {p : Int} (hp : 5 ≤ p) :
    spinorWalk (spinorWalk (deltaSpinor p)) 0 = (⟨-(16 / 25), 0⟩, ⟨-(12 / 25), 0⟩) := by
  obtain ⟨hs1, hsm1, _, _, _⟩ := spinorWalk_nontrivial_mixing hp
  change ((pythCoin (spinorWalk (deltaSpinor p) (0 - 1))).1,
          (pythCoin (spinorWalk (deltaSpinor p) (0 + 1))).2) = _
  have e1 : (0 : Int) - 1 = -1 := by omega
  have e2 : (0 : Int) + 1 = 1 := by omega
  rw [e1, e2, hsm1, hs1]
  apply Prod.ext <;>
    (apply gaussian_ext <;> simp only [pythCoin, gadd, gmul, gzero, c35, s45, ms45] <;> decide +kernel)

/-- Active 2-step diamond transition graph (`0 = (0,0)`, `1 = (1,-1)`, `2 = (1,+1)`, `3 = (2,0)`). -/
def spinorDiamondGraph : Graph 4 4 where
  src
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
  tgt
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 3
  w := fun _ => 0

theorem spinorDiamond_compCount : compCount spinorDiamondGraph = 1 := by decide

/-- Constructive spanning tree of `spinorDiamondGraph` (`c = 1`, `k = 1` chord on link `3`). -/
def spinorDiamondForest : SpanningForestData spinorDiamondGraph 1 1 where
  comp_eq := spinorDiamond_compCount.symm
  rank_eq := rfl
  rootOf := fun _ => 0
  sameRoot := fun _ => rfl
  treeRoute
    | ⟨0, _⟩ => Walk.nil (G := spinorDiamondGraph) 0
    | ⟨1, _⟩ => Walk.fwd (G := spinorDiamondGraph) 0 (Walk.nil 1)
    | ⟨2, _⟩ => Walk.fwd (G := spinorDiamondGraph) 1 (Walk.nil 2)
    | ⟨3, _⟩ => Walk.fwd (G := spinorDiamondGraph) 0 (Walk.fwd (G := spinorDiamondGraph) 2 (Walk.nil 3))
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

/-- Bijection `H1Class spinorDiamondGraph ↔ (Fin 1 → Int)` of cycle rank `1`. -/
def spinorDiamond_h1_bij : Bij (H1Class spinorDiamondGraph) (Fin 1 → Int) :=
  h1_chord_basis_bij spinorDiamondForest

/-- Non-exact link phase/tally cochain placing weight `1` on the recombining chord link `3`. -/
def spinorDiamondChordTally : Cochain1 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1

/-- Unlike `detShiftGraph` (`H1Class = 0`), `spinorDiamondGraph` supports nonzero `H1Class`
interference holonomy (`chordTallies = 1 ≠ 0`), pricing `OWE-10601` as `NEEDED DER-14702`. -/
theorem spinorDiamond_nonzero_h1 :
    chordTallies spinorDiamondForest
      (classOf spinorDiamondGraph spinorDiamondChordTally) ⟨0, Nat.zero_lt_one⟩ = 1 ∧
    classOf spinorDiamondGraph spinorDiamondChordTally ≠ zeroClass spinorDiamondGraph := by
  have htally : chordTallies spinorDiamondForest
      (classOf spinorDiamondGraph spinorDiamondChordTally) ⟨0, Nat.zero_lt_one⟩ = 1 := by
    change tallyWith spinorDiamondChordTally (basisCycle spinorDiamondForest ⟨0, Nat.zero_lt_one⟩) = 1
    decide
  refine ⟨htally, ?_⟩
  intro heq
  have hz := congrArg (fun c => chordTallies spinorDiamondForest c ⟨0, Nat.zero_lt_one⟩) heq
  rw [htally, chordTallies_zeroClass] at hz
  omega

#print axioms scalar_unitary_walk_single_branch
#print axioms detRootOf_same_link
#print axioms detRootOf_walk_invariant
#print axioms detShiftGraph_compCount
#print axioms detShiftForest
#print axioms detShift_h1_bij
#print axioms detShiftGraph_all_h1_zero
#print axioms detShiftGraph_every_tally_exact
#print axioms pythCoin_preserves_norm
#print axioms adjPythCoin_pythCoin
#print axioms pythCoin_adjPythCoin
#print axioms spinorWalk_periodic
#print axioms spinorWalk_left_unitary
#print axioms spinorWalk_right_unitary
#print axioms spinorWalk_nontrivial_mixing
#print axioms spinorWalk_two_step_recombines
#print axioms spinorDiamond_compCount
#print axioms spinorDiamondForest
#print axioms spinorDiamond_h1_bij
#print axioms spinorDiamond_nonzero_h1

end WitnessedDifference.ScalarWalkStepCohomology
