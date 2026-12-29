import WitnessedDifference.FiniteWindowObstruction

/-!
# F2 witness trichotomy: syndrome, gauge, or separator

Sources. PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`: `code/rust/pfp_runtime/src/f2.rs`
(`GaugeBoard::classify`, `GaugeVerdict`, `F2Error::SeparatorMissing`, the triangle and loop
tests), `code/rust/tests/core_wdp/test_prime_majorana_detector_adequacy.rs` and
`code/rust/core_majorana/src/complexes.rs` (`surface_grid_2x2_torus`,
`torus_logical_x_example`, `torus_logical_z_example`). TFQM at revision
`127b1519ded2786543d727ecb666dcdf079c1795`: `code/rust/src/wdp/ddc/degree_tower.rs`
(`BinaryCochainSegment`, `diagnose`, `DetectThenRepairPacket::verify`,
`simplex_boundary_segment`). This module is a Lean 4.33 core-only reconstruction from the
stated claims, not a copy. The exhaustive Hamming search, the degree-62 shape and the
per-operation checker of `code/rust/src/wdp/ddc/op_verification.rs` are carried by
`scripts/check_f2_degree_tower.py`, not here.

Layer: structural obstruction (a separator excludes every gauge; the chain law makes a
nonzero syndrome gauge-invariant) together with a formal distinction (the terminal readout
of the classifier identifies two cochains that the class readout separates). The classifier
`classify` is a definition whose verdicts carry their proofs; it is not an operational
specification of the Rust classifier and not a performed witnessing.

Content.
* Part A, B: finite xor sums `bsum` with linearity and exchange of sums (`bsum_comm`); the
  F2 matrix action `apply`, its transpose action `applyT`, the pairing `dot`, and the
  adjoint identity `dot_apply`: `<A x, z> = <x, A^T z>`.
* Part C: `separator_sound`: if `A^T z = 0` and `<a, z> = 1` then `a` is not in the image of
  `A`. `solveOrSeparate` returns, for every target, a preimage or a separator (recursion on
  the number of columns); `image_iff_no_separator` is the F2 duality
  `im A = (ker A^T)^perp` for arbitrary shapes.
* Part D: boards `(nV, nE, nF, d0, d1)`; `ChainLaw` is `D1 D0 = 0` entry by entry.
  `chain_apply`, `syndrome_gauge_invariant`, `exact_flat`, `curvature_not_exact` (these four
  need the chain law), `separator_not_exact`, `separator_exists`. `classify` checks the chain
  law first (`findPair` returns a nonzero entry of `D1 D0`), then the syndrome (`findOne`
  returns a face with nonzero syndrome), then calls `solveOrSeparate`; `Verdict` carries the
  witness of each outcome (`boardInvalid` with an entry `(f, v)`, `localCurvature` with a
  face `f`, `gaugeExact` with `l`, `globalH1` with `z`), and `verdict_facts` reads what each
  verdict certifies from its witness alone. `kind_boardInvalid_iff`,
  `kind_localCurvature_iff`, `kind_gaugeExact_iff`, `kind_globalH1_iff` characterise the
  readout; `witness_trichotomy` (any board) covers every cochain, and `sectors_exclusive`
  (valid board) states that a nonzero syndrome excludes a gauge and a gauge excludes a
  separator (that a nonzero syndrome excludes the closed sector is definitional);
  `kind_gauge_invariant`: the readout depends only on the class of `a` modulo coboundaries.
* Part E: `window` builds the DER-54 `FiniteWindowObstruction.Window` of a valid board on
  supported vectors `SVec`; `window_exact_iff`, `window_closed_iff` match its predicates
  with `GaugeExact`, `Flat`; `window_witnessed_trichotomy` is `sector_trichotomy` with a
  separator attached to the closed-residual sector; `window_closedResidual_iff`.
* Part F: `unit_repair_min`, `unit_packet`: the minimal repair of a weight-one residual that
  is not a coboundary. This is close to definitional: a repair of weight zero leaves `a`
  unchanged, and `u = a` has weight one. The syndrome count gamma is not stated in Lean. TASK: flip bits `u` of `a` so that `a + u` is a coboundary (this is
  `phi a`, the least Hamming distance from `a` to `im D0`). COMPARISON CLASS: every
  `u : Vec`. COST: Hamming weight `wt nE u`. Minimum 1, attained by `u = a`.
* Part G, fixtures: the filled triangle (`triangle_e0_curvature`,
  `triangle_coboundary_exact`), the loop (`loop_separator`, `loop_global`), a board breaking
  the chain law (`badBoard_invalid`, `badBoard_sectors_overlap`: there a coboundary has a
  nonzero syndrome, so the chain law cannot be dropped), the 2x2 torus (`torus_chain`,
  `torus_x_global`, `torus_z_global`, `torus_e0_curvature`, `torus_terminal_inadequate`,
  `torus_class_gauge_invariant`).
* Part H: `simplexBoard k` (previous: incidence of `k`-subsets of `k + 2` vertices in
  `(k+1)`-subsets, next: the all-ones row), `simplex_dims` (3,3), (6,4), (10,5), (15,6) and
  `simplex_packets` for `k = 1..4`: the minimal repair cost of `e0` is 1, from `unit_packet`
  (chain law and syndrome decided), not from enumeration.

Admissions: `S0_lean_core_host`; the chosen carrier (vectors `Nat -> Bool`, matrices
`Nat -> Nat -> Bool`, only entries inside the declared shape are read; supported vectors
`SVec` as a subtype for the window); F2 as `Bool` with `xor` and `&&`; `DecidableEq` on
`Nat`; function extensionality (`funext`, through `Quot.sound`) for the window carriers;
the readout of a verdict as its `Kind`; the class readout on the torus as the pairings with
the two fixed separators `sepX`, `sepZ`.

Restated. (1) The legacy separator comes from a kernel basis of `D0^T`; here it comes from
the column recursion of `solveOrSeparate`. Any separator is valid, and they need not agree:
for `logicalX` the kernel-basis port in the Python check returns e0 + e3 + e6 + e7, not
`sepX`. (2) The legacy reports
`SeparatorMissing` as an internal error; here it cannot occur (`image_iff_no_separator`).
(3) The legacy H1 class labels `h1:10`, `h1:01` depend on a basis choice in `H1Basis`; here
the class readout is the pair of pairings with `sepX`, `sepZ`, giving `(true, false)` and
`(false, true)`; that the two classes differ is basis-free (`logicalX + logicalZ` is not a
coboundary). (4) The legacy `BoardInvalid` carries the whole product `D1 D0`; here one nonzero entry
`(f, v)`. The legacy `LocalCurvature` carries the whole syndrome; here one face `f` with
nonzero syndrome (the syndrome itself is `syndrome B a`). (5) The legacy `TypedHarmonic` terminal also certifies Phi1; here the shared
terminal is `globalH1`. (6) `witness_trichotomy` holds on every board; only exclusivity
needs the chain law. (7) The degree tower's phi is the repair-cost minimum of Part F; the
legacy computes it by exhaustive search (domain at most 20) or the weight-one branch.

Left out: the exhaustive Hamming minimum for residuals of weight above one, the degree-62
segment, and the per-operation checker (carried by the Python check); the l^p remark of
the torus source (on 0/1 vectors every l^p norm is increasing in the weight, so all have the
same minimisers) is not stated; the H1 dimension of the torus (2) is computed in the Python
check only; no statement about physical qubits or decoders.

Not: an implementation of the Rust Gaussian elimination, a decoder, or a statement over Q,
Z or R.
-/

namespace WitnessedDifference.F2WitnessTrichotomy

/-! ### Part A: finite xor sums -/

/-- `bsum m f` is the xor of `f 0, ..., f (m - 1)`: the F2 sum of `m` terms. -/
def bsum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | m + 1, f => xor (bsum m f) (f m)

theorem bsum_congr (m : Nat) (f g : Nat → Bool) (h : ∀ i, i < m → f i = g i) :
    bsum m f = bsum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [bsum]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem bsum_false (m : Nat) : bsum m (fun _ => false) = false := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [bsum, ih]; rfl

theorem bsum_xor (m : Nat) (f g : Nat → Bool) :
    bsum m (fun i => xor (f i) (g i)) = xor (bsum m f) (bsum m g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [bsum, ih]
    cases bsum m f <;> cases bsum m g <;> cases f m <;> cases g m <;> rfl

theorem bsum_and_left (m : Nat) (b : Bool) (f : Nat → Bool) :
    bsum m (fun i => b && f i) = (b && bsum m f) := by
  induction m with
  | zero => cases b <;> rfl
  | succ m ih =>
    simp only [bsum, ih]
    cases b <;> cases bsum m f <;> cases f m <;> rfl

theorem bsum_and_right (m : Nat) (b : Bool) (f : Nat → Bool) :
    bsum m (fun i => f i && b) = (bsum m f && b) := by
  induction m with
  | zero => cases b <;> rfl
  | succ m ih =>
    simp only [bsum, ih]
    cases b <;> cases bsum m f <;> cases f m <;> rfl

/-- Finite xor sums commute. -/
theorem bsum_comm (m n : Nat) (F : Nat → Nat → Bool) :
    bsum m (fun i => bsum n (fun j => F i j)) = bsum n (fun j => bsum m (fun i => F i j)) := by
  induction m with
  | zero => exact (bsum_false n).symm
  | succ m ih =>
    simp only [bsum]
    rw [ih]
    exact (bsum_xor n (fun j => bsum m (fun i => F i j)) (fun j => F m j)).symm

/-! ### Part B: vectors, matrices, the adjoint identity -/

/-- A Bool matrix read by (row, column); only entries inside the declared shape are used. -/
abbrev Mat := Nat → Nat → Bool

/-- A Bool vector; only coordinates inside the declared length are used. -/
abbrev Vec := Nat → Bool

/-- `apply A n x`: the F2 product of `A` (columns `0..n-1`) with `x`. -/
def apply (A : Mat) (n : Nat) (x : Vec) : Vec := fun r => bsum n (fun c => A r c && x c)

/-- `applyT A m z`: the F2 product of the transpose of `A` (rows `0..m-1`) with `z`. -/
def applyT (A : Mat) (m : Nat) (z : Vec) : Vec := fun c => bsum m (fun r => A r c && z r)

/-- The F2 pairing of two vectors of length `m`. -/
def dot (m : Nat) (u v : Vec) : Bool := bsum m (fun i => u i && v i)

/-- Coordinatewise xor. -/
def vadd (u v : Vec) : Vec := fun i => xor (u i) (v i)

/-- `u` vanishes on `0..m-1`. -/
def Zero (m : Nat) (u : Vec) : Prop := ∀ i, i < m → u i = false

/-- `u` and `v` agree on `0..m-1`. -/
def Agree (m : Nat) (u v : Vec) : Prop := ∀ i, i < m → u i = v i

instance (m : Nat) (u : Vec) : Decidable (Zero m u) := by unfold Zero; infer_instance

instance (m : Nat) (u v : Vec) : Decidable (Agree m u v) := by unfold Agree; infer_instance

/-- Adjoint identity: `<A x, z> = <x, A^T z>` over F2. -/
theorem dot_apply (A : Mat) (m n : Nat) (x z : Vec) :
    dot m (apply A n x) z = dot n x (applyT A m z) := by
  unfold dot apply applyT
  have h1 : bsum m (fun r => bsum n (fun c => A r c && x c) && z r)
      = bsum m (fun r => bsum n (fun c => A r c && x c && z r)) :=
    bsum_congr m _ _ (fun r _ => (bsum_and_right n (z r) (fun c => A r c && x c)).symm)
  have h2 : bsum n (fun c => x c && bsum m (fun r => A r c && z r))
      = bsum n (fun c => bsum m (fun r => A r c && x c && z r)) := by
    apply bsum_congr
    intro c _
    rw [← bsum_and_left]
    apply bsum_congr
    intro r _
    cases A r c <;> cases x c <;> cases z r <;> rfl
  rw [h1, h2, bsum_comm]

theorem apply_vadd (A : Mat) (n : Nat) (x y : Vec) (r : Nat) :
    apply A n (vadd x y) r = xor (apply A n x r) (apply A n y r) := by
  unfold apply vadd
  rw [← bsum_xor]
  apply bsum_congr
  intro c _
  cases A r c <;> cases x c <;> cases y c <;> rfl

theorem applyT_vadd (A : Mat) (m : Nat) (z w : Vec) (c : Nat) :
    applyT A m (vadd z w) c = xor (applyT A m z c) (applyT A m w c) := by
  unfold applyT vadd
  rw [← bsum_xor]
  apply bsum_congr
  intro r _
  cases A r c <;> cases z r <;> cases w r <;> rfl

theorem dot_vadd_left (m : Nat) (u v z : Vec) :
    dot m (vadd u v) z = xor (dot m u z) (dot m v z) := by
  unfold dot vadd
  rw [← bsum_xor]
  apply bsum_congr
  intro i _
  cases u i <;> cases v i <;> cases z i <;> rfl

theorem dot_vadd_right (m : Nat) (a z w : Vec) :
    dot m a (vadd z w) = xor (dot m a z) (dot m a w) := by
  unfold dot vadd
  rw [← bsum_xor]
  apply bsum_congr
  intro i _
  cases a i <;> cases z i <;> cases w i <;> rfl

theorem dot_congr (m : Nat) (u v z : Vec) (h : Agree m u v) : dot m u z = dot m v z := by
  unfold dot
  apply bsum_congr
  intro i hi
  rw [h i hi]

theorem dot_zero_right (m : Nat) (u z : Vec) (h : Zero m z) : dot m u z = false := by
  unfold dot
  rw [bsum_congr m _ (fun _ => false) (fun i hi => by rw [h i hi]; cases u i <;> rfl)]
  exact bsum_false m

/-! ### Part C: separator soundness and the F2 alternative -/

/-- Separator soundness. If `A^T z = 0` and `<a, z> = 1`, then `a` is not `A l` for any `l`. -/
theorem separator_sound (A : Mat) (m n : Nat) (a z : Vec)
    (hz : Zero n (applyT A m z)) (hp : dot m a z = true) :
    ¬ ∃ l : Vec, Agree m (apply A n l) a := by
  rintro ⟨l, hl⟩
  have h1 : dot m a z = dot m (apply A n l) z := (dot_congr m _ _ z hl).symm
  rw [dot_apply, dot_zero_right n l _ hz] at h1
  rw [h1] at hp
  exact Bool.false_ne_true hp

/-- A first nonzero coordinate below `m`, or a proof that there is none. -/
def findOne (a : Vec) : (m : Nat) → PSum (Zero m a) {i : Nat // i < m ∧ a i = true}
  | 0 => PSum.inl (fun i hi => absurd hi (Nat.not_lt_zero i))
  | m + 1 =>
    match findOne a m with
    | PSum.inr ⟨i, hi, hai⟩ => PSum.inr ⟨i, by omega, hai⟩
    | PSum.inl hz =>
      match h : a m with
      | true => PSum.inr ⟨m, by omega, h⟩
      | false => PSum.inl (fun i hi =>
          if him : i < m then hz i him else by
            have e : i = m := by omega
            rw [e]; exact h)

/-- The indicator of coordinate `i`. -/
def unit (i : Nat) : Vec := fun j => decide (j = i)

theorem dot_unit (a : Vec) (i : Nat) : ∀ m, i < m → dot m a (unit i) = a i := by
  intro m
  induction m with
  | zero => intro h; exact absurd h (Nat.not_lt_zero i)
  | succ m ih =>
    intro hi
    show xor (bsum m (fun j => a j && unit i j)) (a m && unit i m) = a i
    rcases Nat.lt_or_ge i m with him | him
    · have ih' : bsum m (fun j => a j && unit i j) = a i := ih him
      have hu : unit i m = false := decide_eq_false (Nat.ne_of_gt him)
      rw [ih', hu, Bool.and_false]
      cases a i <;> rfl
    · have e : m = i := Nat.le_antisymm him (Nat.le_of_lt_succ hi)
      rw [e]
      have hz : bsum i (fun j => a j && unit i j) = false := by
        rw [bsum_congr i _ (fun _ => false) (fun j hj => by
          have hu : unit i j = false := decide_eq_false (Nat.ne_of_lt hj)
          rw [hu, Bool.and_false])]
        exact bsum_false i
      have hu : unit i i = true := decide_eq_true rfl
      rw [hz, hu, Bool.and_true]
      cases a i <;> rfl

/-- The column `n` of `A`. -/
def col (A : Mat) (n : Nat) : Vec := fun r => A r n

/-- Set coordinate `n` of `l` to `b`. -/
def extend (l : Vec) (n : Nat) (b : Bool) : Vec := fun v => if v = n then b else l v

theorem apply_extend (A : Mat) (n : Nat) (l : Vec) (b : Bool) (r : Nat) :
    apply A (n + 1) (extend l n b) r = xor (apply A n l r) (A r n && b) := by
  unfold apply
  simp only [bsum]
  have h : bsum n (fun c => A r c && extend l n b c) = bsum n (fun c => A r c && l c) :=
    bsum_congr n _ _ (fun c hc => by
      have : c ≠ n := by omega
      simp only [extend, if_neg this])
  rw [h]
  have : extend l n b n = b := if_pos rfl
  rw [this]

theorem zero_succ (n : Nat) (f : Vec) (h : Zero n f) (hn : f n = false) : Zero (n + 1) f := by
  intro i hi
  if him : i < n then exact h i him else
    have e : i = n := by omega
    rw [e]; exact hn

/-- The F2 alternative, as a witness-producing procedure. For every target `a` of length `m`
and every matrix `A` with columns `0..n-1`, it returns a preimage `l` with `A l = a`, or a
separator `z` with `A^T z = 0` and `<a, z> = 1`. The recursion is on the number of columns. -/
def solveOrSeparate (A : Mat) (m : Nat) :
    (n : Nat) → (a : Vec) →
      PSum {l : Vec // Agree m (apply A n l) a}
        {z : Vec // Zero n (applyT A m z) ∧ dot m a z = true}
  | 0, a =>
    match findOne a m with
    | PSum.inl hz => PSum.inl ⟨fun _ => false, fun i hi => (hz i hi).symm⟩
    | PSum.inr ⟨i, hi, hai⟩ =>
      PSum.inr ⟨unit i, fun _ hc => absurd hc (Nat.not_lt_zero _),
        by rw [dot_unit a i m hi]; exact hai⟩
  | n + 1, a =>
    match solveOrSeparate A m n a with
    | PSum.inl ⟨l, hl⟩ =>
      PSum.inl ⟨extend l n false, fun i hi => by
        rw [apply_extend, hl i hi]; cases a i <;> cases A i n <;> rfl⟩
    | PSum.inr ⟨z1, hz1, hp1⟩ =>
      match solveOrSeparate A m n (vadd a (col A n)) with
      | PSum.inl ⟨l, hl⟩ =>
        PSum.inl ⟨extend l n true, fun i hi => by
          rw [apply_extend, hl i hi]
          simp only [vadd, col]
          cases a i <;> cases A i n <;> rfl⟩
      | PSum.inr ⟨z2, hz2, hp2⟩ =>
        match h1 : applyT A m z1 n with
        | false => PSum.inr ⟨z1, zero_succ n _ hz1 h1, hp1⟩
        | true =>
          match h2 : applyT A m z2 n with
          | false =>
            PSum.inr ⟨z2, zero_succ n _ hz2 h2, by
              rw [dot_vadd_left] at hp2
              have hc : dot m (col A n) z2 = applyT A m z2 n := rfl
              rw [hc, h2] at hp2
              cases hd : dot m a z2 <;> rw [hd] at hp2 <;> first | rfl | exact absurd hp2 (by decide)⟩
          | true =>
            PSum.inr ⟨vadd z1 z2, by
              intro c hc
              rw [applyT_vadd]
              if hcn : c < n then
                rw [hz1 c hcn, hz2 c hcn]; rfl
              else
                have e : c = n := by omega
                rw [e, h1, h2]; rfl, by
              rw [dot_vadd_right, hp1]
              rw [dot_vadd_left] at hp2
              have hc : dot m (col A n) z2 = applyT A m z2 n := rfl
              rw [hc, h2] at hp2
              cases hd : dot m a z2 <;> rw [hd] at hp2 <;> first | rfl | exact absurd hp2 (by decide)⟩

/-- F2 duality, `im A = (ker A^T)^perp`: `a` is in the image of `A` exactly when no
separator exists. -/
theorem image_iff_no_separator (A : Mat) (m n : Nat) (a : Vec) :
    (∃ l : Vec, Agree m (apply A n l) a) ↔
      ¬ ∃ z : Vec, Zero n (applyT A m z) ∧ dot m a z = true := by
  constructor
  · rintro hl ⟨z, hz, hp⟩
    exact separator_sound A m n a z hz hp hl
  · intro hno
    match solveOrSeparate A m n a with
    | PSum.inl ⟨l, hl⟩ => exact ⟨l, hl⟩
    | PSum.inr ⟨z, hz, hp⟩ => exact absurd ⟨z, hz, hp⟩ hno

/-! ### Part D: gauge boards and the witness trichotomy -/

/-- A declared gauge board: `d0` maps vertices to edges (an `nE x nV` matrix), `d1` maps
edges to faces (an `nF x nE` matrix). -/
structure Board where
  nV : Nat
  nE : Nat
  nF : Nat
  d0 : Mat
  d1 : Mat

/-- The chain law `D1 D0 = 0`, entry by entry. -/
def ChainLaw (B : Board) : Prop :=
  ∀ f, f < B.nF → ∀ v, v < B.nV → bsum B.nE (fun e => B.d1 f e && B.d0 e v) = false

instance (B : Board) : Decidable (ChainLaw B) := by unfold ChainLaw; infer_instance

/-- The syndrome `D1 a`. -/
def syndrome (B : Board) (a : Vec) : Vec := apply B.d1 B.nE a

/-- `a` is closed: its syndrome vanishes. -/
def Flat (B : Board) (a : Vec) : Prop := Zero B.nF (syndrome B a)

instance (B : Board) (a : Vec) : Decidable (Flat B a) := by unfold Flat; infer_instance

/-- `a` is a coboundary: `a = D0 l` for some vertex gauge `l`. -/
def GaugeExact (B : Board) (a : Vec) : Prop := ∃ l : Vec, Agree B.nE (apply B.d0 B.nV l) a

/-- `z` separates `a` from the coboundaries: `D0^T z = 0` and `<a, z> = 1`. -/
def IsSeparator (B : Board) (a z : Vec) : Prop :=
  Zero B.nV (applyT B.d0 B.nE z) ∧ dot B.nE a z = true

instance (B : Board) (a z : Vec) : Decidable (IsSeparator B a z) := by
  unfold IsSeparator; infer_instance

instance (B : Board) (a : Vec) : Decidable (GaugeExact B a) :=
  match solveOrSeparate B.d0 B.nE B.nV a with
  | PSum.inl ⟨l, hl⟩ => isTrue ⟨l, hl⟩
  | PSum.inr ⟨z, hz, hp⟩ => isFalse (separator_sound _ _ _ a z hz hp)

/-- Under the chain law, `D1 (D0 l) = 0` for every gauge `l`. -/
theorem chain_apply (B : Board) (h : ChainLaw B) (l : Vec) :
    Zero B.nF (apply B.d1 B.nE (apply B.d0 B.nV l)) := by
  intro f hf
  unfold apply
  have e1 : bsum B.nE (fun e => B.d1 f e && bsum B.nV (fun v => B.d0 e v && l v))
      = bsum B.nE (fun e => bsum B.nV (fun v => B.d1 f e && (B.d0 e v && l v))) :=
    bsum_congr _ _ _ (fun e _ => (bsum_and_left _ _ _).symm)
  have e2 : bsum B.nV (fun v => bsum B.nE (fun e => B.d1 f e && (B.d0 e v && l v)))
      = bsum B.nV (fun _ => false) := by
    apply bsum_congr
    intro v hv
    have e3 : bsum B.nE (fun e => B.d1 f e && (B.d0 e v && l v))
        = bsum B.nE (fun e => (B.d1 f e && B.d0 e v) && l v) :=
      bsum_congr _ _ _ (fun e _ => by cases B.d1 f e <;> cases B.d0 e v <;> rfl)
    rw [e3, bsum_and_right, h f hf v hv]
    rfl
  rw [e1, bsum_comm, e2, bsum_false]

/-- Gauge invariance of the syndrome: `D1 (a + D0 l) = D1 a` under the chain law. -/
theorem syndrome_gauge_invariant (B : Board) (h : ChainLaw B) (a l : Vec) :
    Agree B.nF (syndrome B (vadd a (apply B.d0 B.nV l))) (syndrome B a) := by
  intro f hf
  unfold syndrome
  rw [apply_vadd, chain_apply B h l f hf]
  cases apply B.d1 B.nE a f <;> rfl

/-- Under the chain law a coboundary is closed. -/
theorem exact_flat (B : Board) (h : ChainLaw B) (a : Vec) (he : GaugeExact B a) :
    Flat B a := by
  obtain ⟨l, hl⟩ := he
  intro f hf
  have e : syndrome B a f = apply B.d1 B.nE (apply B.d0 B.nV l) f := by
    unfold syndrome apply
    apply bsum_congr
    intro e he
    show (B.d1 f e && a e) = (B.d1 f e && apply B.d0 B.nV l e)
    rw [hl e he]
  rw [e]
  exact chain_apply B h l f hf

/-- Under the chain law, a nonzero syndrome excludes every gauge. -/
theorem curvature_not_exact (B : Board) (h : ChainLaw B) (a : Vec) (hc : ¬ Flat B a) :
    ¬ GaugeExact B a :=
  fun he => hc (exact_flat B h a he)

/-- A separator excludes every gauge (no chain law needed). -/
theorem separator_not_exact (B : Board) (a z : Vec) (hz : IsSeparator B a z) :
    ¬ GaugeExact B a :=
  separator_sound B.d0 B.nE B.nV a z hz.1 hz.2

/-- On any board, a closed cochain that is not a coboundary has a separator. -/
theorem separator_exists (B : Board) (a : Vec) (hne : ¬ GaugeExact B a) :
    ∃ z, IsSeparator B a z :=
  match solveOrSeparate B.d0 B.nE B.nV a with
  | PSum.inl ⟨l, hl⟩ => absurd ⟨l, hl⟩ hne
  | PSum.inr ⟨z, hz, hp⟩ => ⟨z, hz, hp⟩

/-- A pair `(i, j)` below `(n, m)` with `P i j = true`, or a proof that there is none. -/
def findPair (P : Nat → Nat → Bool) (m : Nat) :
    (n : Nat) → PSum (∀ i, i < n → ∀ j, j < m → P i j = false)
      {p : Nat × Nat // p.1 < n ∧ p.2 < m ∧ P p.1 p.2 = true}
  | 0 => PSum.inl (fun i hi => absurd hi (Nat.not_lt_zero i))
  | n + 1 =>
    match findPair P m n with
    | PSum.inr ⟨p, hp1, hp2, hp⟩ => PSum.inr ⟨p, Nat.lt_succ_of_lt hp1, hp2, hp⟩
    | PSum.inl h =>
      match findOne (P n) m with
      | PSum.inr ⟨j, hj, hp⟩ => PSum.inr ⟨(n, j), Nat.lt_succ_self n, hj, hp⟩
      | PSum.inl hz => PSum.inl (fun i hi j hj =>
          if hin : i < n then h i hin j hj else by
            have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hin)
            rw [e]; exact hz j hj)

/-- The verdict of the classifier; every verdict carries its witness and its proof:
`boardInvalid` a nonzero entry `(f, v)` of `D1 D0`, `localCurvature` a face `f` with nonzero
syndrome, `gaugeExact` a gauge `l`, `globalH1` a separator `z`. -/
inductive Verdict (B : Board) (a : Vec) : Type where
  | boardInvalid (f v : Nat) (hf : f < B.nF) (hv : v < B.nV)
      (hbad : bsum B.nE (fun e => B.d1 f e && B.d0 e v) = true)
  | localCurvature (h : ChainLaw B) (f : Nat) (hf : f < B.nF) (hs : syndrome B a f = true)
  | gaugeExact (h : ChainLaw B) (l : Vec) (hl : Agree B.nE (apply B.d0 B.nV l) a)
  | globalH1 (h : ChainLaw B) (flat : Flat B a) (z : Vec) (hz : IsSeparator B a z)

/-- The readout of a verdict without its witness. -/
inductive Kind where
  | boardInvalid
  | localCurvature
  | gaugeExact
  | globalH1
  deriving DecidableEq, Repr

def Verdict.kind {B : Board} {a : Vec} : Verdict B a → Kind
  | .boardInvalid _ _ _ _ _ => .boardInvalid
  | .localCurvature _ _ _ _ => .localCurvature
  | .gaugeExact _ _ _ => .gaugeExact
  | .globalH1 _ _ _ _ => .globalH1

/-- The classifier: the chain law first (a nonzero entry of `D1 D0` is returned), then the
syndrome (a face with nonzero syndrome is returned), then gauge or separator. -/
def classify (B : Board) (a : Vec) : Verdict B a :=
  match findPair (fun f v => bsum B.nE (fun e => B.d1 f e && B.d0 e v)) B.nV B.nF with
  | PSum.inr ⟨(f, v), hf, hv, hb⟩ => .boardInvalid f v hf hv hb
  | PSum.inl h =>
    match findOne (syndrome B a) B.nF with
    | PSum.inr ⟨f, hf, hs⟩ => .localCurvature h f hf hs
    | PSum.inl hfl =>
      match solveOrSeparate B.d0 B.nE B.nV a with
      | PSum.inl ⟨l, hl⟩ => .gaugeExact h l hl
      | PSum.inr ⟨z, hz, hp⟩ => .globalH1 h hfl z ⟨hz, hp⟩

/-- What each verdict certifies, read from its witness alone. -/
theorem verdict_facts {B : Board} {a : Vec} (w : Verdict B a) :
    (w.kind = .boardInvalid → ¬ ChainLaw B) ∧
      (w.kind = .localCurvature → ChainLaw B ∧ ¬ Flat B a) ∧
      (w.kind = .gaugeExact → ChainLaw B ∧ GaugeExact B a) ∧
      (w.kind = .globalH1 → ChainLaw B ∧ Flat B a ∧ ¬ GaugeExact B a) := by
  cases w with
  | boardInvalid f v hf hv hb =>
    refine ⟨fun _ hc => ?_, (fun hk => by cases hk), (fun hk => by cases hk), (fun hk => by cases hk)⟩
    rw [hc f hf v hv] at hb
    exact Bool.false_ne_true hb
  | localCurvature h f hf hs =>
    refine ⟨(fun hk => by cases hk), fun _ => ⟨h, fun hfl => ?_⟩, (fun hk => by cases hk),
      (fun hk => by cases hk)⟩
    rw [hfl f hf] at hs
    exact Bool.false_ne_true hs
  | gaugeExact h l hl =>
    exact ⟨(fun hk => by cases hk), (fun hk => by cases hk), fun _ => ⟨h, l, hl⟩, (fun hk => by cases hk)⟩
  | globalH1 h hfl z hz =>
    exact ⟨(fun hk => by cases hk), (fun hk => by cases hk), (fun hk => by cases hk),
      fun _ => ⟨h, hfl, separator_not_exact B a z hz⟩⟩

theorem kind_boardInvalid_iff (B : Board) (a : Vec) :
    (classify B a).kind = .boardInvalid ↔ ¬ ChainLaw B := by
  have F := verdict_facts (classify B a)
  refine ⟨F.1, fun hn => ?_⟩
  cases hk : (classify B a).kind with
  | boardInvalid => rfl
  | localCurvature => exact absurd (F.2.1 hk).1 hn
  | gaugeExact => exact absurd (F.2.2.1 hk).1 hn
  | globalH1 => exact absurd (F.2.2.2 hk).1 hn

theorem kind_localCurvature_iff (B : Board) (a : Vec) :
    (classify B a).kind = .localCurvature ↔ ChainLaw B ∧ ¬ Flat B a := by
  have F := verdict_facts (classify B a)
  refine ⟨F.2.1, fun ⟨h, hf⟩ => ?_⟩
  cases hk : (classify B a).kind with
  | boardInvalid => exact absurd h (F.1 hk)
  | localCurvature => rfl
  | gaugeExact => exact absurd (exact_flat B h a (F.2.2.1 hk).2) hf
  | globalH1 => exact absurd (F.2.2.2 hk).2.1 hf

theorem kind_gaugeExact_iff (B : Board) (a : Vec) :
    (classify B a).kind = .gaugeExact ↔ ChainLaw B ∧ GaugeExact B a := by
  have F := verdict_facts (classify B a)
  refine ⟨F.2.2.1, fun ⟨h, he⟩ => ?_⟩
  cases hk : (classify B a).kind with
  | boardInvalid => exact absurd h (F.1 hk)
  | localCurvature => exact absurd (exact_flat B h a he) (F.2.1 hk).2
  | gaugeExact => rfl
  | globalH1 => exact absurd he (F.2.2.2 hk).2.2

theorem kind_globalH1_iff (B : Board) (a : Vec) :
    (classify B a).kind = .globalH1 ↔ ChainLaw B ∧ Flat B a ∧ ¬ GaugeExact B a := by
  have F := verdict_facts (classify B a)
  refine ⟨F.2.2.2, fun ⟨h, hf, hne⟩ => ?_⟩
  cases hk : (classify B a).kind with
  | boardInvalid => exact absurd h (F.1 hk)
  | localCurvature => exact absurd hf (F.2.1 hk).2
  | gaugeExact => exact absurd (F.2.2.1 hk).2 hne
  | globalH1 => rfl

/-- The witness trichotomy, on any board: a nonzero syndrome, a gauge, or a closed cochain
with a separator. -/
theorem witness_trichotomy (B : Board) (a : Vec) :
    ¬ Flat B a ∨ (∃ l, Agree B.nE (apply B.d0 B.nV l) a) ∨
      (Flat B a ∧ ∃ z, IsSeparator B a z) :=
  if hf : Flat B a then
    match solveOrSeparate B.d0 B.nE B.nV a with
    | PSum.inl ⟨l, hl⟩ => Or.inr (Or.inl ⟨l, hl⟩)
    | PSum.inr ⟨z, hz, hp⟩ => Or.inr (Or.inr ⟨hf, z, hz, hp⟩)
  else Or.inl hf

/-- The sectors exclude each other on a valid board: a nonzero syndrome excludes a gauge
(this needs the chain law), and a gauge excludes a separator. That a nonzero syndrome
excludes the closed sector is definitional and not stated. -/
theorem sectors_exclusive (B : Board) (h : ChainLaw B) (a : Vec) :
    ¬ (¬ Flat B a ∧ GaugeExact B a) ∧
      ¬ (GaugeExact B a ∧ ∃ z, IsSeparator B a z) := by
  refine ⟨?_, ?_⟩
  · intro hc; exact curvature_not_exact B h a hc.1 hc.2
  · intro hc
    obtain ⟨he, z, hz⟩ := hc
    exact separator_not_exact B a z hz he

/-- A gauge move does not change whether a cochain is a coboundary. -/
theorem exact_gauge_invariant (B : Board) (a l : Vec) :
    GaugeExact B (vadd a (apply B.d0 B.nV l)) ↔ GaugeExact B a := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨vadd k l, fun i hi => ?_⟩
    rw [apply_vadd, hk i hi]
    simp only [vadd]
    cases a i <;> cases apply B.d0 B.nV l i <;> rfl
  · rintro ⟨k, hk⟩
    refine ⟨vadd k l, fun i hi => ?_⟩
    rw [apply_vadd, hk i hi]
    rfl

theorem flat_gauge_invariant (B : Board) (h : ChainLaw B) (a l : Vec) :
    Flat B (vadd a (apply B.d0 B.nV l)) ↔ Flat B a := by
  constructor
  · intro hf f hfl
    rw [← syndrome_gauge_invariant B h a l f hfl]
    exact hf f hfl
  · intro hf f hfl
    rw [syndrome_gauge_invariant B h a l f hfl]
    exact hf f hfl

/-- The readout of the classifier is a gauge invariant: it depends only on the class. -/
theorem kind_gauge_invariant (B : Board) (a l : Vec) :
    (classify B (vadd a (apply B.d0 B.nV l))).kind = (classify B a).kind := by
  by_cases h : ChainLaw B
  · have fe := flat_gauge_invariant B h a l
    have ee := exact_gauge_invariant B a l
    by_cases hf : Flat B a
    · by_cases he : GaugeExact B a
      · rw [(kind_gaugeExact_iff B a).mpr ⟨h, he⟩]
        exact (kind_gaugeExact_iff B _).mpr ⟨h, ee.mpr he⟩
      · rw [(kind_globalH1_iff B a).mpr ⟨h, hf, he⟩]
        exact (kind_globalH1_iff B _).mpr ⟨h, fe.mpr hf, fun x => he (ee.mp x)⟩
    · rw [(kind_localCurvature_iff B a).mpr ⟨h, hf⟩]
      exact (kind_localCurvature_iff B _).mpr ⟨h, fun x => hf (fe.mp x)⟩
  · rw [(kind_boardInvalid_iff B a).mpr h]
    exact (kind_boardInvalid_iff B _).mpr h

/-! ### Part E: the DER-54 window on an F2 board -/

/-- Vectors supported on `0..m-1`. -/
abbrev SVec (m : Nat) : Type := {v : Vec // ∀ i, m ≤ i → v i = false}

/-- Cut a vector to `0..m-1`. -/
def mask (m : Nat) (v : Vec) : Vec := fun i => decide (i < m) && v i

theorem mask_supp (m : Nat) (v : Vec) : ∀ i, m ≤ i → mask m v i = false := by
  intro i hi
  have : decide (i < m) = false := decide_eq_false (by omega)
  simp only [mask, this, Bool.false_and]

/-- The additive group of supported F2 vectors. -/
def svCarrier (m : Nat) : FiniteWindowObstruction.AddCommGroupCarrier (SVec m) where
  zero := ⟨fun _ => false, fun _ _ => rfl⟩
  add x y := ⟨vadd x.1 y.1, fun i hi => by simp only [vadd, x.2 i hi, y.2 i hi]; rfl⟩
  neg x := x
  add_assoc x y z := Subtype.ext (funext fun i => by
    simp only [vadd]; cases x.1 i <;> cases y.1 i <;> cases z.1 i <;> rfl)
  add_comm x y := Subtype.ext (funext fun i => by
    simp only [vadd]; cases x.1 i <;> cases y.1 i <;> rfl)
  zero_add x := Subtype.ext (funext fun i => by simp only [vadd]; cases x.1 i <;> rfl)
  add_neg x := Subtype.ext (funext fun i => by simp only [vadd]; cases x.1 i <;> rfl)

theorem apply_false (A : Mat) (n : Nat) (r : Nat) : apply A n (fun _ => false) r = false := by
  unfold apply
  rw [bsum_congr n _ (fun _ => false) (fun c _ => by cases A r c <;> rfl)]
  exact bsum_false n

/-- A masked linear map from vectors on `0..n-1` to vectors on `0..m-1`. -/
def smap (A : Mat) (n m : Nat) (x : SVec n) : SVec m :=
  ⟨mask m (apply A n x.1), mask_supp m _⟩

theorem smap_zero (A : Mat) (n m : Nat) :
    smap A n m (svCarrier n).zero = (svCarrier m).zero :=
  Subtype.ext (funext fun i => by
    show mask m (apply A n (fun _ => false)) i = false
    simp only [mask, apply_false, Bool.and_false])

theorem smap_add (A : Mat) (n m : Nat) (x y : SVec n) :
    smap A n m ((svCarrier n).add x y) = (svCarrier m).add (smap A n m x) (smap A n m y) :=
  Subtype.ext (funext fun i => by
    show mask m (apply A n (vadd x.1 y.1)) i = vadd (mask m (apply A n x.1)) (mask m (apply A n y.1)) i
    simp only [mask, vadd, apply_vadd]
    cases decide (i < m) <;> rfl)

/-- The window `C0 -> C1 -> C2` of a valid board, in the sense of DER-54. -/
def window (B : Board) (h : ChainLaw B) :
    FiniteWindowObstruction.Window (SVec B.nV) (SVec B.nE) (SVec B.nF) where
  c0 := svCarrier B.nV
  c1 := svCarrier B.nE
  c2 := svCarrier B.nF
  d0 := smap B.d0 B.nV B.nE
  d1 := smap B.d1 B.nE B.nF
  d0_zero := smap_zero _ _ _
  d0_add := smap_add _ _ _
  d0_neg _ := rfl
  d1_zero := smap_zero _ _ _
  d1_add := smap_add _ _ _
  chain x := Subtype.ext (funext fun f => by
    show mask B.nF (apply B.d1 B.nE (mask B.nE (apply B.d0 B.nV x.1))) f = false
    if hf : f < B.nF then
      have e : apply B.d1 B.nE (mask B.nE (apply B.d0 B.nV x.1)) f
          = apply B.d1 B.nE (apply B.d0 B.nV x.1) f := by
        unfold apply
        apply bsum_congr
        intro e he
        have : decide (e < B.nE) = true := decide_eq_true he
        simp only [mask, this, Bool.true_and]
      simp only [mask, e, chain_apply B h x.1 f hf, Bool.and_false]
    else
      exact mask_supp _ _ f (by omega))

theorem window_exact_iff (B : Board) (h : ChainLaw B) (a : SVec B.nE) :
    FiniteWindowObstruction.Exact (window B h) a ↔ GaugeExact B a.1 := by
  constructor
  · rintro ⟨alpha, ha⟩
    refine ⟨alpha.1, fun i hi => ?_⟩
    have e := congrFun (congrArg Subtype.val ha) i
    have hd : decide (i < B.nE) = true := decide_eq_true hi
    change xor (a.1 i) (decide (i < B.nE) && apply B.d0 B.nV alpha.1 i) = false at e
    rw [hd] at e
    cases h1 : a.1 i <;> cases h2 : apply B.d0 B.nV alpha.1 i <;> simp_all
  · rintro ⟨l, hl⟩
    refine ⟨⟨mask B.nV l, mask_supp _ _⟩, Subtype.ext (funext fun i => ?_)⟩
    change xor (a.1 i) (decide (i < B.nE) && apply B.d0 B.nV (mask B.nV l) i) = false
    have em : apply B.d0 B.nV (mask B.nV l) i = apply B.d0 B.nV l i := by
      unfold apply
      apply bsum_congr
      intro c hc
      have : decide (c < B.nV) = true := decide_eq_true hc
      simp only [mask, this, Bool.true_and]
    rw [em]
    if hi : i < B.nE then
      have hd : decide (i < B.nE) = true := decide_eq_true hi
      rw [hd, hl i hi]
      cases a.1 i <;> rfl
    else
      have hd : decide (i < B.nE) = false := decide_eq_false hi
      rw [hd, a.2 i (by omega)]
      rfl

theorem window_closed_iff (B : Board) (h : ChainLaw B) (a : SVec B.nE) :
    FiniteWindowObstruction.Closed (window B h) a ↔ Flat B a.1 := by
  constructor
  · intro hc f hf
    have e := congrFun (congrArg Subtype.val hc) f
    change (decide (f < B.nF) && apply B.d1 B.nE a.1 f) = false at e
    have hd : decide (f < B.nF) = true := decide_eq_true hf
    rw [hd, Bool.true_and] at e
    exact e
  · intro hfl
    apply Subtype.ext
    funext f
    change (decide (f < B.nF) && apply B.d1 B.nE a.1 f) = false
    if hf : f < B.nF then
      have e : apply B.d1 B.nE a.1 f = false := hfl f hf
      rw [e, Bool.and_false]
    else
      have hd : decide (f < B.nF) = false := decide_eq_false hf
      rw [hd, Bool.false_and]

instance (B : Board) (h : ChainLaw B) (a : SVec B.nE) :
    Decidable (FiniteWindowObstruction.Exact (window B h) a) :=
  decidable_of_iff _ (window_exact_iff B h a).symm

instance (B : Board) (h : ChainLaw B) (a : SVec B.nE) :
    Decidable (FiniteWindowObstruction.Closed (window B h) a) :=
  decidable_of_iff _ (window_closed_iff B h a).symm

/-- The DER-54 sector trichotomy on an F2 board, with a separator in the closed-residual
sector. -/
theorem window_witnessed_trichotomy (B : Board) (h : ChainLaw B) (a : SVec B.nE) :
    FiniteWindowObstruction.Exact (window B h) a ∨
      FiniteWindowObstruction.ActiveClosureFailure (window B h) a ∨
      (FiniteWindowObstruction.ClosedResidual (window B h) a ∧ ∃ z, IsSeparator B a.1 z) := by
  rcases FiniteWindowObstruction.sector_trichotomy (window B h) a with he | ha | hr
  · exact Or.inl he
  · exact Or.inr (Or.inl ha)
  · refine Or.inr (Or.inr ⟨hr, ?_⟩)
    exact separator_exists B a.1 (fun he => hr.2 ((window_exact_iff B h a).mpr he))

/-- In the window of an F2 board, the closed-residual sector is exactly: closed, with a
separator. -/
theorem window_closedResidual_iff (B : Board) (h : ChainLaw B) (a : SVec B.nE) :
    FiniteWindowObstruction.ClosedResidual (window B h) a ↔
      Flat B a.1 ∧ ∃ z, IsSeparator B a.1 z := by
  constructor
  · rintro ⟨hc, hne⟩
    exact ⟨(window_closed_iff B h a).mp hc,
      separator_exists B a.1 (fun he => hne ((window_exact_iff B h a).mpr he))⟩
  · rintro ⟨hf, z, hz⟩
    exact ⟨(window_closed_iff B h a).mpr hf,
      fun he => separator_not_exact B a.1 z hz ((window_exact_iff B h a).mp he)⟩

/-! ### Part F: unit residuals, repair cost one -/

/-- Hamming weight of a vector on `0..m-1`. -/
def wt : Nat → Vec → Nat
  | 0, _ => 0
  | m + 1, u => wt m u + (if u m then 1 else 0)

theorem wt_zero_of (m : Nat) (u : Vec) (h : wt m u = 0) : Zero m u := by
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro i hi
    simp only [wt] at h
    have h1 : wt m u = 0 := by omega
    if him : i < m then exact ih h1 i him else
      have e : i = m := by omega
      rw [e]
      cases hu : u m
      · rfl
      · rw [hu] at h; simp at h

/-- Minimal repair of a weight-one residual. TASK: flip bits `u` of the residual `a` so that
`a + u` is a coboundary (equivalently, `phi a`, the least Hamming distance from `a` to
`im D0`). COMPARISON CLASS: every `u : Vec`. COST: the Hamming weight `wt nE u`. If `a` is
not a coboundary and has weight one, every repair costs at least one, and some repair (namely
`u = a`) costs exactly one. -/
theorem unit_repair_min (B : Board) (a : Vec) (hne : ¬ GaugeExact B a) (hw : wt B.nE a = 1) :
    (∀ u : Vec, GaugeExact B (vadd a u) → 1 ≤ wt B.nE u) ∧
      ∃ u : Vec, GaugeExact B (vadd a u) ∧ wt B.nE u = 1 := by
  refine ⟨?_, a, ?_, hw⟩
  · intro u hu
    if h0 : wt B.nE u = 0 then
      exfalso
      apply hne
      obtain ⟨l, hl⟩ := hu
      refine ⟨l, fun i hi => ?_⟩
      rw [hl i hi]
      simp only [vadd, wt_zero_of B.nE u h0 i hi]
      cases a i <;> rfl
    else omega
  · refine ⟨fun _ => false, fun i _ => ?_⟩
    rw [apply_false]
    simp only [vadd]
    cases a i <;> rfl

/-- The detect-then-repair packet on a valid board: a weight-one residual with nonzero
syndrome needs a repair of weight at least one, and a repair of weight one exists whose
result is a coboundary and closed. -/
theorem unit_packet (B : Board) (h : ChainLaw B) (a : Vec) (hc : ¬ Flat B a)
    (hw : wt B.nE a = 1) :
    (∀ u : Vec, GaugeExact B (vadd a u) → 1 ≤ wt B.nE u) ∧
      ∃ u : Vec, GaugeExact B (vadd a u) ∧ Flat B (vadd a u) ∧ wt B.nE u = 1 := by
  obtain ⟨h1, u, h2, h3⟩ := unit_repair_min B a (curvature_not_exact B h a hc) hw
  exact ⟨h1, u, h2, exact_flat B h _ h2, h3⟩

/-! ### Part G: fixtures -/

/-- A matrix from rows of 0/1 literals. -/
def ofRows (rows : List (List Nat)) : Mat := fun r c => (rows.getD r []).getD c 0 == 1

/-- A vector from 0/1 literals. -/
def vec (l : List Nat) : Vec := fun i => l.getD i 0 == 1

/-- Edge-vertex incidence of the triangle: e0 = {0,1}, e1 = {1,2}, e2 = {2,0}. -/
def triD0 : Mat := ofRows [[1, 1, 0], [0, 1, 1], [1, 0, 1]]

/-- The filled triangle: one face bounded by the three edges. -/
def triangle : Board := ⟨3, 3, 1, triD0, ofRows [[1, 1, 1]]⟩

/-- The hollow triangle (a loop): the same edges and a zero face map. -/
def loop : Board := ⟨3, 3, 1, triD0, ofRows [[0, 0, 0]]⟩

/-- A board breaking the chain law: the face map reads the edge e0 only. -/
def badBoard : Board := ⟨3, 3, 1, triD0, ofRows [[1, 0, 0]]⟩

theorem triangle_chain : ChainLaw triangle := by decide

theorem loop_chain : ChainLaw loop := by decide

theorem badBoard_not_chain : ¬ ChainLaw badBoard := by decide

theorem triangle_e0_curvature : (classify triangle (vec [1, 0, 0])).kind = .localCurvature :=
  (kind_localCurvature_iff _ _).mpr ⟨triangle_chain, by decide⟩

theorem triangle_coboundary_exact :
    (classify triangle (vec [1, 0, 1])).kind = .gaugeExact :=
  (kind_gaugeExact_iff _ _).mpr ⟨triangle_chain, vec [1, 0, 0], by decide⟩

theorem loop_separator : IsSeparator loop (vec [1, 1, 1]) (vec [1, 1, 1]) := by decide

theorem loop_global : (classify loop (vec [1, 1, 1])).kind = .globalH1 :=
  (kind_globalH1_iff _ _).mpr ⟨loop_chain, by decide,
    separator_not_exact _ _ _ loop_separator⟩

theorem badBoard_invalid : (classify badBoard (vec [0, 0, 0])).kind = .boardInvalid :=
  (kind_boardInvalid_iff _ _).mpr badBoard_not_chain

/-- Why the chain law is checked first: on `badBoard` the coboundary `D0 (1,0,0)` has a
nonzero syndrome, so the sectors overlap. -/
theorem badBoard_sectors_overlap :
    GaugeExact badBoard (vec [1, 0, 1]) ∧ ¬ Flat badBoard (vec [1, 0, 1]) :=
  ⟨⟨vec [1, 0, 0], by decide⟩, by decide⟩

/-- Edge-vertex incidence of the 2x2 torus. Vertices 0..3 (row-major); edges e0..e3
horizontal ((0,1), (1,0), (2,3), (3,2)), e4..e7 vertical ((0,2), (1,3), (2,0), (3,1)). -/
def torusD0 : Mat := ofRows
  [[1, 1, 0, 0], [1, 1, 0, 0], [0, 0, 1, 1], [0, 0, 1, 1],
   [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1]]

/-- Face-edge incidence of the 2x2 torus: plaquettes {e0,e2,e4,e5}, {e1,e3,e4,e5},
{e0,e2,e6,e7}, {e1,e3,e6,e7}. -/
def torusD1 : Mat := ofRows
  [[1, 0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 0, 0],
   [1, 0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 1, 1]]

def torus : Board := ⟨4, 8, 4, torusD0, torusD1⟩

/-- Logical X representative e1 + e3, logical Z representative e4 + e5. -/
def logicalX : Vec := vec [0, 1, 0, 1, 0, 0, 0, 0]
def logicalZ : Vec := vec [0, 0, 0, 0, 1, 1, 0, 0]

/-- Two separators: the doubled edges e0 + e1 and e4 + e6. -/
def sepX : Vec := vec [1, 1, 0, 0, 0, 0, 0, 0]
def sepZ : Vec := vec [0, 0, 0, 0, 1, 0, 1, 0]

/-- The class readout: the pairings with `sepX` and `sepZ`. -/
def classReadout (a : Vec) : Bool × Bool := (dot 8 a sepX, dot 8 a sepZ)

theorem torus_chain : ChainLaw torus := by decide

theorem torus_x_separator : IsSeparator torus logicalX sepX := by decide

theorem torus_z_separator : IsSeparator torus logicalZ sepZ := by decide

theorem torus_x_global : (classify torus logicalX).kind = .globalH1 :=
  (kind_globalH1_iff _ _).mpr ⟨torus_chain, by decide,
    separator_not_exact _ _ _ torus_x_separator⟩

theorem torus_z_global : (classify torus logicalZ).kind = .globalH1 :=
  (kind_globalH1_iff _ _).mpr ⟨torus_chain, by decide,
    separator_not_exact _ _ _ torus_z_separator⟩

theorem torus_e0_curvature :
    (classify torus (vec [1, 0, 0, 0, 0, 0, 0, 0])).kind = .localCurvature :=
  (kind_localCurvature_iff _ _).mpr ⟨torus_chain, by decide⟩

/-- A terminal-only readout cannot separate the two logical classes: both read `globalH1`,
yet `logicalX + logicalZ` is not a coboundary, and the class readout differs. -/
theorem torus_terminal_inadequate :
    (classify torus logicalX).kind = (classify torus logicalZ).kind ∧
      ¬ GaugeExact torus (vadd logicalX logicalZ) ∧
      classReadout logicalX = (true, false) ∧ classReadout logicalZ = (false, true) := by
  refine ⟨by rw [torus_x_global, torus_z_global], ?_, by decide, by decide⟩
  exact separator_not_exact torus _ sepX (by decide)

/-- The class readout is a gauge invariant on the torus: shifting by any vertex gauge leaves
both pairings unchanged, because `sepX` and `sepZ` lie in `ker D0^T`. -/
theorem torus_class_gauge_invariant (a l : Vec) :
    classReadout (vadd a (apply torusD0 4 l)) = classReadout a := by
  have hx : dot 8 (apply torusD0 4 l) sepX = false := by
    rw [dot_apply]; exact dot_zero_right 4 l _ torus_x_separator.1
  have hz : dot 8 (apply torusD0 4 l) sepZ = false := by
    rw [dot_apply]; exact dot_zero_right 4 l _ torus_z_separator.1
  unfold classReadout
  rw [dot_vadd_left, dot_vadd_left, hx, hz]
  cases dot 8 a sepX <;> cases dot 8 a sepZ <;> rfl

/-! ### Part H: simplex-boundary segments (degree tower, k = 1..4) -/

/-- The `k`-subsets of `0..n-1` (colex order; the first is `[0, ..., k-1]`). -/
def combos : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, k + 1 => combos n (k + 1) ++ (combos n k).map (· ++ [n])

/-- `s` is a subset of `t`. -/
def cellSub (s t : List Nat) : Bool := s.all (fun x => t.contains x)

/-- The segment of degree `k`: `previous` maps the `k`-subsets of `k + 2` vertices to the
`(k+1)`-subsets by incidence, `next` is the all-ones row. -/
def simplexBoard (k : Nat) : Board :=
  ⟨(combos (k + 2) k).length, (combos (k + 2) (k + 1)).length, 1,
    fun r c => cellSub ((combos (k + 2) k).getD c []) ((combos (k + 2) (k + 1)).getD r []),
    fun _ _ => true⟩

theorem simplex_dims :
    ((simplexBoard 1).nV, (simplexBoard 1).nE) = (3, 3) ∧
      ((simplexBoard 2).nV, (simplexBoard 2).nE) = (6, 4) ∧
      ((simplexBoard 3).nV, (simplexBoard 3).nE) = (10, 5) ∧
      ((simplexBoard 4).nV, (simplexBoard 4).nE) = (15, 6) := by decide

/-- The unit residual on the first `(k+1)`-cell. -/
def e0 : Vec := fun i => decide (i = 0)

/-- The packet statement for the segment of degree `k` and the unit residual `e0`. -/
def SimplexPacket (k : Nat) : Prop :=
  (∀ u : Vec, GaugeExact (simplexBoard k) (vadd e0 u) → 1 ≤ wt (simplexBoard k).nE u) ∧
    ∃ u : Vec, GaugeExact (simplexBoard k) (vadd e0 u) ∧ Flat (simplexBoard k) (vadd e0 u) ∧
      wt (simplexBoard k).nE u = 1

/-- Degrees 1 to 4: the chain law and the nonzero syndrome of `e0` are decided; the minimal
repair cost one follows from `unit_packet`, not from enumeration. -/
theorem simplex_packets :
    SimplexPacket 1 ∧ SimplexPacket 2 ∧ SimplexPacket 3 ∧ SimplexPacket 4 :=
  ⟨unit_packet _ (by decide) e0 (by decide) (by decide),
    unit_packet _ (by decide) e0 (by decide) (by decide),
    unit_packet _ (by decide) e0 (by decide) (by decide),
    unit_packet _ (by decide) e0 (by decide) (by decide)⟩

end WitnessedDifference.F2WitnessTrichotomy
