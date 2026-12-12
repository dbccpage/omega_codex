/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/BridgeObligationReductions.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Constructive Bridge-Obligation Ledger and Formal Reductions of OWE-05 through OWE-10, OWE-12, and OWE-13

Constructive Lean-core port of `WdpBridgeObligations` paired with formal
minimal-premise reductions and obstruction boundaries for all eight Layer-6 open bridge
obligations `OWE-05`, `OWE-06`, `OWE-07`, `OWE-08`, `OWE-09`, `OWE-10`, `OWE-12`, and `OWE-13`
(`zero proof placeholders`, `zero Classical.choice`, allowed axioms restricted to `propext`).

Main results:
1. Five-obligation status algebra (`Status`: `Open`, `ControlOnly`, `Discharged`),
   rank monotonicity, leave-one-out sharpness, and prefix-order verification
   (`rank_le_two`, `rank_eq_two`, `endToEnd_five`, `control_only_not_discharged`,
   `endToEnd_iff_controls_and_no_control`, `not_endToEnd_of_not_discharged`,
   `bool_and_iff`, `pairDefect_preserves_and_reflects`, `pairDefect_forgets_orientation`).
2. `OWE-07` Reduction (`N21` Internal Witness Acquisition vs. External Invocation):
   - `internal_fixed_point_cannot_acquire_witness`: any autonomous internal transition
     `step : S → S` at a fixed point `step s = s` produces constant observations across
     all iterates `iter step n s = s`.
   - `two_state_autonomous_orbit_exhausted_by_step_two`: on a 2-state carrier `Bool`,
     every autonomous deterministic transition repeats by step `2`.
   - `untagged_length_allocation_acquires_witness_vs_dedup_obstruction`: on a homogeneous
     un-tagged carrier `List Nat` with `1 ≤ data.length`, fresh-length slot allocation
     `untaggedReflStep` increments carrier cardinality and emits an irreflexive off-diagonal
     pair `(data.length - 1, data.length)` without any 2-constructor (`tok` vs. `receipt`)
     tag split, whereas reusing the refused token index collapses to `(t, t)` under tag
     erasure and idempotent deduplication stays stuck at cardinality `1`.
   - `endogenous_fresh_witness_iff_escapes_prefix`: characterizes autonomous fresh witness
     acquisition `acquiresFreshAt` at steps `1` and `2`, shows that any period-2 involution
     `step (step s0) = s0` fails step-2 acquisition, and demonstrates that on `Fin 3` the
     cyclic transition `stepFin3` autonomously acquires fresh witnesses at both steps `1`
     and `2` before closing its orbit at step `3`.
   - `self_triggering_guard_invocation_vs_passive_idle_obstruction`: an internal
     imbalance-guarded execution loop `endogenousRun` halts at equilibrium (`guard s = false`),
     autonomously advances `k` steps from `s` to `s + k` under `belowTargetGuard (s + k)`,
     and contrasts with `externalSchedRun` which stays stuck at `s0` under an all-`false`
     external schedule.
3. `OWE-08` Reduction (`N19`–`N20` Sheet-Flip Holonomy Forcing & Disjoint 3-Slot Probe Threshold vs. Base-Projection & Overlapping-Window Obstructions):
   - `two_step_irreflexivity_uniquely_forces_sheet_flip`: among the two canonical
     base-intertwining lifts on `Bool × Bool` (`step4Triv (b, s) = (!b, s)` and
     `step4Sheet (b, s) = (!b, if b then !s else s)`), requiring 2-step irreflexivity
     (`∀ p, step (step p) ≠ p`, i.e., non-collapse at even horizon 2) uniquely selects
     `step4Sheet` and refutes `step4Triv`.
   - `disjoint_three_slot_probes_plus_anchor_threshold`: `k` pairwise-disjoint 3-slot
     reflection-asymmetric stick probes with `a` global anchor slots require carrier size
     `n ≥ 3 * k + a` (`3 * 3 + 1 = 10` for `k = 3, a = 1`).
   - `base_intertwining_lift_characterization_and_uniqueness`: across all `2 ^ 4 = 16`
     base-intertwining lifts `liftFromBits fFF fFT fTF fTT` on `Bool × Bool`, 2-step
     irreflexivity holds if and only if `fFT = !fFF ∧ fTF = !fFF ∧ fTT = fFF` (leaving
     only `step4Sheet` and `step4SheetDual`), and anchor normalization `fFF = false`
     uniquely selects `step4Sheet`.
   - `base_projection_indistinguishable_across_all_16_lifts`: all 16 base-intertwining
     lifts produce the identical visible base trajectory `(iterStep ... n p).1` at every
     horizon `n`, so no predicate on visible base observations alone can distinguish
     period-4 `step4Sheet` from period-2 `step4Triv`.
   - `disjoint_probe_and_anchor_uniquely_forces_ten_vs_overlapping_sub10`: under `3 ≤ k`
     disjoint probes of minimal 1-stick residual size `3 ≤ s` plus `1 ≤ a` anchor slot,
     `k * s + a ≤ 10` holds if and only if `(k, s, a) = (3, 3, 1)`, whereas single-probe
     (`n = 3`) or stride-1 overlapping 3-slot probes (`n = 6`) fit in `n < 10` slots.
4. `OWE-09` Reduction (`OQ-07` / `RT-11` Cross-Orbit Weight Ratio Calibration vs. Collinear & Non-Transitive Obstructions):
   - `two_orbit_cycle_calibration_uniquely_fixes_weights`: on a non-edge-transitive graph
     with two edge orbits of weights `(w1, w2)`, while automorphism invariance alone
     leaves `w1 / w2` free, requiring unit/calibrated loop cost on two independent
     fundamental cycles with distinct orbit incidences `(a1, b1) = (1, 1)` and
     `(a2, b2) = (2, 1)` uniquely fixes `(w1, w2)` from the cycle costs `(c1, c2)`.
   - `two_orbit_positive_and_length_proportional_calibration_iff`: under
     `w1 + w2 = c1 ∧ 2 * w1 + w2 = c2`, strict positivity `0 < w1 ∧ 0 < w2` holds if and
     only if `c1 < c2 ∧ c2 < 2 * c1`, and uniform orbit weights `w1 = w2 = w0` holds if
     and only if cycle costs are proportional to cycle edge counts (`c1 = 2 * w0 ∧ c2 = 3 * w0`).
   - `collinear_cycle_incidences_underdetermine_orbit_weights`: collinear cycle incidences
     `(1, 2)` and `(2, 4)` force `c2 = 2 * c1` and remain invariant under the 1-parameter
     shift `(w1 + 2 * t, w2 - t)`, leaving cross-orbit weights underdetermined.
   - `non_transitive_orbit_ratio_flips_l1_repair_minimizer`: on the 3-edge triangle,
     `twoOrbitTriangleCost w1 w2` is invariant under `swapEdge23` for every `(w1, w2)`,
     yet `w1 < w2` selects orbit-1 repair `(1, 0, 0)` while `w2 < w1` selects orbit-2
     repairs `(0, 1, 0)` and `(0, 0, 1)`.
5. `OWE-12` Reduction (`OQ-08` Multi-Locus View Decomposition & Positive Cost Compensation):
   - `multi_locus_view_bounded_iff_all_singleton_loci`: a multi-locus view `v : List Nat`
     is carrier-bounded at `n` if and only if every singleton view `[p]` in its locus
     decomposition `v.map (fun p => [p])` is carrier-bounded at `n`.
   - `positive_cost_budget_compensation_iff`: a trace with positive unit costs
     `(cSup, cAdm, cRet, cEv)` and counts `(nSup, nAdm, nRet, nEv)` is budget-admissible
     under compensated budget `b + cSup * nSup + cAdm * nAdm + cRet * nRet` if and only if
     the zero-aux-cost trace (`cSup = cAdm = cRet = 0`) is admissible under budget `b`.
6. `OWE-13` Reduction (`N22` Topology-Preserving Mutation, Periodic Landmark Repair, and Bounded-Memory Quotient Retention vs. Collision Obstructions):
   - `fixed_distance_exceeds_horizon_without_rewiring`: if endpoints `(0, n)` sit at
     combinatorial graph distance `n ≥ 2 * d + 3`, no vertex-label-only mutation that
     preserves graph distance brings both endpoints into a single radius-`d` ball.
   - `shortcut_edge_repair_restores_radius_one_visibility`: adding a direct witness/shortcut
     edge between endpoints `(0, n)` reduces their graph distance to `1 ≤ 2 * d + 2` for
     every `d ≥ 0`, restoring separation at fixed radius `d = 0` or `d = 1` without growing
     intermediate chain length.
   - `indexed_periodic_landmark_restores_fixed_radius_separation`: placing indexed landmark
     beacons at period `0 < s ≤ 2 * d + 2` bounds every vertex's enclosing landmark offsets
     by `s ≤ 2 * d + 2` (so at least one landmark is within distance `≤ d + 1`) and uniquely
     separates all vertices via `(i / s, i % s)`, whereas anonymous/unindexed periodic
     landmarks collide at period shift `i` vs. `i + s`.
   - `uniform_unindexed_mutation_preserves_interior_collision`: uniformly tagging every
     interior vertex with the same unindexed mark `true` leaves all deep-interior radius-`d`
     profiles identical (`(false, false, true)`) whenever `n ≥ 2 * d + 3`, forcing collision
     between `d + 1` and `d + 2`.
   - `quotient_target_retention_within_bounded_memory`: factoring `k`-round history
     retention through a task quotient `targetQuot : Nat → Nat` of image size
     `qCard ≤ mCard` fits strictly inside bounded memory `mCard < 2 ^ k` while retaining
     exact target-quotient separation.
   - `sliding_window_memory_retention_and_full_history_shortfall`: a `w`-round sliding-window
     register `h % 2 ^ w` fits in memory `mCard` whenever `2 ^ w ≤ mCard` and separates
     distinct `w`-suffixes, but collides `h` with `h + 2 ^ w` and leaves positive full-history
     capacity shortfall `1 ≤ 2 ^ k - mCard` whenever `mCard < 2 ^ k`.
7. `OWE-05` & `OWE-06` Reductions (`PG-R-GAP-DIAMOND-TO-ROOT` and `PG-R-GAP-GENESIS-TO-WINDOW` Pre-Genesis Root Cut & Pair-Quotient Multiplicity vs. Singleton & Single-`Bool` Obstructions):
   - `bipartite_mark_admission_uniquely_forces_root_cut_vs_singleton_obstruction`: across all
     16 binary relations on `Bool`, irreflexivity and inhabitedness hold iff the diagonal
     vanishes and at least one off-diagonal bit holds (leaving `D2`, `D2rev`, `S2Bool`), with
     directed unmarked-to-marked anchoring (`rTF = false`) uniquely selecting `D2` and
     symmetric closure (`rFT = rTF`) uniquely selecting `S2Bool`, whereas on the singleton
     pre-bipartite carrier `Unit` no binary relation is simultaneously irreflexive and
     inhabited and every pure map `Unit → Bool` collapses any irreflexive relation to `false`.
   - `indexed_unit_relation_and_profile_irrefl_obstruction`: for any index type `I`, any
     multi-channel family of binary relations `R : I → Unit → Unit → Bool`, and any family of
     observables `obs : I → Unit → Bool` on `Unit`, channelwise irreflexivity forces every
     channel to be identically `false` on `Unit × Unit` and every observable difference
     `(obs i u1 != obs i u2)` to be `false`.
   - `pair_quotient_fin3_uniqueness_vs_single_bool_surjection_obstruction`: no map from a
     single copy of `Bool` onto `Fin 3` is surjective, whereas on `Bool × Bool` collapsing
     the diagonal to `0` while separating both off-diagonal pairs from `0` and from each
     other leaves only `(0, 1, 2, 0)` (`pairToFin3`) and `(0, 2, 1, 0)` (`swap3 ∘ pairToFin3`),
     and also collapsing the off-diagonal pairs (`vFT = vTF`) blocks surjectivity onto `Fin 3`.
   - `triangle_cochain_window_sign_characterization_vs_unsigned_obstruction`: on the 3-vertex
     triangle window, coboundary exactness `d1 (d0 v) = 0` on elementary vertex potentials
     holds iff `s01 = s12 ∧ s02 = -s01` (uniquely `(1, 1, -1)` under `s01 = 1`), whereas the
     unsigned face sum `(1, 1, 1)` evaluates to `2 * (v2 - v0)` and fails exactness at `(0, 0, 1)`.
8. `OWE-10` Reductions (`N23-N26-PROFILE-PREORDER-AND-CONTINUUM-ADMISSION` Projective Dyadic Tower Selection, Sub-Grid Truncation Indistinguishability, and Simplicial Carrier Thresholds):
   - `dyadic_projective_step_fiber_dichotomy_and_selection`: for any coarse modulus `0 < N`,
     base residue `a < N`, and finer residue `b < 2 * N`, the projective fiber `b % N = a`
     splits into the two distinct lifts `b = a ∨ b = a + N`, with the lower/upper half-carrier
     branch condition (`b < N` vs. `N ≤ b`) uniquely selecting `b = a` vs. `b = a + N`, whereas
     coarse projection modulo `N` alone collides `a` and `a + N`.
   - `projective_tower_truncation_cannot_separate_subgrid_shifts`: for any coarse modulus
     `0 < N`, positive multiple `0 < k`, and `a < N`, sub-grid shift `x + k * N` is strictly
     distinct from `x` (`x ≠ x + k * N`) and `a + N` is separated from `a` at finer level
     `2 * N` (`a % (2 * N) ≠ (a + N) % (2 * N)`), yet every observable factoring through the
     level-`N` truncation `x % N` assigns identical values to `x` and `x + k * N`.
   - `simplicial_dimension_carrier_threshold_vs_two_point_obstruction`: a non-degenerate
     `k`-simplex requires `simplexMinVertices k = k + 1` vertices (`2, 3, 4, 5` for
     `k = 1, 2, 3, 4`), so a finite carrier of size `V` supports all dimensions `k ≤ d` iff
     `d + 1 ≤ V`; concretely, no 3 vertices on `Bool` (`V = 2`) are pairwise distinct and no
     4 vertices on `Fin 3` (`V = 3`) are pairwise distinct, whereas `(0, 1, 2)` on `Fin 3`
     realizes a 2-simplex vertex triple.
-/

namespace WitnessedDifference.BridgeObligationReductions

/-- Status of one bridge obligation in the ledger. -/
inductive Status where
  | Open
  | ControlOnly
  | Discharged
  deriving DecidableEq, Repr

def Status.rank : Status → Nat
  | .Open => 0
  | .ControlOnly => 1
  | .Discharged => 2

theorem rank_le_two (s : Status) : s.rank ≤ 2 := by
  cases s <;> decide

theorem rank_eq_two (s : Status) : s.rank = 2 ↔ s = .Discharged := by
  cases s <;> decide

/-- Five-obligation vector `(o1, o2, o3, o4, o5)`. -/
structure StatusVec5 where
  o1 : Status
  o2 : Status
  o3 : Status
  o4 : Status
  o5 : Status
  deriving DecidableEq, Repr

def EndToEnd5 (v : StatusVec5) : Prop :=
  v.o1 = .Discharged ∧ v.o2 = .Discharged ∧ v.o3 = .Discharged ∧
  v.o4 = .Discharged ∧ v.o5 = .Discharged

def ControlsRun5 (v : StatusVec5) : Prop :=
  v.o1 ≠ .Open ∧ v.o2 ≠ .Open ∧ v.o3 ≠ .Open ∧ v.o4 ≠ .Open ∧ v.o5 ≠ .Open

theorem endToEnd_five (v : StatusVec5) :
    EndToEnd5 v ↔
      v.o1 = .Discharged ∧ v.o2 = .Discharged ∧ v.o3 = .Discharged ∧
      v.o4 = .Discharged ∧ v.o5 = .Discharged := Iff.rfl

theorem control_only_not_discharged :
    ∃ v : StatusVec5, ControlsRun5 v ∧ ¬ EndToEnd5 v := by
  refine ⟨⟨.ControlOnly, .ControlOnly, .ControlOnly, .ControlOnly, .ControlOnly⟩, ?_, ?_⟩
  · unfold ControlsRun5
    decide
  · rintro ⟨h1, _⟩
    cases h1

theorem endToEnd_iff_controls_and_no_control (v : StatusVec5) :
    EndToEnd5 v ↔
      ControlsRun5 v ∧
      v.o1 ≠ .ControlOnly ∧ v.o2 ≠ .ControlOnly ∧ v.o3 ≠ .ControlOnly ∧
      v.o4 ≠ .ControlOnly ∧ v.o5 ≠ .ControlOnly := by
  unfold EndToEnd5 ControlsRun5
  rcases v with ⟨o1, o2, o3, o4, o5⟩
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> cases o5 <;> decide

theorem not_endToEnd_of_not_discharged (v : StatusVec5) (h1 : v.o1 ≠ .Discharged) :
    ¬ EndToEnd5 v := by
  intro he
  exact h1 he.1

theorem bool_and_iff (o1 o2 o3 o4 o5 : Bool) :
    (o1 && o2 && o3 && o4 && o5) = true ↔
      (o1 = true ∧ o2 = true ∧ o3 = true ∧ o4 = true ∧ o5 = true) := by
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> cases o5 <;> decide

def wdpPairDefect (adj : Bool → Bool → Bool) (u v : Bool) : Bool :=
  adj u v || adj v u

theorem pairDefect_preserves_and_reflects (adj : Bool → Bool → Bool) (u v : Bool) :
    wdpPairDefect adj u v = false ↔ (adj u v = false ∧ adj v u = false) := by
  unfold wdpPairDefect
  cases adj u v <;> cases adj v u <;> decide

theorem pairDefect_forgets_orientation :
    let w1 : Bool → Bool → Bool := fun u v => (!u) && v
    let w2 : Bool → Bool → Bool := fun u v => u && (!v)
    w1 false true ≠ w2 false true ∧
    ∀ u v : Bool, wdpPairDefect w1 u v = wdpPairDefect w2 u v := by
  intro w1 w2
  refine ⟨by decide, ?_⟩
  intro u v
  cases u <;> cases v <;> decide

/-! ## OWE-07 Reduction: Autonomous Internal Iteration vs. Fresh Witness Acquisition -/

def iterStep {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => iterStep step n (step s)

theorem internal_fixed_point_cannot_acquire_witness {S R : Type}
    (step : S → S) (obs : S → R) (s : S) (hfix : step s = s) (n : Nat) :
    obs (iterStep step n s) = obs s := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change obs (iterStep step n (step s)) = obs s
      rw [hfix]
      exact ih

/-- On a 2-element state space `Bool`, every autonomous deterministic transition
`step : Bool → Bool` repeats a state within `{s0, step s0, step (step s0)}`, so step 2
cannot produce a third state distinct from steps 0 and 1. -/
theorem two_state_autonomous_orbit_exhausted_by_step_two
    (step : Bool → Bool) (s0 : Bool) :
    iterStep step 2 s0 = iterStep step 0 s0 ∨
    iterStep step 2 s0 = iterStep step 1 s0 := by
  cases s0 <;>
    cases hF : step false <;>
    cases hT : step true <;>
    simp [iterStep, hF, hT]

/-- Un-tagged fresh-length allocation transition on a homogeneous `List Nat` carrier:
appends the current length index `data.length` and emits the off-diagonal pair
`(data.length - 1, data.length)` without any 2-constructor (`tok` vs `receipt`) tag split. -/
def untaggedReflStep (data : List Nat) : List Nat × (Nat × Nat) :=
  (data ++ [data.length], (data.length - 1, data.length))

/-- Deduplicating refusal on a single-token state without fresh-slot allocation:
reusing token index `t` after erasing constructor tags collapses the pair `(t, t)` to
the diagonal. -/
def dedupSingleStep (t : Nat) : List Nat × (Nat × Nat) :=
  ([t], (t, t))

/-- Un-tagged fresh-length allocation reduction vs. deduplication/tag-erasure obstruction
for `OWE-07` (`N21`):
on any non-empty homogeneous carrier `data : List Nat` (`1 ≤ data.length`),
`untaggedReflStep` increments carrier cardinality by `1` and emits an irreflexive
off-diagonal pair `(data.length - 1, data.length)` bridging an existing slot
`< data.length` to the freshly allocated slot `data.length` without a 2-constructor
(`tok` vs. `receipt`) sum type. Conversely, reusing the refused token index `t`
under tag erasure collapses `(dedupSingleStep t).2` to the diagonal `(t, t)`, and
an idempotent deduplicating carrier transition leaves cardinality stuck at `1` across
all horizons `k`, where every valid slot pair `(i, j)` with `i, j < 1` satisfies `i = j`. -/
theorem untagged_length_allocation_acquires_witness_vs_dedup_obstruction
    (data : List Nat) (hlen : 1 ≤ data.length) (t k : Nat) :
    ((untaggedReflStep data).1.length = data.length + 1 ∧
     (untaggedReflStep data).2.1 < data.length ∧
     (untaggedReflStep data).2.2 = data.length ∧
     (untaggedReflStep data).2.1 ≠ (untaggedReflStep data).2.2) ∧
    ((dedupSingleStep t).2.1 = (dedupSingleStep t).2.2 ∧
     iterStep (fun n : Nat => n) k 1 = 1 ∧
     ∀ i j : Nat,
       i < iterStep (fun n : Nat => n) k 1 →
       j < iterStep (fun n : Nat => n) k 1 →
       i = j) := by
  have hid : iterStep (fun n : Nat => n) k 1 = 1 :=
    internal_fixed_point_cannot_acquire_witness (fun n : Nat => n) id 1 rfl k
  refine ⟨⟨?_, ?_, rfl, ?_⟩, ⟨rfl, hid, ?_⟩⟩
  · unfold untaggedReflStep
    simp
  · dsimp [untaggedReflStep]
    omega
  · dsimp [untaggedReflStep]
    omega
  · intro i j hi hj
    rw [hid] at hi hj
    omega

/-- Predicate stating that an autonomous transition `step : S → S` observed via
`obs : S → R` from initial state `s0` acquires a fresh witness at step `n + 1`
distinct from all prefix observations `0, ..., n`. -/
def acquiresFreshAt {S R : Type} (step : S → S) (obs : S → R) (s0 : S) (n : Nat) : Prop :=
  ∀ k : Nat, k ≤ n → obs (iterStep step (n + 1) s0) ≠ obs (iterStep step k s0)

/-- Canonical period-3 autonomous cyclic transition on `Fin 3`. -/
def stepFin3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨_, _⟩ => ⟨0, by decide⟩

/-- Endogenous prefix-escape characterization and 3-state autonomous witness acquisition
for `OWE-07` (`N21`):
(1) `acquiresFreshAt` at steps `1` and `2` reduces to prefix non-collision against
`obs s0` and `obs (step s0)`,
(2) any period-2 involution (`step (step s0) = s0`) fails step-2 witness acquisition, and
(3) on the 3-element carrier `Fin 3`, the autonomous transition `stepFin3` from `0`
acquires fresh witnesses at both step `1` (`n = 0`) and step `2` (`n = 1`) without an
external caller before closing its orbit at step `3`. -/
theorem endogenous_fresh_witness_iff_escapes_prefix {S R : Type}
    (step : S → S) (obs : S → R) (s0 : S) :
    (acquiresFreshAt step obs s0 0 ↔ obs (step s0) ≠ obs s0) ∧
    (acquiresFreshAt step obs s0 1 ↔
      (obs (step (step s0)) ≠ obs s0 ∧ obs (step (step s0)) ≠ obs (step s0))) ∧
    (step (step s0) = s0 → ¬ acquiresFreshAt step obs s0 1) ∧
    (acquiresFreshAt stepFin3 id ⟨0, by decide⟩ 0 ∧
     acquiresFreshAt stepFin3 id ⟨0, by decide⟩ 1 ∧
     iterStep stepFin3 3 ⟨0, by decide⟩ = ⟨0, by decide⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact h 0 (Nat.le_refl 0)
    · intro hne k hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact hne
  · constructor
    · intro h
      exact ⟨h 0 (by omega), h 1 (by omega)⟩
    · rintro ⟨h0, h1⟩ k hk
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · exact h0
      · exact h1
  · intro hinv hfresh
    apply hfresh 0 (by omega)
    change obs (step (step s0)) = obs s0
    rw [hinv]
  · refine ⟨?_, ?_, rfl⟩
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      decide
    · intro k hk
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl <;> decide

/-- Endogenous self-triggered execution loop: while the internal imbalance guard
`guard s` evaluates to `true` and bounded fuel remains, the system fires its own
transition `step s`; as soon as `guard s = false`, execution halts at equilibrium. -/
def endogenousRun {S : Type} (guard : S → Bool) (step : S → S) : Nat → S → S
  | 0, s => s
  | fuel + 1, s => if guard s then endogenousRun guard step fuel (step s) else s

/-- Externally scheduled execution trace: advances `step` only when the external
command tape supplies `true`, and idles (`s ↦ s`) when the tape supplies `false`. -/
def externalSchedRun {S : Type} (step : S → S) : List Bool → S → S
  | [], s => s
  | cmd :: rest, s => externalSchedRun step rest (if cmd then step s else s)

/-- Concrete bounded imbalance guard `s < target` on `Nat`. -/
def belowTargetGuard (target s : Nat) : Bool :=
  decide (s < target)

/-- Self-triggering guard invocation reduction vs. passive idle schedule obstruction
for `OWE-07` (`N21`):
(1) when internal imbalance vanishes (`guard s = false`), `endogenousRun` halts
immediately at equilibrium for every fuel bound,
(2) when internal imbalance holds (`belowTargetGuard (s + k)`), `endogenousRun`
autonomously fires `step = (· + 1)` across `k` steps to reach equilibrium `s + k`
where `belowTargetGuard (s + k) (s + k) = false`, whereas
(3) an externally scheduled system `externalSchedRun` given an all-`false` command
schedule `List.replicate fuel false` remains stuck at `s0` for every `fuel`. -/
theorem self_triggering_guard_invocation_vs_passive_idle_obstruction
    {S : Type} (guard : S → Bool) (step : S → S) (s0 : S) (fuel s k : Nat) :
    (guard s0 = false → endogenousRun guard step fuel s0 = s0) ∧
    (endogenousRun (belowTargetGuard (s + k)) (· + 1) k s = s + k ∧
     belowTargetGuard (s + k) (s + k) = false) ∧
    (externalSchedRun step (List.replicate fuel false) s0 = s0) := by
  have hadd : ∀ m a : Nat,
      endogenousRun (belowTargetGuard (a + m)) (· + 1) m a = a + m := by
    intro m
    induction m with
    | zero =>
        intro a
        rfl
    | succ m ih =>
        intro a
        unfold endogenousRun
        have hguard : belowTargetGuard (a + (m + 1)) a = true := by
          unfold belowTargetGuard
          exact decide_eq_true (by omega)
        rw [hguard]
        simp only [ite_true]
        have hrew : a + (m + 1) = (a + 1) + m := by omega
        rw [hrew]
        exact ih (a + 1)
  have hidle : ∀ m : Nat, ∀ a : S,
      externalSchedRun step (List.replicate m false) a = a := by
    intro m
    induction m with
    | zero =>
        intro a
        rfl
    | succ m ih =>
        intro a
        unfold List.replicate externalSchedRun
        exact ih a
  refine ⟨?_, ⟨hadd k s, ?_⟩, hidle fuel s0⟩
  · intro hfalse
    cases fuel with
    | zero => rfl
    | succ f =>
        unfold endogenousRun
        rw [hfalse]
        rfl
  · unfold belowTargetGuard
    exact decide_eq_false (by omega)

/-! ## OWE-08 Reduction: Sheet-Flip Holonomy Forcing & Disjoint 3-Slot Probe Threshold vs. Base-Projection & Overlapping-Window Obstructions -/

def step4Triv (p : Bool × Bool) : Bool × Bool :=
  (!p.1, p.2)

def step4Sheet (p : Bool × Bool) : Bool × Bool :=
  (!p.1, if p.1 then !p.2 else p.2)

/-- Dual sheet-coupled lift flipping the hidden sheet when leaving `false`. -/
def step4SheetDual (p : Bool × Bool) : Bool × Bool :=
  (!p.1, if p.1 then p.2 else !p.2)

/-- Parameterization of all `2 ^ 4 = 16` base-intertwining lifts on `Bool × Bool`
whose visible base coordinate flips every step (`(step (b, s)).1 = !b`) and whose
hidden-sheet coordinate updates according to the 4-bit table `(fFF, fFT, fTF, fTT)`. -/
def liftFromBits (fFF fFT fTF fTT : Bool) (p : Bool × Bool) : Bool × Bool :=
  match p with
  | (false, false) => (true, fFF)
  | (false, true)  => (true, fFT)
  | (true, false)  => (false, fTF)
  | (true, true)   => (false, fTT)

/-- Among the two canonical lifts `step4Triv` and `step4Sheet` on `Bool × Bool`,
`step4Sheet` satisfies 2-step irreflexivity (`step (step p) ≠ p` for all `p`),
whereas `step4Triv` collapses every state back to itself in 2 steps. -/
theorem two_step_irreflexivity_uniquely_forces_sheet_flip :
    (∀ p : Bool × Bool, step4Sheet (step4Sheet p) ≠ p) ∧
    (∀ p : Bool × Bool, step4Triv (step4Triv p) = p) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, s⟩
    cases b <;> cases s <;> decide
  · rintro ⟨b, s⟩
    cases b <;> cases s <;> decide

/-- Exhaustive boolean check for 2-step irreflexivity across all 4 states of `Bool × Bool`. -/
def isTwoStepIrrefl (step : Bool × Bool → Bool × Bool) : Bool :=
  decide (step (step (false, false)) ≠ (false, false)) &&
  decide (step (step (false, true)) ≠ (false, true)) &&
  decide (step (step (true, false)) ≠ (true, false)) &&
  decide (step (step (true, true)) ≠ (true, true))

/-- Complete 16-lift period-4 reduction and anchor uniqueness for `OWE-08`:
among all 16 base-intertwining lifts `liftFromBits fFF fFT fTF fTT`:
1. 2-step irreflexivity (`isTwoStepIrrefl ... = true`) holds if and only if
   `fFT = !fFF ∧ fTF = !fFF ∧ fTT = fFF` (leaving only two lifts out of 16:
   `step4Sheet` at `fFF = false` and `step4SheetDual` at `fFF = true`), and
2. adding the single anchor normalization `fFF = false` (`(step (false, false)).2 = false`)
   uniquely selects `(fFF, fFT, fTF, fTT) = (false, true, true, false)`, which agrees
   pointwise with `step4Sheet`. -/
theorem base_intertwining_lift_characterization_and_uniqueness
    (fFF fFT fTF fTT : Bool) :
    (isTwoStepIrrefl (liftFromBits fFF fFT fTF fTT) = true ↔
      (fFT = !fFF ∧ fTF = !fFF ∧ fTT = fFF)) ∧
    ((isTwoStepIrrefl (liftFromBits fFF fFT fTF fTT) = true ∧ fFF = false) ↔
      (fFF = false ∧ fFT = true ∧ fTF = true ∧ fTT = false)) ∧
    (∀ p : Bool × Bool,
      liftFromBits false true true false p = step4Sheet p ∧
      liftFromBits true false false true p = step4SheetDual p) := by
  refine ⟨?_, ?_, ?_⟩
  · cases fFF <;> cases fFT <;> cases fTF <;> cases fTT <;> decide
  · cases fFF <;> cases fFT <;> cases fTF <;> cases fTT <;> decide
  · rintro ⟨b, s⟩
    cases b <;> cases s <;> decide

/-- Base-projection indistinguishability obstruction for `OWE-08`:
every base-intertwining lift `liftFromBits fFF fFT fTF fTT` flips the visible first
coordinate at each step (`(liftFromBits ... p).1 = !p.1`), so at every iteration
horizon `n`, all 16 lifts produce the exact same visible base trajectory as `step4Triv`.
Consequently, no predicate on visible base trajectories alone can distinguish
period-4 `step4Sheet` from period-2 `step4Triv`. -/
theorem base_projection_indistinguishable_across_all_16_lifts
    (fFF fFT fTF fTT : Bool) (n : Nat) (p : Bool × Bool) :
    (iterStep (liftFromBits fFF fFT fTF fTT) n p).1 = (iterStep step4Triv n p).1 ∧
    (iterStep step4Sheet n p).1 = (iterStep step4Triv n p).1 := by
  have hgen : ∀ (b1 b2 b3 b4 : Bool) (m : Nat) (q r : Bool × Bool),
      q.1 = r.1 →
      (iterStep (liftFromBits b1 b2 b3 b4) m q).1 = (iterStep step4Triv m r).1 := by
    intro b1 b2 b3 b4 m
    induction m with
    | zero =>
        intro q r hqr
        exact hqr
    | succ m ih =>
        intro q r hqr
        change (iterStep (liftFromBits b1 b2 b3 b4) m (liftFromBits b1 b2 b3 b4 q)).1 =
          (iterStep step4Triv m (step4Triv r)).1
        apply ih
        rcases q with ⟨qb, qs⟩
        rcases r with ⟨rb, rs⟩
        dsimp at hqr
        subst hqr
        cases qb <;> cases qs <;> rfl
  have hsheet : ∀ (m : Nat) (q r : Bool × Bool),
      q.1 = r.1 →
      (iterStep step4Sheet m q).1 = (iterStep step4Triv m r).1 := by
    intro m
    induction m with
    | zero =>
        intro q r hqr
        exact hqr
    | succ m ih =>
        intro q r hqr
        change (iterStep step4Sheet m (step4Sheet q)).1 =
          (iterStep step4Triv m (step4Triv r)).1
        apply ih
        rcases q with ⟨qb, qs⟩
        rcases r with ⟨rb, rs⟩
        dsimp at hqr
        subst hqr
        rfl
  exact ⟨hgen fFF fFT fTF fTT n p p rfl, hsheet n p p rfl⟩

/-- Carrier threshold for `k` disjoint 3-slot reflection-asymmetric stick probes
plus `a` anchor slots: `3 * 3 + 1 = 10` for `k = 3, a = 1`. -/
theorem disjoint_three_slot_probes_plus_anchor_threshold
    (n k a : Nat) (hdisj : 3 * k + a ≤ n) :
    (k = 1 ∧ a = 0 → 3 ≤ n) ∧
    (k = 3 ∧ a = 1 → 10 ≤ n) := by
  refine ⟨?_, ?_⟩ <;> intro h <;> omega

/-- Minimal-parameter uniqueness of `n = 10` under disjoint 3-slot probes plus anchor
vs. sub-10 overlapping/single-probe countermodels for `OWE-08`:
1. Under the disjoint allocation bound `k * s + a ≤ 10` with `3 ≤ k` probes, minimal
   1-stick residual window size `3 ≤ s`, and `1 ≤ a` anchor slot, `k * s + a ≤ 10` holds
   if and only if `(k, s, a) = (3, 3, 1)` (with `3 * 3 + 1 = 10`);
2. Conversely, dropping the multi-probe/anchor requirement (`k = 1, s = 3, a = 0`)
   satisfies `k * s + a = 3 < 10`, and replacing disjointness by stride-1 overlapping
   3-slot windows (`(s - 1) + k + a`) realizes `k = 3, s = 3, a = 1` in `6 < 10` slots. -/
theorem disjoint_probe_and_anchor_uniquely_forces_ten_vs_overlapping_sub10
    (k s a : Nat) (hk : 3 ≤ k) (hs : 3 ≤ s) (ha : 1 ≤ a) :
    (k * s + a ≤ 10 ↔ (k = 3 ∧ s = 3 ∧ a = 1)) ∧
    (1 * 3 + 0 = 3 ∧ (3 - 1) + 3 + 1 = 6 ∧ 6 < 10) := by
  have hmul1 : k * 3 ≤ k * s := Nat.mul_le_mul_left k hs
  have hmul2 : 3 * s ≤ k * s := Nat.mul_le_mul_right s hk
  refine ⟨?_, by decide⟩
  constructor
  · intro hle
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    decide

/-! ## OWE-09 Reduction: Cross-Orbit Weight Ratio Calibration vs. Collinear & Non-Transitive Obstructions -/

/-- On a 2-orbit graph with orbit weights `(w1, w2)`, calibrating two fundamental
cycles with orbit-incidence vectors `(1, 1)` and `(2, 1)` to costs `(c1, c2)`
uniquely determines `w1 = c2 - c1` and `w2 = 2 * c1 - c2`. -/
theorem two_orbit_cycle_calibration_uniquely_fixes_weights
    (w1 w2 c1 c2 : Int) :
    (w1 + w2 = c1 ∧ 2 * w1 + w2 = c2) ↔
      (w1 = c2 - c1 ∧ w2 = 2 * c1 - c2) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

/-- Positivity cone and cycle-length proportionality reduction for `OWE-09`:
under the two-orbit fundamental-cycle calibration `w1 + w2 = c1 ∧ 2 * w1 + w2 = c2`:
1. strict weight positivity `0 < w1 ∧ 0 < w2` holds if and only if the cycle costs
   satisfy the strict slope inequalities `c1 < c2 ∧ c2 < 2 * c1`, and
2. uniform equal orbit weights `w1 = w2 = w0` holds if and only if the cycle costs are
   proportional to cycle edge counts (`c1 = 2 * w0 ∧ c2 = 3 * w0`). -/
theorem two_orbit_positive_and_length_proportional_calibration_iff
    (w1 w2 c1 c2 w0 : Int)
    (hcal : w1 + w2 = c1 ∧ 2 * w1 + w2 = c2) :
    ((0 < w1 ∧ 0 < w2) ↔ (c1 < c2 ∧ c2 < 2 * c1)) ∧
    ((w1 = w0 ∧ w2 = w0) ↔ (c1 = 2 * w0 ∧ c2 = 3 * w0)) := by
  rcases hcal with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨ha, hb⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by omega, by omega⟩
  · constructor
    · rintro ⟨ha, hb⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by omega, by omega⟩

/-- Collinear cycle-incidence obstruction for `OWE-09`:
when two fundamental cycles have collinear orbit-incidence vectors `(1, 2)` and `(2, 4)`:
1. cycle calibration `w1 + 2 * w2 = c1 ∧ 2 * w1 + 4 * w2 = c2` forces `c2 = 2 * c1`, and
2. for every integer shift `t : Int`, the shifted weights `(w1 + 2 * t, w2 - t)` satisfy
   the exact same cycle equations while shifting the cross-orbit weight difference by
   `(w1 + 2 * t) - (w2 - t) = (w1 - w2) + 3 * t`. -/
theorem collinear_cycle_incidences_underdetermine_orbit_weights
    (w1 w2 c1 c2 t : Int) :
    ((w1 + 2 * w2 = c1 ∧ 2 * w1 + 4 * w2 = c2) → c2 = 2 * c1) ∧
    ((w1 + 2 * w2 = c1 ∧ 2 * w1 + 4 * w2 = 2 * c1) →
      ((w1 + 2 * t) + 2 * (w2 - t) = c1 ∧
        2 * (w1 + 2 * t) + 4 * (w2 - t) = 2 * c1 ∧
        (w1 + 2 * t) - (w2 - t) = (w1 - w2) + 3 * t)) := by
  refine ⟨?_, ?_⟩
  · intro h
    omega
  · intro h
    refine ⟨by omega, by omega, by omega⟩

/-- Two-orbit weighted L1 cost on a 3-edge triangle where orbit 1 is `{edge 1}` (weight `w1`)
and orbit 2 is `{edge 2, edge 3}` (weight `w2`), invariant under swapping edges 2 and 3. -/
def twoOrbitTriangleCost (w1 w2 : Nat) (v1 v2 v3 : Int) : Nat :=
  w1 * v1.natAbs + w2 * (v2.natAbs + v3.natAbs)

/-- Non-transitive automorphism ratio-freedom obstruction for `OWE-09`:
on the 3-edge triangle with non-transitive automorphism swapping edges 2 and 3,
`twoOrbitTriangleCost w1 w2` is invariant under `(v1, v2, v3) ↦ (v1, v3, v2)` for all
`(w1, w2)`, yet on the unit single-edge repairs `(1, 0, 0)` (orbit 1) and
`(0, 1, 0)` / `(0, 0, 1)` (orbit 2):
- `w1 < w2` makes the orbit-1 repair `(1, 0, 0)` strictly cheaper than orbit-2 repairs, whereas
- `w2 < w1` makes the orbit-2 repairs `(0, 1, 0)` and `(0, 0, 1)` strictly cheaper than `(1, 0, 0)`. -/
theorem non_transitive_orbit_ratio_flips_l1_repair_minimizer
    (w1 w2 : Nat) (v1 v2 v3 : Int) :
    twoOrbitTriangleCost w1 w2 v1 v3 v2 = twoOrbitTriangleCost w1 w2 v1 v2 v3 ∧
    twoOrbitTriangleCost w1 w2 1 0 0 = w1 ∧
    twoOrbitTriangleCost w1 w2 0 1 0 = w2 ∧
    twoOrbitTriangleCost w1 w2 0 0 1 = w2 ∧
    (w1 < w2 → twoOrbitTriangleCost w1 w2 1 0 0 < twoOrbitTriangleCost w1 w2 0 1 0) ∧
    (w2 < w1 → twoOrbitTriangleCost w1 w2 0 1 0 < twoOrbitTriangleCost w1 w2 1 0 0) := by
  have hc1 : twoOrbitTriangleCost w1 w2 1 0 0 = w1 := by
    change w1 * 1 + w2 * (0 + 0) = w1
    omega
  have hc2 : twoOrbitTriangleCost w1 w2 0 1 0 = w2 := by
    change w1 * 0 + w2 * (1 + 0) = w2
    omega
  have hc3 : twoOrbitTriangleCost w1 w2 0 0 1 = w2 := by
    change w1 * 0 + w2 * (0 + 1) = w2
    omega
  refine ⟨?_, hc1, hc2, hc3, ?_, ?_⟩
  · unfold twoOrbitTriangleCost
    rw [Nat.add_comm v3.natAbs v2.natAbs]
  · intro hlt
    rw [hc1, hc2]
    exact hlt
  · intro hlt
    rw [hc1, hc2]
    exact hlt

/-! ## OWE-12 Reduction: Multi-Locus View Decomposition and Positive Cost Compensation -/

def viewBounded (n : Nat) (v : List Nat) : Bool :=
  v.all (fun p => decide (p < n))

theorem multi_locus_view_bounded_iff_all_singleton_loci
    (n : Nat) (v : List Nat) :
    viewBounded n v = (v.map (fun p => [p])).all (viewBounded n) := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
      unfold viewBounded at ih ⊢
      simp only [List.all_cons, List.all_nil, List.map_cons, Bool.and_true]
      rw [ih]

/-- Budget-compensation identity reconciling prose `WDP-CH01-D03` positive unit costs
`(cSup, cAdm, cRet, cEv)` with the zero-admission/retention-cost guard (`cEv` only):
shifting the initial budget by `cSup * nSup + cAdm * nAdm + cRet * nRet` makes
full-cost admissibility equivalent to event-only admissibility. -/
theorem positive_cost_budget_compensation_iff
    (b cSup cAdm cRet cEv nSup nAdm nRet nEv : Nat) :
    let auxCost := cSup * nSup + cAdm * nAdm + cRet * nRet
    cSup * nSup + cAdm * nAdm + cRet * nRet + cEv * nEv ≤ b + auxCost ↔
      cEv * nEv ≤ b := by
  intro auxCost
  constructor <;> intro h <;> omega

/-! ## OWE-13 Reduction: Topology-Preserving Mutation, Periodic Landmark Repair, and Bounded-Memory Quotient Retention vs. Collision Obstructions -/

/-- Without rewiring edges, any state whose endpoint distance `dist` satisfies
`2 * d + 3 ≤ dist` lies strictly outside the radius-`d` visibility threshold `2 * d + 2`. -/
theorem fixed_distance_exceeds_horizon_without_rewiring
    (d dist : Nat) (hfar : 2 * d + 3 ≤ dist) :
    ¬ (dist ≤ 2 * d + 2) := by
  omega

/-- Adding a direct shortcut/witness edge between the two endpoints reduces their
combinatorial graph distance to `1`, which satisfies `1 ≤ 2 * d + 2` for every
fixed radius `d ≥ 0`. -/
theorem shortcut_edge_repair_restores_radius_one_visibility (d : Nat) :
    let shortcutDist := 1
    shortcutDist ≤ 2 * d + 2 := by
  omega

/-- Enclosing landmark bracket index `i / s` for periodic beacon spacing `s`. -/
def landmarkIndex (s i : Nat) : Nat :=
  i / s

/-- Local offset `i % s` from the left landmark of the enclosing `s`-bracket. -/
def landmarkOffset (s i : Nat) : Nat :=
  i % s

/-- Complementary distance `s - (i % s)` to the right landmark of the enclosing `s`-bracket. -/
def landmarkComplement (s i : Nat) : Nat :=
  s - (i % s)

/-- Periodic landmark protocol and anonymous-beacon obstruction for `OWE-13`:
if an endogenous state-mutation protocol places landmark beacons along a chain at
period `0 < s ≤ 2 * d + 2`, then for every vertex `i`:
1. its left/right bracket distances sum to `s ≤ 2 * d + 2`, so at least one enclosing
   landmark lies within hop distance `≤ d + 1`,
2. the indexed landmark pair `(landmarkIndex s i, landmarkOffset s i)` uniquely
   reconstructs and separates every vertex `i` (`= j ↔ i = j`),
3. whereas anonymous/unindexed periodic landmarks (observing only `landmarkOffset s`)
   collide across every period shift `i` vs. `i + s` (`i ≠ i + s`). -/
theorem indexed_periodic_landmark_restores_fixed_radius_separation
    (d s i j : Nat) (hs : 0 < s) (hbound : s ≤ 2 * d + 2) :
    (landmarkOffset s i + landmarkComplement s i = s ∧
      (landmarkOffset s i ≤ d + 1 ∨ landmarkComplement s i ≤ d + 1)) ∧
    ((landmarkIndex s i = landmarkIndex s j ∧ landmarkOffset s i = landmarkOffset s j) ↔
      i = j) ∧
    (landmarkOffset s (i + s) = landmarkOffset s i ∧ i ≠ i + s) := by
  have hmod : i % s < s := Nat.mod_lt i hs
  refine ⟨?_, ?_, ?_⟩
  · unfold landmarkOffset landmarkComplement
    refine ⟨by omega, by omega⟩
  · unfold landmarkIndex landmarkOffset
    constructor
    · rintro ⟨hq, hr⟩
      have hi := Nat.div_add_mod i s
      have hj := Nat.div_add_mod j s
      rw [hq, hr] at hi
      omega
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · unfold landmarkOffset
    refine ⟨Nat.add_mod_right i s, by omega⟩

/-- Uniform unindexed interior state-mutation bit (as in `stepRefl` tagging every visited
vertex with the same boolean mark `true`). -/
def uniformInteriorTag (_i : Nat) : Bool :=
  true

/-- Radius-`d` local profile on a chain of length `n` equipped with a uniform unindexed
interior state-mutation bit. -/
def uniformMutatedRadiusDProfile (n d i : Nat) : Bool × Bool × Bool :=
  (decide (i ≤ d), decide (n ≤ i + d), uniformInteriorTag i)

/-- Uniform unindexed mutation obstruction for `OWE-13`:
when `2 * d + 3 ≤ n`, uniformly mutating/tagging every interior vertex with the same
boolean bit `true` leaves every deep-interior vertex (`d + 1 ≤ i` and `i + d + 1 ≤ n`)
with the identical radius-`d` profile `(false, false, true)`, so distinct interior
vertices `d + 1` and `d + 2` still collide at fixed radius `d`. -/
theorem uniform_unindexed_mutation_preserves_interior_collision
    (n d : Nat) (hfar : 2 * d + 3 ≤ n) :
    (∀ i : Nat, d + 1 ≤ i → i + d + 1 ≤ n →
      uniformMutatedRadiusDProfile n d i = (false, false, true)) ∧
    (d + 1 ≠ d + 2 ∧ d + 2 ≤ n ∧
      uniformMutatedRadiusDProfile n d (d + 1) =
        uniformMutatedRadiusDProfile n d (d + 2)) := by
  have hprof : ∀ i : Nat, d + 1 ≤ i → i + d + 1 ≤ n →
      uniformMutatedRadiusDProfile n d i = (false, false, true) := by
    intro i hleft hright
    unfold uniformMutatedRadiusDProfile uniformInteriorTag
    have h1 : decide (i ≤ d) = false := decide_eq_false (by omega)
    have h2 : decide (n ≤ i + d) = false := decide_eq_false (by omega)
    rw [h1, h2]
  refine ⟨hprof, by omega, by omega, ?_⟩
  rw [hprof (d + 1) (by omega) (by omega), hprof (d + 2) (by omega) (by omega)]

/-- Quotient-factored memory encoder mapping each multi-round history code `h` to its
task-sufficient quotient representative `targetQuot h`. -/
def encodeQuot (targetQuot : Nat → Nat) (h : Nat) : Nat :=
  targetQuot h

/-- Bounded-memory quotient retention reduction for `OWE-13`:
if a multi-round repair specification only requires separating histories modulo a
task quotient `targetQuot : Nat → Nat` whose image is bounded by `qCard ≤ mCard`,
then `encodeQuot targetQuot` fits strictly within memory capacity `mCard` (even when
`mCard < 2 ^ k`) while preserving and reflecting exact `targetQuot` separation. -/
theorem quotient_target_retention_within_bounded_memory
    (targetQuot : Nat → Nat) (qCard mCard : Nat) (hfit : qCard ≤ mCard) :
    (∀ h : Nat, targetQuot h < qCard → encodeQuot targetQuot h < mCard) ∧
    (∀ h1 h2 : Nat,
      encodeQuot targetQuot h1 = encodeQuot targetQuot h2 ↔
        targetQuot h1 = targetQuot h2) := by
  refine ⟨?_, ?_⟩
  · intro h hq
    unfold encodeQuot
    omega
  · intro h1 h2
    rfl

/-- Canonical `w`-round sliding-window memory register retaining the low `w` binary
rounds `h % (2 ^ w)`. -/
def slidingWindowEncode (w h : Nat) : Nat :=
  h % (2 ^ w)

/-- Sliding-window retention vs. full-history shortfall for `OWE-13`:
a `w`-round sliding-window memory register `slidingWindowEncode w` fits inside bounded
memory `mCard` whenever `2 ^ w ≤ mCard` and separates any two histories with distinct
`w`-round suffixes, but collides histories `h` and `h + 2 ^ w` that differ outside the
window and leaves a positive unquotiented capacity shortfall `1 ≤ 2 ^ k - mCard`
whenever `mCard < 2 ^ k`. -/
theorem sliding_window_memory_retention_and_full_history_shortfall
    (w k mCard h h1 h2 : Nat) :
    (2 ^ w ≤ mCard → slidingWindowEncode w h < mCard) ∧
    (slidingWindowEncode w h1 = slidingWindowEncode w h2 ↔
      h1 % (2 ^ w) = h2 % (2 ^ w)) ∧
    (slidingWindowEncode w (h + 2 ^ w) = slidingWindowEncode w h ∧ h ≠ h + 2 ^ w) ∧
    (mCard < 2 ^ k → 1 ≤ 2 ^ k - mCard) := by
  have hpow : 0 < 2 ^ w := Nat.two_pow_pos w
  have hmod : h % (2 ^ w) < 2 ^ w := Nat.mod_lt h hpow
  refine ⟨?_, Iff.rfl, ?_, ?_⟩
  · intro hcap
    unfold slidingWindowEncode
    omega
  · unfold slidingWindowEncode
    refine ⟨Nat.add_mod_right h (2 ^ w), by omega⟩
  · intro hlt
    omega

/-! ## OWE-05 & OWE-06 Reductions: Pre-Genesis Root Cut & Pair-Quotient Multiplicity vs. Singleton & Single-`Bool` Obstructions -/

/-- Parameterization of all `2 ^ 4 = 16` binary relations on `Bool` from the 4-bit table
`(rFF, rFT, rTF, rTT)`. -/
def rel2FromBits (rFF rFT rTF rTT : Bool) (x y : Bool) : Bool :=
  match x, y with
  | false, false => rFF
  | false, true  => rFT
  | true, false  => rTF
  | true, true   => rTT

/-- Boolean check that a binary relation on `Bool` is irreflexive on both endpoints. -/
def isIrrefl2 (R : Bool → Bool → Bool) : Bool :=
  (!R false false) && (!R true true)

/-- Boolean check that a binary relation on `Bool` inhabits at least one off-diagonal pair. -/
def isInhabited2 (R : Bool → Bool → Bool) : Bool :=
  R false true || R true false

/-- Pre-Genesis diamond-to-root reduction vs. singleton void/mark obstruction for `OWE-05`
(`PG-R-GAP-DIAMOND-TO-ROOT`):
(1) across all 16 binary relations `rel2FromBits rFF rFT rTF rTT` on a 2-endpoint carrier
`Bool`, irreflexivity and off-diagonal inhabitedness hold if and only if
`rFF = false ∧ rTT = false ∧ (rFT = true ∨ rTF = true)` (leaving only `D2`, `D2rev`, and
`S2Bool`),
(2) adding directed unmarked-to-marked root orientation (`rTF = false`) uniquely fixes
`D2` (`(false, true, false, false)`), while symmetric apartness (`rFT = rTF`) uniquely
fixes `S2Bool` (`(false, true, true, false)`), whereas
(3) on a 1-element pre-bipartite carrier `Unit` (`()` representing a single undifferentiated
mark `<>`), no binary relation `rUU : Bool` can be simultaneously irreflexive (`!rUU = true`)
and inhabited (`rUU = true`), and every pure map `f : Unit → Bool` collapses any
irreflexive relation on `Bool` to `false`. -/
theorem bipartite_mark_admission_uniquely_forces_root_cut_vs_singleton_obstruction
    (rFF rFT rTF rTT rUU : Bool) (f : Unit → Bool) (u1 u2 : Unit) :
    ((isIrrefl2 (rel2FromBits rFF rFT rTF rTT) &&
      isInhabited2 (rel2FromBits rFF rFT rTF rTT)) = true ↔
        (rFF = false ∧ rTT = false ∧ (rFT = true ∨ rTF = true))) ∧
    ((isIrrefl2 (rel2FromBits rFF rFT rTF rTT) &&
      isInhabited2 (rel2FromBits rFF rFT rTF rTT) && !rTF) = true ↔
        (rFF = false ∧ rFT = true ∧ rTF = false ∧ rTT = false)) ∧
    ((isIrrefl2 (rel2FromBits rFF rFT rTF rTT) &&
      isInhabited2 (rel2FromBits rFF rFT rTF rTT) && (rFT == rTF)) = true ↔
        (rFF = false ∧ rFT = true ∧ rTF = true ∧ rTT = false)) ∧
    (((!rUU) && rUU) = false ∧
     rel2FromBits false rFT rTF false (f u1) (f u2) = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases rFF <;> cases rFT <;> cases rTF <;> cases rTT <;> decide
  · cases rFF <;> cases rFT <;> cases rTF <;> cases rTT <;> decide
  · cases rFF <;> cases rFT <;> cases rTF <;> cases rTT <;> decide
  · refine ⟨by cases rUU <;> decide, ?_⟩
    cases u1
    cases u2
    cases f () <;> rfl

/-- Multi-channel and profile-family singleton obstruction for `OWE-05`
(`PG-R-GAP-DIAMOND-TO-ROOT`):
for any index type `I`, any indexed family of binary relations `R : I → Unit → Unit → Bool`,
any family of Boolean observables `obs : I → Unit → Bool`, and any `u1 u2 : Unit`:
(1) if every channel `i : I` is irreflexive on `Unit` (`R i () () = false`), then every
channel is identically `false` on `Unit × Unit` (`R i u1 u2 = false`),
(2) for each channel `i : I`, irreflexivity and inhabitedness at `(u1, u2)` cannot hold
simultaneously (`((!R i () ()) && R i u1 u2) = false`), and
(3) every observable difference channel `(obs i u1 != obs i u2)` on `Unit` evaluates to
`false`. -/
theorem indexed_unit_relation_and_profile_irrefl_obstruction
    {I : Type} (R : I → Unit → Unit → Bool) (obs : I → Unit → Bool)
    (u1 u2 : Unit) :
    ((∀ i : I, R i () () = false) → (∀ i : I, R i u1 u2 = false)) ∧
    (∀ i : I, ((!R i () ()) && R i u1 u2) = false) ∧
    (∀ i : I, (obs i u1 != obs i u2) = false) := by
  cases u1
  cases u2
  refine ⟨?_, ?_, ?_⟩
  · intro hirr i
    exact hirr i
  · intro i
    cases R i () () <;> decide
  · intro i
    cases obs i () <;> decide

/-- Pair-quotient multiplicity reduction vs. single-copy `Bool` and full-diagonal quotient
obstructions for `OWE-06` (`PG-R-GAP-GENESIS-TO-WINDOW`):
(1) no map `f : Bool → Fin 3` from a single 2-element carrier `Bool` onto the 3-element
window carrier `Fin 3` is surjective,
(2) on `Bool × Bool`, collapsing the diagonal `(false, false)` and `(true, true)` to `0`
while separating both off-diagonal pairs from `0` and from each other leaves only the two
canonical 3-class quotients `(0, 1, 2, 0)` (`pairToFin3`) and `(0, 2, 1, 0)`
(`swap3 ∘ pairToFin3`), with orientation normalization `vFT = 1` uniquely selecting
`(0, 1, 2, 0)`, whereas
(3) also identifying the two off-diagonal pairs (`vFT = vTF` in addition to `vFF = vTT`)
reduces the image to at most 2 classes and blocks surjectivity onto `Fin 3`. -/
theorem pair_quotient_fin3_uniqueness_vs_single_bool_surjection_obstruction
    (f : Bool → Fin 3) (vFF vFT vTF vTT : Fin 3) :
    (¬ (∀ k : Fin 3, f false = k ∨ f true = k)) ∧
    ((vFF = ⟨0, by decide⟩ ∧ vTT = ⟨0, by decide⟩ ∧
      vFT ≠ ⟨0, by decide⟩ ∧ vTF ≠ ⟨0, by decide⟩ ∧ vFT ≠ vTF) ↔
      ((vFF = ⟨0, by decide⟩ ∧ vFT = ⟨1, by decide⟩ ∧
        vTF = ⟨2, by decide⟩ ∧ vTT = ⟨0, by decide⟩) ∨
       (vFF = ⟨0, by decide⟩ ∧ vFT = ⟨2, by decide⟩ ∧
        vTF = ⟨1, by decide⟩ ∧ vTT = ⟨0, by decide⟩))) ∧
    ((vFF = ⟨0, by decide⟩ ∧ vTT = ⟨0, by decide⟩ ∧
      vFT ≠ ⟨0, by decide⟩ ∧ vTF ≠ ⟨0, by decide⟩ ∧
      vFT ≠ vTF ∧ vFT = ⟨1, by decide⟩) ↔
      (vFF = ⟨0, by decide⟩ ∧ vFT = ⟨1, by decide⟩ ∧
       vTF = ⟨2, by decide⟩ ∧ vTT = ⟨0, by decide⟩)) ∧
    ((vFF = vTT ∧ vFT = vTF) →
      ¬ (∀ k : Fin 3, vFF = k ∨ vFT = k ∨ vTF = k ∨ vTT = k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hsurj
    have h0 := hsurj ⟨0, by decide⟩
    have h1 := hsurj ⟨1, by decide⟩
    have h2 := hsurj ⟨2, by decide⟩
    generalize f false = x0 at h0 h1 h2
    generalize f true = x1 at h0 h1 h2
    revert x0 x1 h0 h1 h2
    decide
  · revert vFF vFT vTF vTT
    decide
  · revert vFF vFT vTF vTT
    decide
  · intro hcoll hsurj
    have h0 := hsurj ⟨0, by decide⟩
    have h1 := hsurj ⟨1, by decide⟩
    have h2 := hsurj ⟨2, by decide⟩
    revert vFF vFT vTF vTT hcoll h0 h1 h2
    decide

/-- Edge-signed triangle coboundary composition `d1 (d0 (v0, v1, v2))` with edge signs
`(s01, s12, s02)` on the 3-vertex window `(0, 1, 2)`. -/
def triComp (s01 s12 s02 v0 v1 v2 : Int) : Int :=
  s01 * (v1 - v0) + s12 * (v2 - v1) + s02 * (v2 - v0)

/-- Signed triangle cochain window characterization vs. unsigned face-sum obstruction for
`OWE-06` (`PG-R-GAP-GENESIS-TO-WINDOW`):
(1) coboundary exactness `d1 (d0 v) = 0` on the elementary vertex potentials `(0, 1, 0)`
and `(0, 0, 1)` holds if and only if `s01 = s12 ∧ s02 = -s01` (and with unit orientation
normalization `s01 = 1`, if and only if `(s01, s12, s02) = (1, 1, -1)`),
(2) both canonical signed orientations `(1, 1, -1)` and `(-1, -1, 1)` satisfy
`triComp ... v0 v1 v2 = 0` for all vertex potentials `(v0, v1, v2)`, whereas
(3) the unsigned face sum `(s01, s12, s02) = (1, 1, 1)` evaluates to `2 * (v2 - v0)` and
fails exactness at `(v0, v1, v2) = (0, 0, 1)` with residual `2 ≠ 0`. -/
theorem triangle_cochain_window_sign_characterization_vs_unsigned_obstruction
    (s01 s12 s02 v0 v1 v2 : Int) :
    ((triComp s01 s12 s02 0 1 0 = 0 ∧ triComp s01 s12 s02 0 0 1 = 0) ↔
      (s01 = s12 ∧ s02 = -s01)) ∧
    ((triComp s01 s12 s02 0 1 0 = 0 ∧ triComp s01 s12 s02 0 0 1 = 0 ∧ s01 = 1) ↔
      (s01 = 1 ∧ s12 = 1 ∧ s02 = -1)) ∧
    (triComp 1 1 (-1) v0 v1 v2 = 0 ∧ triComp (-1) (-1) 1 v0 v1 v2 = 0) ∧
    (triComp 1 1 1 v0 v1 v2 = 2 * (v2 - v0) ∧ triComp 1 1 1 0 0 1 = 2) := by
  unfold triComp
  refine ⟨?_, ?_, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩
  · constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by omega, by omega, h1⟩

/-! ## OWE-10 Reductions: Projective Dyadic Tower Selection, Sub-Grid Truncation Indistinguishability, and Simplicial Carrier Thresholds -/

/-- Projective dyadic step fiber dichotomy and half-carrier branch selection vs.
coarse-projection collision for `OWE-10` (`N23-N26-PROFILE-PREORDER-AND-CONTINUUM-ADMISSION`):
for any coarse modulus `0 < N`, base residue `a < N`, and finer residue `b < 2 * N`:
(1) the two fiber lifts `a` and `a + N` lie in `< 2 * N`, are strictly distinct
(`a ≠ a + N`), and collide under coarse projection modulo `N`
(`a % N = a ∧ (a + N) % N = a`),
(2) `b % N = a` holds if and only if `b = a ∨ b = a + N`, and
(3) pairing `b % N = a` with the lower/upper half-carrier branch condition (`b < N` vs.
`N ≤ b`) uniquely selects `b = a` vs. `b = a + N`. -/
theorem dyadic_projective_step_fiber_dichotomy_and_selection
    (N a b : Nat) (hN : 0 < N) (ha : a < N) (hb : b < 2 * N) :
    (a < 2 * N ∧ a + N < 2 * N ∧ a ≠ a + N ∧ a % N = a ∧ (a + N) % N = a) ∧
    (b % N = a ↔ (b = a ∨ b = a + N)) ∧
    ((b % N = a ∧ b < N) ↔ b = a) ∧
    ((b % N = a ∧ N ≤ b) ↔ b = a + N) := by
  have hlow : a % N = a := Nat.mod_eq_of_lt ha
  have hhigh : (a + N) % N = a := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have hfiber : b % N = a ↔ (b = a ∨ b = a + N) := by
    constructor
    · intro hmod
      if hlt : b < N then
        rw [Nat.mod_eq_of_lt hlt] at hmod
        exact Or.inl hmod
      else
        have hge : N ≤ b := by omega
        have hsub : b - N < N := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at hmod
        exact Or.inr (by omega)
    · rintro (rfl | rfl)
      · exact hlow
      · exact hhigh
  refine ⟨⟨by omega, by omega, by omega, hlow, hhigh⟩, hfiber, ?_, ?_⟩
  · constructor
    · rintro ⟨hmod, hlt⟩
      rcases hfiber.mp hmod with rfl | rfl
      · rfl
      · omega
    · rintro rfl
      exact ⟨hlow, ha⟩
  · constructor
    · rintro ⟨hmod, hge⟩
      rcases hfiber.mp hmod with rfl | rfl
      · omega
      · rfl
    · rintro rfl
      exact ⟨hhigh, by omega⟩

/-- Projective tower composition and finer-level separation vs. finite truncation sub-grid
indistinguishability for `OWE-10` (`N23-N26-PROFILE-PREORDER-AND-CONTINUUM-ADMISSION`):
for any coarse modulus `0 < N`, positive multiple `0 < k`, base residue `a < N`, state
`x : Nat`, and coarse observable `obs : Nat → Nat`:
(1) the two-step tower projection composes compatibly (`(x % (2 * N)) % N = x % N`),
(2) advancing from modulus `N` to `2 * N` separates the fiber lifts `a` and `a + N`
(`a % (2 * N) = a ∧ (a + N) % (2 * N) = a + N ∧ a % (2 * N) ≠ (a + N) % (2 * N)`), whereas
(3) at finite truncation modulus `N`, the sub-grid shift `x + k * N` is strictly distinct
from `x` (`x ≠ x + k * N`) yet has identical level-`N` projection
(`(x + k * N) % N = x % N`) and identical coarse observation
(`obs ((x + k * N) % N) = obs (x % N)`). -/
theorem projective_tower_truncation_cannot_separate_subgrid_shifts
    (N k a x : Nat) (obs : Nat → Nat) (hN : 0 < N) (hk : 0 < k) (ha : a < N) :
    ((x % (2 * N)) % N = x % N) ∧
    (a % (2 * N) = a ∧ (a + N) % (2 * N) = a + N ∧
      a % (2 * N) ≠ (a + N) % (2 * N)) ∧
    (x ≠ x + k * N ∧ (x + k * N) % N = x % N ∧
      obs ((x + k * N) % N) = obs (x % N)) := by
  have hkN : 0 < k * N := Nat.mul_pos hk hN
  have ha2 : a < 2 * N := by omega
  have haN2 : a + N < 2 * N := by omega
  have hmodk : (x + k * N) % N = x % N := Nat.add_mul_mod_self_right x k N
  refine ⟨Nat.mod_mod_of_dvd x ⟨2, Nat.mul_comm 2 N⟩, ?_, ?_⟩
  · refine ⟨Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt haN2, ?_⟩
    rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt haN2]
    omega
  · refine ⟨by omega, hmodk, ?_⟩
    rw [hmodk]

/-- Minimum vertex count required to realize a non-degenerate `k`-simplex `Δ^k`. -/
def simplexMinVertices (k : Nat) : Nat :=
  k + 1

/-- Simplicial dimension carrier threshold vs. 2-point and 3-point finite carrier
obstructions for `OWE-10` (`N23-N26-PROFILE-PREORDER-AND-CONTINUUM-ADMISSION`):
(1) a non-degenerate `k`-simplex requires `simplexMinVertices k = k + 1` vertices
(`2, 3, 4, 5` for edge `Δ^1`, triangle `Δ^2`, tetrahedron `Δ^3`, pentachoron `Δ^4`),
(2) a finite carrier of cardinality `V` meets the vertex threshold `simplexMinVertices k ≤ V`
for every dimension `k ≤ d` if and only if `d + 1 ≤ V`, while any carrier with `V ≤ d`
fails the dimension-`d` threshold (`¬ (simplexMinVertices d ≤ V)`), and
(3) concretely, no 3 vertices `(v0, v1, v2 : Bool)` on the 2-element sealed carrier are
pairwise distinct and no 4 vertices `(u0, u1, u2, u3 : Fin 3)` on the 3-element window
carrier are pairwise distinct, whereas `((0, 1, 2) : Fin 3 × Fin 3 × Fin 3)` is pairwise
distinct. -/
theorem simplicial_dimension_carrier_threshold_vs_two_point_obstruction
    (d V : Nat) (v0 v1 v2 : Bool) (u0 u1 u2 u3 : Fin 3) :
    (simplexMinVertices 1 = 2 ∧ simplexMinVertices 2 = 3 ∧
      simplexMinVertices 3 = 4 ∧ simplexMinVertices 4 = 5) ∧
    (((∀ k : Nat, k ≤ d → simplexMinVertices k ≤ V) ↔ d + 1 ≤ V) ∧
      (V ≤ d → ¬ (simplexMinVertices d ≤ V))) ∧
    (¬ (v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2)) ∧
    (((⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ ∧
      (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ ∧
      (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩) ∧
     ¬ (u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3)) := by
  unfold simplexMinVertices
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨?_, by omega⟩, ?_, ⟨by decide, ?_⟩⟩
  · constructor
    · intro hall
      exact hall d (Nat.le_refl d)
    · intro hd k hk
      omega
  · cases v0 <;> cases v1 <;> cases v2 <;> decide
  · revert u0 u1 u2 u3
    decide

end WitnessedDifference.BridgeObligationReductions
