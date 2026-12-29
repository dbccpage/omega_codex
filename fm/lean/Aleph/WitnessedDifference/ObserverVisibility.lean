/-!
# Observer visibility: passivity, kernel cover, unbounded All-Green gap

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, file
`research/observer_visibility/lean/ObserverVisibility.lean`
(`j_le_i_unwatched`, `jobs_zero_of_i_zero`, `i_zero_forces_every_j_zero`,
`allGreen_iff_in_joint_ker`, `patch3_mass`, `patch3_allGreen`, `patch3_full_coverage`,
`no_recovery_modulus`, `patch3_scale_mass`, `patch3_scale_allGreen`,
`no_recovery_modulus_unbounded`, `trivial_ker_allGreen_implies_sound`,
`id_allGreen_implies_I_zero`, `idCon_ker_trivial`, `Iof_zero_iff`, `nat_gap`,
`gap_splits`, `obs_le_mass`, `disjoint_fragment`). This module is a Lean 4.33 core-only
reconstruction with no import; its definitions follow the legacy shapes and its statements
and proofs are restated (see the copy note below).

Counterparts written over the external math library (archival copies inside Omega, read-only, not imported and not
edited): `atlas/projection_obstruction/projection_obstruction_paper/lean4/po000_l004_observer_visibility.lean`
(`PO000.ObserverVisibility`: `allGreen_iff_kernel`, `ThreePatch.three_patch_witness`,
`ThreePatch.rawNorm_scaled`, `ThreePatch.no_recovery_modulus`,
`rawNorm_eq_zero_of_allGreen`) and
`atlas/finite_obstruction_calculus/local_green_global_red/050_lggr_v_local_green_global_red/lean4/observer_visibility.lean`
(`tally_le_rawNorm`, `allGreen_iff_kernel`, `master_soundness_iff`).

Layer: structural obstruction over a stated finite class. The class is: a supplied
pointed carrier with a `Nat`-valued gauge, watchers that are supplied contractive
maps, and a list of edge coboundaries. The obstruction is that the watchers'
all-zero reading (All-Green) does not bound the coboundary mass `I`. This is a
statement about lists of group elements and `Nat` sums. It is not a measurement
statement, not a statement about any real-valued norm, and it does not say which
watchers a real observer has.

Content.
* Passivity (`jobs_le_mass`), which is the supplied contraction field summed over the list: for a list of optional watchers, the read mass `J`
  (`Jobs`) is at most the mass `I` (`sumNu`); an unwatched slot adds only to `I`. If
  `I = 0` every listed observer has `J = 0` (`i_zero_forces_every_j_zero`).
* Kernel cover (`allGreen_iff_joint_kernel`): All-Green, meaning every listed watcher
  reads `0` on every edge coboundary, holds iff every coboundary lies in the joint
  kernel of the watchers. This is only a reformulation, a swap of the two binders
  between two definitions, and carries no further content; the
  non-vacuity fixture `joint_kernel_depends_on_watchers` shows the joint kernel
  shrinks when a second watcher is added.
* Three-patch witness on `Int × Int` (`three_patch_cob`, `three_patch_all_green`,
  `three_patch_mass`): with the chosen list of six overlap-to-patch edges, the section
  `(0, 1)` on the three overlaps gives coboundary `(0, -1)` on every listed edge, the
  first-coordinate watcher reads `0` everywhere, and `I = 6`. The length of the edge
  list is not claimed to be a coverage statement: `patch3_edges` is a chosen list and
  nothing here relates it to a cover of anything.
* Scaled family (`scaled_mass`, `scaled_all_green`, `scaled_j_zero`,
  `unbounded_all_green_gap`, `no_recovery_modulus`): the section `(0, lam)` has mass
  `6 * |lam|`, stays All-Green and keeps the watcher's `J` at `0` for every `lam`. So
  for every bound `B` some All-Green section has `I > B`, and no function
  `f : Nat -> Nat` gives `I <= f J` on this family. The value `J = 0` is shown for
  the one first-coordinate watcher on this family; no maximum over several observers
  is computed, so the statement is about a single watcher whose `J` is fixed to `0` by
  the family.
* Trivial-kernel soundness (`trivial_kernel_sound`, `identity_all_green_mass_zero`,
  `trivial_kernel_needed`): a watcher with trivial kernel that reads `0` on a list of
  elements forces the list to have mass `0`, for any supplied gauge; the identity
  watcher on `Int × Int` is the instance. The first-coordinate watcher has a nontrivial
  kernel and the three-patch witness is the countermodel to dropping the hypothesis.
* Gap split: `gap_split_nat` and `disjoint_fragment_nat` are `Nat` truncated-subtraction
  arithmetic, stated as arithmetic and not as a structural result. Their only
  structural input is passivity (`jwatch_le_mass`), used in `gap_split_instance`.
  Fixtures `gap_split_needs_observed_le_mass` and `gap_split_needs_max_le_observed`
  decide that each side condition is needed.

Admissions, by name:
* `S0_lean_core_host`: Lean 4 core as host logic.
* `nat_valued_gauge`: the gauge `nu` is `Nat`-valued with `nu zero = 0` and
  faithfulness as supplied fields; no real numbers. A gauge here is pointed (a
  carrier zero), not an abelian group.
* `contraction_bound_supplied`: the field `LinCon.contract` (the watcher does not
  increase the gauge) is a supplied field of each watcher, not derived. Every
  passivity statement depends on it; `non_contractive_breaks_passivity` gives a
  map failing it with `J > I`.
* `carrier_int_pair`, `l1_gauge`, `first_coordinate_readout`, `chosen_edge_list`: the
  carrier `Int × Int`, the gauge `|x| + |y|`, the readout `p ↦ p.1`, and the edge list
  over `Nat` objects `0..5` are chosen data for the witness.
* `max_j_not_computed`: the family statements fix `J = 0` for one watcher; no
  maximum is computed.

Dropped legacy fields. The legacy `AbGroup` laws (`add_assoc`, `add_comm`, `zero_add`,
`add_neg`, and `add`, `neg`), the gauge fields `nu_neg` and `nu_tri`, and the watcher
fields `map_add` and `map_zero` are dropped: no carried statement uses them, so keeping
them would be idle hypotheses. A gauge is now a pointed set with `nu`, `nu_zero`,
`nu_faith`; a watcher is a map with `contract`.

Copy note. The `Jobs`, `sumNu`, `inJointKer`, the `Int × Int` l1 gauge, the coordinate
watchers, `patch3_s`, `patch3_edges`, `cob` and the scaled section follow the legacy
definitions closely, by design, since the statements are about those objects. New or
restated here: the pointed-gauge signature, `Jwatch`, `readMass`, the list-times-list
`allGreen`, `sumNu_zero_iff`, every theorem about the scaled family (`no_recovery_modulus`
with computed `J`), the general `trivial_kernel_sound`, `gap_split_instance`, and all
negative fixtures.

Restated against the legacy source. (1) The legacy `allGreen` is a recursive predicate
over (watcher, element) pairs; here it is over a watcher list and an element list, so
the joint-kernel statement is the iff of `allGreen_iff_joint_kernel`. (2) The legacy
`passivity_term` is a field projection and is not carried as a theorem. (3) The
legacy `patch3_full_coverage` (`length = 6`) is not carried. (4) The legacy
`no_recovery_modulus` fixes the section and needs `f 0 = 0`; the form carried here
(`no_recovery_modulus`) quantifies over all `f`, with `J` computed on each scaled
section. (5) The legacy trivial-kernel theorem is stated on `Int × Int`; here it is for
any gauge, with the identity watcher as the instance. (6) The legacy OV5
`sound_iff_imD_cap_K` and OV6, OV8 pieces (`cob_along_path`, `dual_pair_le_mass`) are
not carried.

Left out and OPEN: the equivalence of soundness with `im D ∩ ∏ K_e = {0}` over
arbitrary edge lists; the dual-coefficient bound; any statement about which cover a
given edge list is.

Negative fixtures, all decided or closed by explicit witnesses:
`non_contractive_breaks_passivity` (contraction is needed), `unwatched_slot_strict`
(`J < I` can be strict), `joint_kernel_depends_on_watchers`,
`trivial_kernel_needed`, `gap_split_needs_observed_le_mass`,
`gap_split_needs_max_le_observed`.

No minimum or lower bound on a cost is claimed. The statement that no recovery modulus
exists is a non-existence statement over the comparison class "functions
`f : Nat -> Nat` applied to the single watcher's `J`", on the scaled family, with the
cost measure `I`; it is not an optimum.
-/

namespace WitnessedDifference.ObserverVisibility

/-- Supplied pointed `Nat`-valued gauge (admission `nat_valued_gauge`): a carrier zero, a
mass `nu`, `nu 0 = 0`, and faithfulness. Only fields some theorem below uses are kept. -/
structure Gauge (G : Type) where
  zero : G
  nu : G → Nat
  nu_zero : nu zero = 0
  nu_faith : ∀ x, nu x = 0 → x = zero

/-- Watcher: a map with a supplied contraction bound `contract` (admission
`contraction_bound_supplied`). Passivity below is this field summed over a list. -/
structure LinCon {G H : Type} (NG : Gauge G) (NH : Gauge H) where
  toFun : G → H
  contract : ∀ x, NH.nu (toFun x) ≤ NG.nu x

variable {G H : Type}

/-- Mass `I`: the sum of the gauge over a list. -/
def sumNu (N : Gauge G) : List G → Nat
  | [] => 0
  | x :: xs => N.nu x + sumNu N xs

/-- Read mass `J`: slot `i` is read by watcher `i` if it is `some`; a `none` slot is
unwatched and adds nothing to `J`; extra elements without a watcher are unwatched. -/
def Jobs (NG : Gauge G) (NH : Gauge H) :
    List (Option (LinCon NG NH)) → List G → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | none :: fs, _ :: xs => Jobs NG NH fs xs
  | some f :: fs, x :: xs => NH.nu (f.toFun x) + Jobs NG NH fs xs

/-- Passivity: for any list of optional watchers, `J ≤ I`. This is the supplied
`contract` field summed over the list (admission `contraction_bound_supplied`); it
is not derived from any structure of the gauge. -/
theorem jobs_le_mass (NG : Gauge G) (NH : Gauge H) :
    ∀ (fs : List (Option (LinCon NG NH))) (xs : List G),
      Jobs NG NH fs xs ≤ sumNu NG xs
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.le_refl 0
  | none :: fs, x :: xs =>
    Nat.le_trans (jobs_le_mass NG NH fs xs) (Nat.le_add_left _ (NG.nu x))
  | some f :: fs, x :: xs =>
    Nat.add_le_add (f.contract x) (jobs_le_mass NG NH fs xs)

/-- `I = 0` forces every listed observer's `J` to be `0`. -/
theorem i_zero_forces_every_j_zero (NG : Gauge G) (NH : Gauge H)
    (xs : List G) (hI : sumNu NG xs = 0)
    (observers : List (List (Option (LinCon NG NH)))) :
    ∀ fs ∈ observers, Jobs NG NH fs xs = 0 :=
  fun fs _ => Nat.eq_zero_of_le_zero
    (Nat.le_trans (jobs_le_mass NG NH fs xs) (Nat.le_of_eq hI))

/-- Faithfulness: mass `0` iff every element is the group zero. -/
theorem sumNu_zero_iff (N : Gauge G) :
    ∀ xs : List G, sumNu N xs = 0 ↔ ∀ x ∈ xs, x = N.zero
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | y :: ys => by
    have ih := sumNu_zero_iff N ys
    constructor
    · intro h x hx
      have hs : N.nu y + sumNu N ys = 0 := h
      have hy : N.nu y = 0 := (Nat.add_eq_zero_iff.mp hs).1
      have ht : sumNu N ys = 0 := (Nat.add_eq_zero_iff.mp hs).2
      cases hx with
      | head => exact N.nu_faith y hy
      | tail _ hmem => exact ih.mp ht x hmem
    · intro h
      have hy : y = N.zero := h y (List.Mem.head _)
      have ht : sumNu N ys = 0 := ih.mpr fun x hx => h x (List.Mem.tail _ hx)
      show N.nu y + sumNu N ys = 0
      rw [hy, N.nu_zero, ht]

/-- Joint kernel: killed by every listed watcher. -/
def inJointKer {NG : Gauge G} {NH : Gauge H}
    (fs : List (LinCon NG NH)) (x : G) : Prop :=
  ∀ f ∈ fs, f.toFun x = NH.zero

/-- All-Green: every listed watcher reads zero on every listed element. -/
def allGreen {NG : Gauge G} {NH : Gauge H}
    (fs : List (LinCon NG NH)) (xs : List G) : Prop :=
  ∀ f ∈ fs, ∀ x ∈ xs, f.toFun x = NH.zero

/-- All-Green iff every element lies in the joint watcher kernel. -/
theorem allGreen_iff_joint_kernel {NG : Gauge G} {NH : Gauge H}
    (fs : List (LinCon NG NH)) (xs : List G) :
    allGreen fs xs ↔ ∀ x ∈ xs, inJointKer fs x :=
  ⟨fun h x hx f hf => h f hf x hx, fun h f hf x hx => h x hx f hf⟩

/-! ## Integer plane with the l1 gauge, and the two coordinate watchers -/

/-- Chosen carrier (admission `carrier_int_pair`). -/
abbrev V := Int × Int

def vadd (p q : V) : V := (p.1 + q.1, p.2 + q.2)
def vneg (p : V) : V := (-p.1, -p.2)
def vzero : V := (0, 0)
/-- The l1 mass (admission `l1_gauge`). -/
def vnu (p : V) : Nat := p.1.natAbs + p.2.natAbs

def vGauge : Gauge V where
  zero := vzero
  nu := vnu
  nu_zero := rfl
  nu_faith := fun x h => by
    have h1 : x.1.natAbs = 0 := (Nat.add_eq_zero_iff.mp h).1
    have h2 : x.2.natAbs = 0 := (Nat.add_eq_zero_iff.mp h).2
    exact Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2)

def zGauge : Gauge Int where
  zero := 0
  nu := Int.natAbs
  nu_zero := rfl
  nu_faith := fun _ h => Int.natAbs_eq_zero.mp h

/-- First-coordinate watcher (admission `first_coordinate_readout`). -/
def coord : LinCon vGauge zGauge where
  toFun := fun p => p.1
  contract := fun p => Nat.le_add_right p.1.natAbs p.2.natAbs

/-- Second-coordinate watcher. -/
def coord2 : LinCon vGauge zGauge where
  toFun := fun p => p.2
  contract := fun p => Nat.le_add_left p.2.natAbs p.1.natAbs

/-- Identity watcher. -/
def idCon : LinCon vGauge vGauge where
  toFun := fun p => p
  contract := fun p => Nat.le_refl (vnu p)

/-- The watcher applied to every element of the list. -/
def Jwatch {NG : Gauge G} {NH : Gauge H} (f : LinCon NG NH) (xs : List G) : Nat :=
  Jobs NG NH (List.replicate xs.length (some f)) xs

/-- A single watcher on every slot reads at most the mass. -/
theorem jwatch_le_mass (NG : Gauge G) (NH : Gauge H) (f : LinCon NG NH)
    (xs : List G) : Jwatch f xs ≤ sumNu NG xs :=
  jobs_le_mass NG NH _ xs

/-- All-Green for a single watcher forces its `J` to be `0`. -/
theorem jwatch_zero_of_green (NG : Gauge G) (NH : Gauge H) (f : LinCon NG NH) :
    ∀ xs : List G, (∀ x ∈ xs, f.toFun x = NH.zero) → Jwatch f xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    have ih := jwatch_zero_of_green NG NH f xs
      (fun y hy => h y (List.Mem.tail _ hy))
    have hx : f.toFun x = NH.zero := h x (List.Mem.head _)
    show NH.nu (f.toFun x) + Jwatch f xs = 0
    rw [hx, NH.nu_zero, ih]

/-! ## Fixtures for passivity and the kernel cover -/

/-- A concrete list with a watched slot and an unwatched slot: `J = 3 < 9 = I`. -/
theorem unwatched_slot_strict :
    Jobs vGauge zGauge [some coord, none] [((3 : Int), (4 : Int)), (1, 1)] = 3 ∧
    sumNu vGauge [((3 : Int), (4 : Int)), (1, 1)] = 9 := by
  decide

/-- Read mass of a bare map with no contraction field. -/
def readMass {G H : Type} (NH : Gauge H) (g : G → H) (xs : List G) : Nat :=
  sumNu NH (xs.map g)

/-- The admission `contraction_bound_supplied` is needed: the doubling map on `Int`
has `J = 2 > 1 = I` on the list `[1]`, so without the field passivity fails. -/
theorem non_contractive_breaks_passivity :
    sumNu zGauge [(1 : Int)] < readMass zGauge (fun x : Int => 2 * x) [1] := by
  decide

/-- The joint kernel shrinks when a second watcher is added: `(0, -1)` is killed by
the first-coordinate watcher alone and not by both. -/
theorem joint_kernel_depends_on_watchers :
    inJointKer [coord] ((0 : Int), (-1 : Int)) ∧
    ¬ inJointKer [coord, coord2] ((0 : Int), (-1 : Int)) := by
  constructor
  · intro f hf
    cases hf with
    | head => rfl
    | tail _ h => cases h
  · intro h
    have := h coord2 (List.Mem.tail _ (List.Mem.head _))
    revert this
    decide

/-! ## Three-patch witness -/

/-- Objects: `0, 1, 2` patches; `3, 4, 5` overlaps. -/
def patch3_s : Nat → V
  | 0 | 1 | 2 => vzero
  | _ => (0, 1)

/-- Chosen edge list (admission `chosen_edge_list`), overlap to patch. -/
def patch3_edges : List (Nat × Nat) :=
  [(3, 0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 0)]

/-- Coboundary of a section along an edge. -/
def cob (s : Nat → V) (e : Nat × Nat) : V :=
  vadd (s e.2) (vneg (s e.1))

/-- Every listed edge has coboundary `(0, -1)`. -/
theorem three_patch_cob :
    ∀ e ∈ patch3_edges, cob patch3_s e = (0, -1) := by
  decide

/-- The first-coordinate watcher reads zero on every listed coboundary. -/
theorem three_patch_all_green :
    allGreen [coord] (patch3_edges.map (cob patch3_s)) := by
  intro f hf x hx
  cases hf with
  | tail _ h => cases h
  | head =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [three_patch_cob e he]
    rfl

/-- The coboundary mass is `6`, while the coboundaries are nonzero. -/
theorem three_patch_mass :
    sumNu vGauge (patch3_edges.map (cob patch3_s)) = 6 := by
  decide

/-! ## Scaled family -/

/-- Overlaps get `(0, lam)`, patches get zero. -/
def scaled_s (lam : Int) : Nat → V
  | 0 | 1 | 2 => vzero
  | _ => (0, lam)

/-- On the six listed edges the scaled coboundary is `(0, -lam)` (up to `0 + -0`
and `0 + -lam` as written by `vadd`). -/
theorem scaled_cob (lam : Int) :
    patch3_edges.map (cob (scaled_s lam)) =
      List.replicate 6 (vadd vzero (vneg (0, lam))) := rfl

/-- The scaled section has mass `6 * |lam|`. -/
theorem scaled_mass (lam : Int) :
    sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) = 6 * lam.natAbs := by
  rw [scaled_cob]
  simp [sumNu, vGauge, vnu, vadd, vneg, vzero]
  omega

/-- All-Green for the first-coordinate watcher at every `lam`. -/
theorem scaled_all_green (lam : Int) :
    allGreen [coord] (patch3_edges.map (cob (scaled_s lam))) := by
  intro f hf x hx
  cases hf with
  | tail _ h => cases h
  | head =>
    rw [scaled_cob] at hx
    have hx' := List.eq_of_mem_replicate hx
    rw [hx']
    rfl

/-- The watcher's `J` on the scaled family is `0` for every `lam`. -/
theorem scaled_j_zero (lam : Int) :
    Jwatch coord (patch3_edges.map (cob (scaled_s lam))) = 0 :=
  jwatch_zero_of_green vGauge zGauge coord _
    (fun x hx => scaled_all_green lam coord (List.Mem.head _) x hx)

/-- For every bound `B` some All-Green section has mass above `B`. -/
theorem unbounded_all_green_gap (B : Nat) :
    ∃ lam : Int,
      allGreen [coord] (patch3_edges.map (cob (scaled_s lam))) ∧
      B < sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) := by
  refine ⟨Int.ofNat (B + 1), scaled_all_green _, ?_⟩
  rw [scaled_mass]
  show B < 6 * (B + 1)
  omega

/-- No recovery modulus on the scaled family: for every `f : Nat -> Nat` some
section keeps the watcher's `J` at `0` while `I` exceeds `f J`. Here `J` is the one
watcher's read mass, fixed to `0` by the family; no maximum is computed. -/
theorem no_recovery_modulus (f : Nat → Nat) :
    ∃ lam : Int,
      Jwatch coord (patch3_edges.map (cob (scaled_s lam))) = 0 ∧
      f (Jwatch coord (patch3_edges.map (cob (scaled_s lam)))) <
        sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) := by
  obtain ⟨lam, _, hlt⟩ := unbounded_all_green_gap (f 0)
  refine ⟨lam, scaled_j_zero lam, ?_⟩
  rw [scaled_j_zero lam]
  exact hlt

/-! ## Trivial-kernel soundness -/

/-- A watcher with trivial kernel that reads zero on a list forces mass zero. -/
theorem trivial_kernel_sound (NG : Gauge G) (NH : Gauge H) (f : LinCon NG NH)
    (ker : ∀ x, f.toFun x = NH.zero → x = NG.zero)
    (xs : List G) (green : ∀ x ∈ xs, f.toFun x = NH.zero) :
    sumNu NG xs = 0 :=
  (sumNu_zero_iff NG xs).mpr fun x hx => ker x (green x hx)

/-- The identity watcher on `Int × Int` has trivial kernel, so All-Green for it forces
mass zero. -/
theorem identity_all_green_mass_zero (xs : List V)
    (green : ∀ x ∈ xs, idCon.toFun x = vGauge.zero) :
    sumNu vGauge xs = 0 :=
  trivial_kernel_sound vGauge vGauge idCon (fun _ h => h) xs green

/-- The trivial-kernel hypothesis is needed: the first-coordinate watcher has a
nonzero element in its kernel, and the three-patch list is All-Green for it with
mass `6`. -/
theorem trivial_kernel_needed :
    (∃ k : V, coord.toFun k = 0 ∧ k ≠ vzero) ∧
    (∃ xs : List V, (∀ x ∈ xs, coord.toFun x = 0) ∧
      sumNu vGauge xs ≠ 0) := by
  refine ⟨⟨(0, 1), rfl, by decide⟩, patch3_edges.map (cob patch3_s), ?_, ?_⟩
  · intro x hx
    exact three_patch_all_green coord (List.Mem.head _) x hx
  · rw [three_patch_mass]
    decide

/-! ## Gap split (Nat arithmetic) -/

/-- Nat truncated-subtraction arithmetic, not a structural result. -/
theorem gap_split_nat (I obs maxJ : Nat) (hObs : obs ≤ I) (hMax : maxJ ≤ obs) :
    I - maxJ = (I - obs) + (obs - maxJ) := by
  omega

/-- Nat arithmetic: split observers with a larger and a smaller `J`. -/
theorem disjoint_fragment_nat (j1 j2 : Nat) :
    j1 + j2 - max j1 j2 = min j1 j2 := by
  omega

/-- The arithmetic split applied to a watcher's read mass; the structural input is
passivity `jwatch_le_mass`. -/
theorem gap_split_instance (NG : Gauge G) (NH : Gauge H) (f : LinCon NG NH)
    (xs : List G) (maxJ : Nat) (hMax : maxJ ≤ Jwatch f xs) :
    sumNu NG xs - maxJ =
      (sumNu NG xs - Jwatch f xs) + (Jwatch f xs - maxJ) :=
  gap_split_nat _ _ _ (jwatch_le_mass NG NH f xs) hMax

/-- The side condition `obs ≤ I` is needed. -/
theorem gap_split_needs_observed_le_mass :
    ¬ ((1 : Nat) - 2 = (1 - 3) + (3 - 2)) := by
  decide

/-- The side condition `maxJ ≤ obs` is needed. -/
theorem gap_split_needs_max_le_observed :
    ¬ ((5 : Nat) - 4 = (5 - 3) + (3 - 4)) := by
  decide

end WitnessedDifference.ObserverVisibility
