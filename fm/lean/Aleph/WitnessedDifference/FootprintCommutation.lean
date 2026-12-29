import WitnessedDifference.GuardedHistoryCoherence

/-!
# Footprint-derived commuting squares, and their failure on the tape

Core-only reconstruction of the legacy repository `19L57G1`, revision
`217130a61a1c591d42f746f7508ffa27b6f7b03b`, from these paths:
`research/concurrency/lean/CommuteSquare.lean` (`disjoint_commutes`, the two conflict
countermodels), `research/concurrency/lean/Footprint.lean` (symmetry of interference),
`research/concurrency/lean/Carrier.lean` (the 3-locus carrier and its bounds),
`research/represented_execution/lean/Product.lean` (`left_right_comm`,
`coupling_breaks_the_square`) and `research/represented_execution/lean/Schedule.lean`
(`square_on_the_outcome`, `square_fails_on_the_observation`, `locus1_is_its_own_run`).
`research/coherent_process_limits/lean/TwoLoci.lean` (`obs_one_locus`) is not carried.

Layer: formal distinction (with one structural obstruction: the failure of the square on a
recorded tape). It states, for operations on a three-coordinate state, that supplied read and
write footprints which are disjoint in the Bernstein sense force the two operations to commute;
it then feeds that derived commutation to `GuardedHistoryCoherence.commuting_swap_preserves_run`,
which takes commutation as a hypothesis and does not derive it. Nothing here is a claim about
concurrency in a machine, a scheduler, or physics.

Admissions, each used where named:
* chosen carrier: `State3`, three `Nat` coordinates `l1`, `l2`, `m` (capacities `n2`, `nm`
  of the packed encoding are supplied by the caller);
* `DecidableEq` on `State3` and on `Locus`, derived, used by the decided fixtures;
* footprints are SUPPLIED as Bool flags (`Footprint`); they are not derived from the
  operations. What the module states is conditional: if an operation `Respects` its supplied
  footprint (unwritten loci are kept, written loci depend only on read loci) then disjointness
  of the supplied footprints gives commutation. `lying_footprint_fails` shows that the
  supplied footprint cannot be dropped from that reading;
* the guard of an event (`Guarded.guard`) is a supplied Bool function that depends only on the
  footprint's read loci (`Guarded.guard_reads`);
* chosen readouts of the tape section: the tape is the list of visited data (`tapeBy`), the
  schedule is a Bool-valued function of the datum (`alt`, `altM`), and the readout that
  forgets repeats is `destutter`; the two loci are two points with the flip.

What is carried, with the differences from the legacy:
* `unpack3_pack3`, `pack3_lt`, `unpack3_lt`: the packed encoding of three coordinates, built
  from the two-coordinate `pack2` (`hi_pack`, `lo_pack`, `pack2_lt`, `hi_lt`, `lo_lt`);
  the legacy states one packed formula; here it is the composite of two `pack2` steps;
* `disjoint_commutes` is stated for supplied footprints and `Respects`; the legacy phrasing
  "Respects = preserves unwritten plus reads-only dependence" is the definition used here.
  The coordinate updates `updAt` respect the one-locus footprint `single`
  (`updAt_respects`), so their preservation of other coordinates and their pairwise
  commutation (`updAt_commute`) are derived from `disjoint_commutes`, not stated by unfolding;
* `interferes_symm`, `isDisjoint_symm`, `single_pairwise_disjoint`: symmetry and the pairwise
  disjointness of the three one-locus footprints;
* `write_write_conflict` and `read_write_conflict`: two concrete interfering pairs whose
  operations each respect their footprint and do not commute at a decided state, so
  disjointness cannot be dropped from `disjoint_commutes`;
* `left_right_comm` for `pack2 m a b = m * a + b`: the left and right moves commute for every
  `f` and every `g` that keeps the second coordinate below `m`. The spec text "for any f, g"
  is slightly too strong: `left_right_needs_range` decides a `g` leaving the range for which
  the square fails. The legacy assumed `0 < m`; the proof here also covers `m = 0`, so that
  hypothesis is dropped. `coupling_breaks_the_square` and `uncoupled_square_holds` carry the
  coupled move and its uncoupled contrast;
* `alt_tape`, `alt_mirror_tape`, `square_on_the_outcome`, `square_fails_on_the_tape`,
  `locus1_is_its_own_run`, `locus2_is_its_own_run` (and the mirror schedule versions): two
  schedules reach the same datum after two steps and record different tapes; the destuttered
  projection to one locus equals the solo run. The legacy runs on a control machine; here the
  step is the explicit composite `stepWith`, so only the order-on-tape claim is carried;
* THE ADAPTER: `Guarded` events over `State3` with the step `stepOf : S -> E -> Option S`
  (a refused guard gives `none`). `guarded_pair_commutes` derives
  `run step s [x, y] = run step s [y, x]` from disjoint footprints, and
  `footprint_swap_preserves_run` feeds it to `commuting_swap_preserves_run`, so two events with
  disjoint footprints can be exchanged anywhere in a legal word. The fixture `Ev` (`evFix`)
  instantiates it; `fixture_swap_in_context` is a decided application, `fixture_refusal_agrees`
  shows both orders refuse together, and `interfering_events_do_not_commute` shows the
  hypothesis is needed (the events `b` and `c` read and write the same locus `m`).

Atlas ledger row R-MAZURKIEWICZ: only the order-on-tape claim is carried here (the same
datum, different tapes: `square_on_the_outcome`, `square_fails_on_the_tape`). The full trace
quotient (equivalence of words up to commuting independent letters, and the projection
property for every word) is NOT carried and not supplied. The atlas is not edited by this
module.

Not carried: the legacy `obs_one_locus` (bound to the legacy product and schedule machine),
the legacy `prodSetting` and its `Control` machine, footprints derived from operations,
more than three loci, any statement about a scheduler choosing between enabled operations.

Negative fixtures: `write_write_conflict`, `read_write_conflict` (disjointness is needed),
`lying_footprint_fails` (`Respects` is needed), `left_right_needs_range` (range of `g`),
`coupling_breaks_the_square` (locality of both operations), `interfering_events_do_not_commute`
(disjoint footprints are needed for the adapter), `guard_reads_needed` (the `guard_reads` field is
needed: a guard reading outside its footprint breaks the square). No minimum or lower bound is stated.
-/

namespace WitnessedDifference.FootprintCommutation

open WitnessedDifference.GuardedHistoryCoherence

/-! ## 1. Packing coordinates -/

/-- Pack `(a, b)` with `b < m` into one number. -/
def pack2 (m a b : Nat) : Nat := m * a + b

/-- First coordinate of a packed number. -/
def hiOf (m x : Nat) : Nat := x / m

/-- Second coordinate of a packed number. -/
def loOf (m x : Nat) : Nat := x % m

theorem hi_pack {m a b : Nat} (hm : 0 < m) (hb : b < m) : hiOf m (pack2 m a b) = a := by
  unfold hiOf pack2
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]

theorem lo_pack {m a b : Nat} (hb : b < m) : loOf m (pack2 m a b) = b := by
  unfold loOf pack2
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

theorem pack2_lt {m n a b : Nat} (ha : a < n) (hb : b < m) : pack2 m a b < n * m := by
  have h1 : m * (a + 1) ≤ m * n := Nat.mul_le_mul_left m ha
  have h2 : m * (a + 1) = m * a + m := Nat.mul_succ m a
  have h3 : n * m = m * n := Nat.mul_comm n m
  unfold pack2
  omega

theorem hi_lt {m n x : Nat} (hx : x < n * m) : hiOf m x < n := by
  unfold hiOf
  rcases Nat.lt_or_ge (x / m) n with h | h
  · exact h
  · have h1 : n * m ≤ x / m * m := Nat.mul_le_mul_right m h
    have h2 : x / m * m ≤ x := Nat.div_mul_le_self x m
    exact absurd (Nat.lt_of_lt_of_le hx (Nat.le_trans h1 h2)) (Nat.lt_irrefl x)

theorem lo_lt {m x : Nat} (hm : 0 < m) : loOf m x < m := Nat.mod_lt x hm

/-- Three coordinates. The names follow the legacy: two locus coordinates and a third. -/
structure State3 where
  l1 : Nat
  l2 : Nat
  m : Nat
  deriving DecidableEq

/-- Pack three coordinates with capacities `n2` (for `l2`) and `nm` (for `m`). -/
def pack3 (n2 nm : Nat) (s : State3) : Nat := pack2 nm (pack2 n2 s.l1 s.l2) s.m

/-- The inverse readout of `pack3`. -/
def unpack3 (n2 nm x : Nat) : State3 :=
  ⟨hiOf n2 (hiOf nm x), loOf n2 (hiOf nm x), loOf nm x⟩

theorem unpack3_pack3 {n2 nm : Nat} (hn2 : 0 < n2) (hnm : 0 < nm) (s : State3)
    (h2 : s.l2 < n2) (hm : s.m < nm) : unpack3 n2 nm (pack3 n2 nm s) = s := by
  cases s with
  | mk a b c =>
    simp only [unpack3, pack3] at *
    rw [hi_pack hnm hm, hi_pack hn2 h2, lo_pack h2, lo_pack hm]

theorem pack3_lt {n1 n2 nm : Nat} (s : State3) (h1 : s.l1 < n1) (h2 : s.l2 < n2)
    (hm : s.m < nm) : pack3 n2 nm s < n1 * n2 * nm :=
  pack2_lt (pack2_lt h1 h2) hm

theorem unpack3_lt {n1 n2 nm x : Nat} (h2 : 0 < n2) (hm : 0 < nm) (hx : x < n1 * n2 * nm) :
    (unpack3 n2 nm x).l1 < n1 ∧ (unpack3 n2 nm x).l2 < n2 ∧ (unpack3 n2 nm x).m < nm :=
  ⟨hi_lt (hi_lt hx), lo_lt h2, lo_lt hm⟩

/-! ## 2. Loci, footprints, disjointness -/

/-- The three loci of `State3`. -/
inductive Locus where
  | l1 | l2 | m
  deriving DecidableEq

/-- The value at a locus. -/
def get (s : State3) : Locus → Nat
  | .l1 => s.l1
  | .l2 => s.l2
  | .m => s.m

theorem ext {s t : State3} (h : ∀ x, get s x = get t x) : s = t := by
  cases s with
  | mk a b c =>
    cases t with
    | mk a' b' c' =>
      have e1 : a = a' := h .l1
      have e2 : b = b' := h .l2
      have e3 : c = c' := h .m
      rw [e1, e2, e3]

/-- A footprint: which loci an operation reads and which it writes. SUPPLIED flags. -/
structure Footprint where
  reads : Locus → Bool
  writes : Locus → Bool

/-- Footprint of an operation touching only locus `i` (reads and writes it). -/
def single (i : Locus) : Footprint := ⟨fun x => decide (x = i), fun x => decide (x = i)⟩

/-- Bernstein interference at one locus: a write meets the other side's read or write. -/
def locusInterferes (a b : Footprint) (x : Locus) : Bool :=
  (a.writes x && (b.reads x || b.writes x)) || (b.writes x && (a.reads x || a.writes x))

/-- Interference of two footprints at some locus. -/
def interferes (a b : Footprint) : Bool :=
  locusInterferes a b .l1 || locusInterferes a b .l2 || locusInterferes a b .m

/-- Bernstein disjointness. -/
def isDisjoint (a b : Footprint) : Bool := !(interferes a b)

theorem locusInterferes_symm (a b : Footprint) (x : Locus) :
    locusInterferes a b x = locusInterferes b a x := by
  unfold locusInterferes
  exact Bool.or_comm _ _

theorem interferes_symm (a b : Footprint) : interferes a b = interferes b a := by
  unfold interferes
  rw [locusInterferes_symm a b .l1, locusInterferes_symm a b .l2, locusInterferes_symm a b .m]

theorem isDisjoint_symm (a b : Footprint) : isDisjoint a b = isDisjoint b a := by
  unfold isDisjoint
  rw [interferes_symm a b]

theorem single_pairwise_disjoint (i j : Locus) (h : i ≠ j) :
    isDisjoint (single i) (single j) = true := by
  cases i <;> cases j <;> first | exact absurd rfl h | decide

theorem single_self_interferes (i : Locus) : isDisjoint (single i) (single i) = false := by
  cases i <;> decide

theorem bool_three (p q r : Bool) (h : (!(p || q || r)) = true) :
    p = false ∧ q = false ∧ r = false := by
  revert h
  cases p <;> cases q <;> cases r <;> decide

theorem bool_four : ∀ aw ar bw br : Bool,
    ((aw && (br || bw)) || (bw && (ar || aw))) = false →
      (aw = true → bw = false ∧ br = false) ∧ (bw = true → aw = false ∧ ar = false) := by
  decide

/-- Per-locus reading of disjointness. -/
theorem disjoint_at {a b : Footprint} (h : isDisjoint a b = true) (x : Locus) :
    (a.writes x = true → b.writes x = false ∧ b.reads x = false) ∧
      (b.writes x = true → a.writes x = false ∧ a.reads x = false) := by
  unfold isDisjoint interferes at h
  have h3 := bool_three _ _ _ h
  have hx : locusInterferes a b x = false := by
    cases x
    · exact h3.1
    · exact h3.2.1
    · exact h3.2.2
  exact bool_four _ _ _ _ hx

/-! ## 3. Respecting a footprint, and the square -/

/-- Two states agree on the loci flagged by `p`. -/
def Agree (p : Locus → Bool) (s t : State3) : Prop := ∀ x, p x = true → get s x = get t x

/-- An operation respects a supplied footprint: it keeps every locus it does not write, and
what it writes depends only on the loci it reads. -/
structure Respects (fp : Footprint) (op : State3 → State3) : Prop where
  unwritten : ∀ s x, fp.writes x = false → get (op s) x = get s x
  from_reads : ∀ s t, Agree fp.reads s t → ∀ x, fp.writes x = true → get (op s) x = get (op t) x

theorem disjoint_commutes {a b : Footprint} {f g : State3 → State3}
    (h : isDisjoint a b = true) (hf : Respects a f) (hg : Respects b g) (s : State3) :
    f (g s) = g (f s) := by
  apply ext
  intro x
  have hd := disjoint_at h x
  have keepA : ∀ y, a.reads y = true → get (g s) y = get s y := by
    intro y hy
    apply hg.unwritten
    cases hw : b.writes y
    · rfl
    · have := ((disjoint_at h y).2 hw).2
      rw [hy] at this
      cases this
  have keepB : ∀ y, b.reads y = true → get (f s) y = get s y := by
    intro y hy
    apply hf.unwritten
    cases hw : a.writes y
    · rfl
    · have := ((disjoint_at h y).1 hw).2
      rw [hy] at this
      cases this
  cases hwa : a.writes x
  · cases hwb : b.writes x
    · rw [hf.unwritten _ x hwa, hg.unwritten _ x hwb, hg.unwritten _ x hwb, hf.unwritten _ x hwa]
    · have hwa' : a.writes x = false := hwa
      rw [hf.unwritten _ x hwa']
      exact (hg.from_reads (f s) s keepB x hwb).symm
  · have hwb : b.writes x = false := (hd.1 hwa).1
    rw [hg.unwritten _ x hwb]
    exact hf.from_reads (g s) s keepA x hwa

/-- A coordinate update at locus `i`. -/
def updAt (i : Locus) (f : Nat → Nat) (s : State3) : State3 :=
  match i with
  | .l1 => ⟨f s.l1, s.l2, s.m⟩
  | .l2 => ⟨s.l1, f s.l2, s.m⟩
  | .m => ⟨s.l1, s.l2, f s.m⟩

theorem updAt_respects (i : Locus) (f : Nat → Nat) : Respects (single i) (updAt i f) := by
  refine ⟨?_, ?_⟩
  · intro s x hx
    cases i <;> cases x <;> first | rfl | exact absurd hx (by decide)
  · intro s t h x hx
    have hi := h i (by cases i <;> decide)
    cases i <;> cases x <;> first | exact absurd hx (by decide) | skip
    · show f s.l1 = f t.l1
      rw [show s.l1 = t.l1 from hi]
    · show f s.l2 = f t.l2
      rw [show s.l2 = t.l2 from hi]
    · show f s.m = f t.m
      rw [show s.m = t.m from hi]

/-- Updates at two different loci commute, derived from the footprint square. -/
theorem updAt_commute (i j : Locus) (h : i ≠ j) (f g : Nat → Nat) (s : State3) :
    updAt i f (updAt j g s) = updAt j g (updAt i f s) :=
  disjoint_commutes (single_pairwise_disjoint i j h) (updAt_respects i f) (updAt_respects j g) s

/-! ## 4. Conflicts: the square needs disjointness and a truthful footprint -/

/-- Write 1 to the first locus. -/
def opW1 (s : State3) : State3 := ⟨1, s.l2, s.m⟩

/-- Write 2 to the first locus. -/
def opW2 (s : State3) : State3 := ⟨2, s.l2, s.m⟩

/-- Footprint of a blind write to the first locus. -/
def fpWrite1 : Footprint := ⟨fun _ => false, fun x => decide (x = .l1)⟩

theorem opW1_respects : Respects fpWrite1 opW1 := by
  refine ⟨?_, ?_⟩
  · intro s x hx
    cases x <;> first | rfl | exact absurd hx (by decide)
  · intro s t _ x hx
    cases x <;> first | rfl | exact absurd hx (by decide)

theorem opW2_respects : Respects fpWrite1 opW2 := by
  refine ⟨?_, ?_⟩
  · intro s x hx
    cases x <;> first | rfl | exact absurd hx (by decide)
  · intro s t _ x hx
    cases x <;> first | rfl | exact absurd hx (by decide)

theorem write_write_conflict :
    isDisjoint fpWrite1 fpWrite1 = false ∧ Respects fpWrite1 opW1 ∧ Respects fpWrite1 opW2 ∧
      opW1 (opW2 ⟨0, 0, 0⟩) ≠ opW2 (opW1 ⟨0, 0, 0⟩) :=
  ⟨by decide, opW1_respects, opW2_respects, by decide⟩

/-- Read `m` and write it into the first locus. -/
def opCopyM (s : State3) : State3 := ⟨s.m, s.l2, s.m⟩

/-- Increment `m`. -/
def opIncM (s : State3) : State3 := ⟨s.l1, s.l2, s.m + 1⟩

def fpCopyM : Footprint := ⟨fun x => decide (x = .m), fun x => decide (x = .l1)⟩

theorem opCopyM_respects : Respects fpCopyM opCopyM := by
  refine ⟨?_, ?_⟩
  · intro s x hx
    cases x <;> first | rfl | exact absurd hx (by decide)
  · intro s t h x hx
    have hm := h .m (by decide)
    cases x <;> first | exact absurd hx (by decide) | skip
    show s.m = t.m
    exact hm

theorem opIncM_respects : Respects (single .m) opIncM :=
  updAt_respects .m (fun v => v + 1)

theorem read_write_conflict :
    isDisjoint fpCopyM (single .m) = false ∧ Respects fpCopyM opCopyM ∧
      Respects (single .m) opIncM ∧ opCopyM (opIncM ⟨0, 0, 0⟩) ≠ opIncM (opCopyM ⟨0, 0, 0⟩) :=
  ⟨by decide, opCopyM_respects, opIncM_respects, by decide⟩

/-- A footprint that claims nothing is touched. -/
def fpEmpty : Footprint := ⟨fun _ => false, fun _ => false⟩

/-- Empty footprints are disjoint from each other, yet the operations they are attached to
do not commute: the supplied footprint is not a property of the operation. -/
theorem lying_footprint_fails :
    isDisjoint fpEmpty fpEmpty = true ∧ ¬ Respects fpEmpty opW1 ∧ ¬ Respects fpEmpty opW2 ∧
      opW1 (opW2 ⟨0, 0, 0⟩) ≠ opW2 (opW1 ⟨0, 0, 0⟩) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro h
    exact absurd (h.unwritten ⟨0, 0, 0⟩ .l1 rfl) (by decide)
  · intro h
    exact absurd (h.unwritten ⟨0, 0, 0⟩ .l1 rfl) (by decide)

/-! ## 5. The two-locus square on the packed number -/

/-- Move at the first coordinate. -/
def leftOp (m : Nat) (f : Nat → Nat) (x : Nat) : Nat := pack2 m (f (hiOf m x)) (loOf m x)

/-- Move at the second coordinate. -/
def rightOp (m : Nat) (g : Nat → Nat) (x : Nat) : Nat := pack2 m (hiOf m x) (g (loOf m x))

theorem left_right_comm {m : Nat} (f g : Nat → Nat) (hg : ∀ b, b < m → g b < m) (x : Nat) :
    leftOp m f (rightOp m g x) = rightOp m g (leftOp m f x) := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0
    simp only [leftOp, rightOp, pack2, hiOf, loOf, Nat.mod_zero, Nat.div_zero, Nat.zero_mul,
      Nat.zero_add]
  · have hB : loOf m x < m := lo_lt hm
    have hgB : g (loOf m x) < m := hg _ hB
    simp only [leftOp, rightOp]
    rw [hi_pack hm hgB, lo_pack hgB, hi_pack hm hB, lo_pack hB]

/-- The two-point flip. -/
def flipB (b : Nat) : Nat := if b = 0 then 1 else 0

theorem flipB_lt : ∀ b, b < 2 → flipB b < 2 := by decide

theorem uncoupled_square_holds (x : Nat) :
    leftOp 2 flipB (rightOp 2 flipB x) = rightOp 2 flipB (leftOp 2 flipB x) :=
  left_right_comm flipB flipB flipB_lt x

/-- A move of the second coordinate that leaves its range. -/
def escape (_ : Nat) : Nat := 2

theorem left_right_needs_range :
    ¬ (∀ b, b < 2 → escape b < 2) ∧
      leftOp 2 (fun _ => 0) (rightOp 2 escape 0) ≠ rightOp 2 escape (leftOp 2 (fun _ => 0) 0) :=
  ⟨by decide, by decide⟩

/-- A coupled move: it reads the second coordinate to set the first. -/
def coupleOp (m x : Nat) : Nat := pack2 m (loOf m x) (loOf m x)

theorem coupling_breaks_the_square :
    coupleOp 2 (rightOp 2 flipB 0) ≠ rightOp 2 flipB (coupleOp 2 0) := by decide

/-! ## 6. The square on the outcome, its failure on the tape -/

/-- One step of the two-point, two-locus system: `true` moves the first coordinate. -/
def stepWith (sch : Nat → Bool) (x : Nat) : Nat :=
  if sch x = true then leftOp 2 flipB x else rightOp 2 flipB x

/-- Move the first coordinate when the coordinates agree, the second otherwise. -/
def alt (x : Nat) : Bool := decide (hiOf 2 x = loOf 2 x)

/-- The mirror schedule. -/
def altM (x : Nat) : Bool := !(alt x)

/-- The tape of `n` steps of `f` from `x`: the visited data in order. -/
def tapeBy (f : Nat → Nat) : Nat → Nat → List Nat
  | 0, x => [x]
  | n + 1, x => x :: tapeBy f n (f x)

/-- Adjacent repeats removed from the tail, given the previous entry. -/
def dedupAfter (prev : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = prev then dedupAfter prev xs else x :: dedupAfter x xs

/-- Forget adjacent repeats. -/
def destutter : List Nat → List Nat
  | [] => []
  | x :: xs => x :: dedupAfter x xs

/-- First-coordinate reading of a tape. -/
def locus1 (m : Nat) (l : List Nat) : List Nat := l.map (hiOf m)

/-- Second-coordinate reading of a tape. -/
def locus2 (m : Nat) (l : List Nat) : List Nat := l.map (loOf m)

theorem alt_tape : tapeBy (stepWith alt) 4 0 = [0, 2, 3, 1, 0] := by decide

theorem alt_mirror_tape : tapeBy (stepWith altM) 4 0 = [0, 1, 3, 2, 0] := by decide

theorem square_on_the_outcome :
    (tapeBy (stepWith alt) 2 0).getLast? = (tapeBy (stepWith altM) 2 0).getLast? := by decide

theorem square_fails_on_the_tape :
    tapeBy (stepWith alt) 2 0 ≠ tapeBy (stepWith altM) 2 0 := by decide

theorem solo_tape : tapeBy flipB 2 0 = [0, 1, 0] := by decide

theorem locus1_stutters : locus1 2 (tapeBy (stepWith alt) 4 0) = [0, 1, 1, 0, 0] := by decide

theorem locus2_stutters : locus2 2 (tapeBy (stepWith alt) 4 0) = [0, 0, 1, 1, 0] := by decide

theorem locus1_is_its_own_run :
    destutter (locus1 2 (tapeBy (stepWith alt) 4 0)) = tapeBy flipB 2 0 := by decide

theorem locus2_is_its_own_run :
    destutter (locus2 2 (tapeBy (stepWith alt) 4 0)) = tapeBy flipB 2 0 := by decide

theorem mirror_locus_runs :
    destutter (locus1 2 (tapeBy (stepWith altM) 4 0)) = tapeBy flipB 2 0 ∧
      destutter (locus2 2 (tapeBy (stepWith altM) 4 0)) = tapeBy flipB 2 0 := by decide

/-! ## 7. The adapter to `commuting_swap_preserves_run` -/

/-- An event over `State3`: an operation with a guard, both respecting a supplied footprint. -/
structure Guarded where
  op : State3 → State3
  guard : State3 → Bool
  fp : Footprint
  respects : Respects fp op
  guard_reads : ∀ s t, Agree fp.reads s t → guard s = guard t

/-- The `Option`-valued step: a refused guard gives `none`. -/
def stepOf {E : Type} (ev : E → Guarded) (s : State3) (e : E) : Option State3 :=
  if (ev e).guard s = true then some ((ev e).op s) else none

/-- A guard is unchanged by an event whose writes miss the guard's reads. -/
theorem guard_after {a b : Guarded} (h : isDisjoint a.fp b.fp = true) (s : State3) :
    b.guard (a.op s) = b.guard s := by
  apply b.guard_reads
  intro y hy
  apply a.respects.unwritten
  cases hw : a.fp.writes y
  · rfl
  · have := ((disjoint_at h y).1 hw).2
    rw [hy] at this
    cases this

theorem guarded_pair_commutes {E : Type} (ev : E → Guarded) (x y : E)
    (h : isDisjoint (ev x).fp (ev y).fp = true) (s : State3) :
    run (stepOf ev) s [x, y] = run (stepOf ev) s [y, x] := by
  have c := disjoint_commutes h (ev x).respects (ev y).respects s
  have gy := guard_after (a := ev x) (b := ev y) h s
  have gx := guard_after (a := ev y) (b := ev x) (by rw [isDisjoint_symm]; exact h) s
  cases hx : (ev x).guard s <;> cases hy : (ev y).guard s <;>
    simp [run, stepOf, gx, gy, hx, hy, c]

/-- The adapter: the commutation hypothesis of `commuting_swap_preserves_run` is discharged
by disjoint footprints. -/
theorem footprint_swap_preserves_run {E : Type} (ev : E → Guarded) (x y : E)
    (h : isDisjoint (ev x).fp (ev y).fp = true) (pre post : List E) (s r : State3)
    (legal : run (stepOf ev) s (pre ++ x :: y :: post) = some r) :
    run (stepOf ev) s (pre ++ y :: x :: post) = some r :=
  commuting_swap_preserves_run (stepOf ev) x y (guarded_pair_commutes ev x y h) pre post s r legal

/-- Fixture events: `a` bumps `l1` below 2, `b` adds `m` into `l2`, `c` bumps `m`. -/
inductive Ev where
  | a | b | c

def fpB : Footprint := ⟨fun x => decide (x ≠ .l1), fun x => decide (x = .l2)⟩

def opB (s : State3) : State3 := ⟨s.l1, s.l2 + s.m, s.m⟩

theorem opB_respects : Respects fpB opB := by
  refine ⟨?_, ?_⟩
  · intro s x hx
    cases x <;> first | rfl | exact absurd hx (by decide)
  · intro s t h x hx
    have h2 := h .l2 (by decide)
    have hm := h .m (by decide)
    cases x <;> first | exact absurd hx (by decide) | skip
    show s.l2 + s.m = t.l2 + t.m
    rw [show s.l2 = t.l2 from h2, show s.m = t.m from hm]

def evFix : Ev → Guarded
  | .a => ⟨updAt .l1 (fun v => v + 1), fun s => decide (s.l1 < 2), single .l1,
      updAt_respects .l1 _, fun s t h => by
        have e : s.l1 = t.l1 := h .l1 (by decide)
        show decide (s.l1 < 2) = decide (t.l1 < 2)
        rw [e]⟩
  | .b => ⟨opB, fun _ => true, fpB, opB_respects, fun _ _ _ => rfl⟩
  | .c => ⟨updAt .m (fun v => v + 1), fun _ => true, single .m, updAt_respects .m _,
      fun _ _ _ => rfl⟩

theorem fixture_disjoint_pairs :
    isDisjoint (evFix .a).fp (evFix .b).fp = true ∧
      isDisjoint (evFix .a).fp (evFix .c).fp = true := by decide

theorem fixture_swap_in_context :
    run (stepOf evFix) ⟨0, 0, 1⟩ [Ev.c, Ev.a, Ev.b] = some ⟨1, 2, 2⟩ ∧
      run (stepOf evFix) ⟨0, 0, 1⟩ [Ev.c, Ev.b, Ev.a] = some ⟨1, 2, 2⟩ :=
  ⟨by decide,
    footprint_swap_preserves_run evFix Ev.a Ev.b (by decide) [Ev.c] [] ⟨0, 0, 1⟩ ⟨1, 2, 2⟩
      (by decide)⟩

theorem fixture_refusal_agrees :
    run (stepOf evFix) ⟨2, 0, 0⟩ [Ev.a, Ev.b] = none ∧
      run (stepOf evFix) ⟨2, 0, 0⟩ [Ev.b, Ev.a] = none := by decide

theorem interfering_events_do_not_commute :
    isDisjoint (evFix .b).fp (evFix .c).fp = false ∧
      run (stepOf evFix) ⟨0, 0, 1⟩ [Ev.b, Ev.c] ≠ run (stepOf evFix) ⟨0, 0, 1⟩ [Ev.c, Ev.b] := by
  decide

/-- A blind write of 5 to `l2`. -/
def opY (s : State3) : State3 := ⟨s.l1, 5, s.m⟩

def fpY : Footprint := ⟨fun _ => false, fun x => decide (x = .l2)⟩

theorem opY_respects : Respects fpY opY := by
  refine ⟨?_, ?_⟩
  · intro s x hx
    cases x <;> first | rfl | exact absurd hx (by decide)
  · intro s t _ x hx
    cases x <;> first | exact absurd hx (by decide) | rfl

/-- Events indexed by `Bool` whose second guard reads `l1`, outside its footprint. -/
def evLeak : Bool → (State3 → State3) × (State3 → Bool) × Footprint
  | false => (updAt .l1 (fun v => v + 1), fun _ => true, single .l1)
  | true => (opY, fun s => decide (s.l1 = 0), fpY)

def stepLeak (s : State3) (e : Bool) : Option State3 :=
  if (evLeak e).2.1 s = true then some ((evLeak e).1 s) else none

/-- Both operations respect disjoint footprints, but a guard that reads outside its
footprint (the `guard_reads` field fails) breaks the square: the field is needed. -/
theorem guard_reads_needed :
    isDisjoint (evLeak false).2.2 (evLeak true).2.2 = true ∧
      run stepLeak ⟨0, 0, 0⟩ [false, true] ≠ run stepLeak ⟨0, 0, 0⟩ [true, false] := by
  decide

end WitnessedDifference.FootprintCommutation
