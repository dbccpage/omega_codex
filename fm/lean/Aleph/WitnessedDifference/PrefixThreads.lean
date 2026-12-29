import WitnessedDifference.ObserverResolution

/-!
# Prefix threads, twin quotient and orbit eventual periodicity

Core-only reconstruction of the legacy repository `19L57G1` (revision
`217130a61a1c591d42f746f7508ffa27b6f7b03b`), from these paths:
`research/coherent_process_limits/lean/Limits.lean` (thread/sequence bijection, eventual
family, even subsystem, `shift_not_local`),
`research/coherent_process_limits/lean/Periodic.lean` (`eventually_periodic`),
`research/target_b_dynamics/lean/Limits.lean` and `.../Commute.lean` (the same threads, the
lifted pointwise step), `research/twin_pricing/lean/TwinRelation.lean` and
`research/twin_pricing/lean/QuotientTopology.lean` (twins, `TwinRel`, the quotient, the integer
valuation), with `research/coherent_process_limits/limits.py` and `CLAIMS.md` read for the
census and the topology claim (neither is carried).

Layer: formal distinction. It states facts about families of finite prefixes under the
forget-the-last-entry bond, about a quotient that identifies chosen pairs of threads, and about
orbits of a self-map of `[0, n)`. No interval identification is made: no map from threads to a
real interval or circle is defined or assumed, and the twin quotient is a quotient of sets only.

Carried: (1) `Stage c n = Fin n -> Fin c` with `bond` forgetting the last entry, `Thread c` the
compatible families, `ofSeq`/`toSeq` mutually inverse (`toSeq_ofSeq`, `ofSeq_toSeq`), so threads
are the sequences `Nat -> Fin c`. (2) A family over `Fin 2` that satisfies the bond from scale 2
on and is not compatible (`eventual_agrees`, `eventual_not_compatible`). (3) The even-scale
subsystem (`ebond` forgets two entries) with its own thread/sequence bijection
(`etoSeq_eofSeq`, `eofSeq_etoSeq`) and `restrictEven t = eofSeq (toSeq t)` (`restrictEven_eq`),
whence `restrictEven` is injective and onto (`restrictEven_injective`,
`restrictEven_surjective`). (4) The shift is not a function of the observed 2-prefix, on threads
(`shift_not_local`) and in the legacy list form (`shift_not_local_list`), with a contrast on a
3-prefix for threads (`shift_local_on_three_prefix_thread`) and for lists
(`shift_local_on_three_prefix`). (5) The pointwise step on stages commutes with the bond
(`bond_stepStage`, an unfolding helper closed by `rfl`), lifted to threads
(`toSeq_stepThread`, closed by unfolding; `stepThread_eq_ofSeq`, `stepThread_comp`). (6) Twins
`w.a.(c-1)^inf` and `w.(a+1).0^inf` (`twinLo`, `twinHi`, `a + 1 < c`): they agree below
coordinate `p`, differ at `p`, are distinct threads and are `TwinRel`-related
(`twins_distinct_and_related`); in `Quotient (twinSetoid c)` they are one point while their
cylinders at depth `p + 1` are disjoint (`twin_collapse_cylinders_disjoint`); distinct quotient
points have unrelated representatives (`unrelated_of_quotient_ne`, ONE direction only: the
converse implication is the quotient exactness and is not stated here); the integer valuation
`dval` of the two representations differs by exactly 1 at every depth `p + 1 + k`
(`dval_twin_diff`). (7) For `g` mapping `[0, n)` into itself and `x < n`, `orbit g x` satisfies
`orbit (i + k + t) = orbit (i + t)` for some `i`, `k` with `0 < k` and `i + k <= n`
(`orbit_eventually_periodic`), with the pigeonhole taken from
`WitnessedDifference.ObserverResolution.pigeonhole_resolution_limit` (collision ordered as
`i < j`); the `n`-cycle shows `i + k <= n` is attained and cannot be lowered
(`cycle_period_sum_ge`, `cycle_period_sum_eq`).

Admissions: `S0_lean_core_host`. Named choices: the carrier `Fin c` with `c` a `Nat`; the
bonding as restriction to a prefix (declared, not derived); `TwinRel` as the inductive
equivalence closure of the elementary twin pairs (a chosen relation; nothing says these are the
only identifications of interest); `Quotient` of that setoid as the twin quotient; the integer
valuation `dval` with base `c` (the carrier size) read off the first `m` entries; the successor
map `g : Nat -> Nat` restricted by hypothesis to `[0, n)`. Axioms: `funext`, `Subtype.ext` and
`Quotient.sound` bring `propext` and `Quot.sound`; these are expected and no other axiom is used.

Bounds: `orbit_eventually_periodic` gives an upper bound `i + k <= n` on the sum of the
preperiod and period, task: find a repetition of the orbit of `x` under a map of `[0, n)` into
itself; comparison class: every such `g` and `x < n`; cost measure: the number `i + k` of
orbit steps up to the repeated state. Its attainment over that class is
`cycle_period_sum_eq`: for the cyclic map on `[0, n)` from `0`, every admissible `(i, k)` has
`n <= i + k`, so the bound `n` cannot be lowered for a uniform statement.

Negative fixtures: `eventual_not_compatible` (agreement of the bond from scale 2 on does not
make a family a thread); `shift_not_local` against `shift_local_on_three_prefix_thread` (a 2-prefix is
too short a window, a 3-prefix is enough); `succ_orbit_not_periodic` (without the hypothesis
that `g` maps `[0, n)` into itself the periodicity fails); `twin_fixture_binary` and
`dval_fixture_binary` are decided instances of the twin statements over `Fin 2`.

Differences from the legacy statements. The legacy name `quotient_points_distinct_iff` states
one direction only; here it is `unrelated_of_quotient_ne`. The legacy twin valuation is base 2
over `Fin 2`; here it is for every base `c` and every `a + 1 < c`, with `Fin 2` as the decided
fixture (strengthened). `eventually_periodic` is restated over `Nat` values below `n` with an
explicit collision ordered `i < j` (restated). The legacy `bond_stepStage_commute` and
`toSeq_stepThread` hold by definitional unfolding; they are kept as helpers and the carried
content is `stepThread_eq_ofSeq` and `stepThread_comp` (restated). The legacy 192-run census is
replaced by the `n`-cycle (`cycle_period_sum_eq`).

Not carried: the fork/branching compatibility (it needs the legacy `Control`), every
topological claim (the product topology on threads, Cantor, Hausdorff, total disconnectedness:
declared only in the legacy, no statement here), the legacy quotient statements
`quotient_destroys_clopen_separation`, `locally_constant_chain`,
`twin_collapse_predicate_transport` and `adjacent_cylinders_glue` (predicate-transport and
cylinder-gluing statements, not carried, no theorem here states them), the legacy
`distinct_quotient_points_representatives_non_equivalent` (carried only as
`unrelated_of_quotient_ne`), the 192-run census, any identification of a
thread space with an interval or circle. OPEN: the general cofinal restriction (only the even
reindexing is carried); the relation between `TwinRel` and the dyadic towers of
`WitnessedDifference.DyadicPresentation` (not imported).
-/

namespace WitnessedDifference.PrefixThreads

/-! ## 1. Stages, bond, threads and sequences -/

/-- Stage `n` over the carrier `Fin c`: words of length `n`. -/
abbrev Stage (c n : Nat) : Type := Fin n → Fin c

/-- The bond forgets the last entry of a word of length `n + 1`. -/
def bond {c : Nat} (n : Nat) (w : Stage c (n + 1)) : Stage c n :=
  fun i => w ⟨i.1, Nat.lt_succ_of_lt i.2⟩

/-- A thread is a family of stages, each the bond of the next. -/
def Thread (c : Nat) : Type := {f : (n : Nat) → Stage c n // ∀ n, bond n (f (n + 1)) = f n}

/-- The sequence read off a thread: entry `i` is the last entry at scale `i + 1`. -/
def toSeq {c : Nat} (t : Thread c) (i : Nat) : Fin c :=
  t.1 (i + 1) ⟨i, Nat.lt_succ_self i⟩

/-- The thread of prefixes of a sequence. -/
def ofSeq {c : Nat} (s : Nat → Fin c) : Thread c :=
  ⟨fun _ i => s i.1, fun _ => rfl⟩

/-- A thread agrees with its smaller scales on shared entries. -/
theorem entry_stable {c : Nat} (t : Thread c) {n m : Nat} (h : n ≤ m) (i : Nat)
    (hn : i < n) (hm : i < m) : t.1 m ⟨i, hm⟩ = t.1 n ⟨i, hn⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => rfl
  | succ d ih =>
    exact (congrFun (t.2 (n + d)) ⟨i, by omega⟩).trans (ih (by omega) (by omega))

theorem toSeq_ofSeq {c : Nat} (s : Nat → Fin c) : toSeq (ofSeq s) = s := rfl

theorem ofSeq_toSeq {c : Nat} (t : Thread c) : ofSeq (toSeq t) = t := by
  apply Subtype.ext
  funext n i
  exact (entry_stable t (n := i.1 + 1) (m := n) (by have := i.2; omega) i.1
    (Nat.lt_succ_self i.1) i.2).symm

/-- Distinct sequences give distinct threads. -/
theorem toSeq_injective {c : Nat} {t u : Thread c} (h : toSeq t = toSeq u) : t = u := by
  rw [← ofSeq_toSeq t, ← ofSeq_toSeq u, h]

/-- Two sequences give the same thread only if they are equal. -/
theorem ofSeq_injective {c : Nat} {s r : Nat → Fin c} (h : ofSeq s = ofSeq r) : s = r := by
  rw [← toSeq_ofSeq s, ← toSeq_ofSeq r, h]

/-! ## 2. A family that is eventually compatible but not a thread -/

/-- Reading 1 at scale 1, 0 at every other scale. -/
def eventualFam (n : Nat) : Stage 2 n :=
  fun _ => if n = 1 then 1 else 0

theorem eventual_agrees (n : Nat) (hn : 2 ≤ n) :
    bond n (eventualFam (n + 1)) = eventualFam n := by
  funext i
  simp only [bond, eventualFam]
  rw [if_neg (by omega), if_neg (by omega)]

theorem eventual_not_compatible : ¬ ∀ n, bond n (eventualFam (n + 1)) = eventualFam n := by
  intro h
  have := congrFun (h 1) ⟨0, by decide⟩
  revert this
  decide

/-! ## 3. The even-scale subsystem -/

/-- The even bond forgets the last two entries. -/
def ebond {c : Nat} (m : Nat) (w : Stage c (2 * (m + 1))) : Stage c (2 * m) :=
  fun i => w ⟨i.1, by have := i.2; omega⟩

def EThread (c : Nat) : Type := {f : (m : Nat) → Stage c (2 * m) // ∀ m, ebond m (f (m + 1)) = f m}

def etoSeq {c : Nat} (e : EThread c) (i : Nat) : Fin c :=
  e.1 (i + 1) ⟨i, by omega⟩

def eofSeq {c : Nat} (s : Nat → Fin c) : EThread c :=
  ⟨fun _ i => s i.1, fun _ => rfl⟩

theorem eentry_stable {c : Nat} (e : EThread c) {n m : Nat} (h : n ≤ m) (i : Nat)
    (hn : i < 2 * n) (hm : i < 2 * m) : e.1 m ⟨i, hm⟩ = e.1 n ⟨i, hn⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => rfl
  | succ d ih =>
    exact (congrFun (e.2 (n + d)) ⟨i, by omega⟩).trans (ih (by omega) (by omega))

theorem etoSeq_eofSeq {c : Nat} (s : Nat → Fin c) : etoSeq (eofSeq s) = s := rfl

theorem eofSeq_etoSeq {c : Nat} (e : EThread c) : eofSeq (etoSeq e) = e := by
  apply Subtype.ext
  funext m i
  have hi := i.2
  show etoSeq e i.1 = e.1 m i
  unfold etoSeq
  by_cases h : m ≤ i.1 + 1
  · exact eentry_stable e (n := m) (m := i.1 + 1) h i.1 hi (by omega)
  · exact (eentry_stable e (n := i.1 + 1) (m := m) (by omega) i.1 (by omega) hi).symm

/-- Restriction of a thread to the even scales. -/
def restrictEven {c : Nat} (t : Thread c) : EThread c :=
  ⟨fun m => t.1 (2 * m), fun m => by
    funext i
    exact entry_stable t (n := 2 * m) (m := 2 * (m + 1)) (by omega) i.1 i.2
      (by have := i.2; omega)⟩

theorem restrictEven_eq {c : Nat} (t : Thread c) : restrictEven t = eofSeq (toSeq t) := by
  apply Subtype.ext
  funext m i
  have hi := i.2
  exact entry_stable t (n := i.1 + 1) (m := 2 * m) (by omega) i.1
    (Nat.lt_succ_self i.1) (by omega)

theorem restrictEven_injective {c : Nat} {t u : Thread c}
    (h : restrictEven t = restrictEven u) : t = u := by
  rw [restrictEven_eq, restrictEven_eq] at h
  have := congrArg etoSeq h
  rw [etoSeq_eofSeq, etoSeq_eofSeq] at this
  exact toSeq_injective this

theorem restrictEven_surjective {c : Nat} (e : EThread c) : ∃ t : Thread c, restrictEven t = e :=
  ⟨ofSeq (etoSeq e), by rw [restrictEven_eq, toSeq_ofSeq, eofSeq_etoSeq]⟩

/-! ## 4. The shift is not a function of the observed 2-prefix -/

/-- The 2-prefix of the shifted sequence of a thread. -/
def shiftPrefix {c : Nat} (t : Thread c) : Stage c 2 :=
  fun i => toSeq t (i.1 + 1)

/-- Two sequences over `Fin 2` with one 2-prefix and different shifted 2-prefixes. -/
def seqA (i : Nat) : Fin 2 := if i = 1 then 1 else 0

def seqB (i : Nat) : Fin 2 := if i = 1 ∨ i = 2 then 1 else 0

theorem shift_not_local :
    ¬ ∃ φ : Stage 2 2 → Stage 2 2, ∀ t : Thread 2, shiftPrefix t = φ (t.1 2) := by
  intro ⟨φ, h⟩
  have hp : (ofSeq seqA).1 2 = (ofSeq seqB).1 2 := by
    funext i
    revert i
    decide
  have h1 := h (ofSeq seqA)
  have h2 := h (ofSeq seqB)
  rw [← hp] at h2
  have e := congrFun (h1.trans h2.symm) ⟨1, by decide⟩
  revert e
  decide

/-- The legacy list form: no `φ` with `(t.drop 1).take 2 = φ (t.take 2)` for every list. -/
theorem shift_not_local_list :
    ¬ ∃ φ : List Nat → List Nat, ∀ t : List Nat, (t.drop 1).take 2 = φ (t.take 2) := by
  intro ⟨φ, h⟩
  have e : [1, 2] = [1, 0] := (h [0, 1, 2]).trans (h [0, 1, 0]).symm
  cases e

/-- A 3-prefix does determine the shifted 2-prefix. -/
theorem shift_local_on_three_prefix :
    ∃ φ : List Nat → List Nat, ∀ t : List Nat, (t.drop 1).take 2 = φ (t.take 3) :=
  ⟨fun l => (l.drop 1).take 2, fun t => by
    cases t with
    | nil => rfl
    | cons a t =>
      cases t with
      | nil => rfl
      | cons b t =>
        cases t with
        | nil => rfl
        | cons d t => rfl⟩

/-- The 3-prefix contrast on threads: the shifted 2-prefix is a function of the 3-prefix. -/
theorem shift_local_on_three_prefix_thread :
    ∃ φ : Stage 2 3 → Stage 2 2, ∀ t : Thread 2, shiftPrefix t = φ (t.1 3) :=
  ⟨fun w i => w ⟨i.1 + 1, by have := i.2; omega⟩, fun t => by
    funext i
    have hi := i.2
    exact (entry_stable t (n := i.1 + 2) (m := 3) (by omega) (i.1 + 1)
      (by omega) (by omega)).symm⟩

/-! ## 5. A pointwise step commuting with the bond -/

/-- Apply `F` to every entry of a word. -/
def stepStage {c : Nat} (F : Fin c → Fin c) (n : Nat) (w : Stage c n) : Stage c n :=
  fun i => F (w i)

/-- The stage-level square, closed by unfolding; a helper. -/
theorem bond_stepStage {c : Nat} (F : Fin c → Fin c) (n : Nat) (w : Stage c (n + 1)) :
    bond n (stepStage F (n + 1) w) = stepStage F n (bond n w) := rfl

/-- The step lifted to threads. -/
def stepThread {c : Nat} (F : Fin c → Fin c) (t : Thread c) : Thread c :=
  ⟨fun n => stepStage F n (t.1 n), fun n => by
    rw [bond_stepStage, t.2 n]⟩

/-- Reading the stepped thread entrywise (closed by unfolding). -/
theorem toSeq_stepThread {c : Nat} (F : Fin c → Fin c) (t : Thread c) (i : Nat) :
    toSeq (stepThread F t) i = F (toSeq t i) := rfl

theorem stepThread_eq_ofSeq {c : Nat} (F : Fin c → Fin c) (t : Thread c) :
    stepThread F t = ofSeq (fun i => F (toSeq t i)) :=
  toSeq_injective (funext fun i => toSeq_stepThread F t i)

theorem stepThread_comp {c : Nat} (F G : Fin c → Fin c) (t : Thread c) :
    stepThread G (stepThread F t) = stepThread (fun a => G (F a)) t := by
  apply toSeq_injective
  funext i
  rfl

/-! ## 6. Twins and the twin quotient -/

/-- The lower twin `w . a . (c-1)^inf`, with the first difference at coordinate `p`. -/
def twinLo (c p : Nat) (w : Nat → Fin c) (a : Nat) (ha : a + 1 < c) : Nat → Fin c :=
  fun i => if i < p then w i else if i = p then ⟨a, by omega⟩ else ⟨c - 1, by omega⟩

/-- The upper twin `w . (a+1) . 0^inf`. -/
def twinHi (c p : Nat) (w : Nat → Fin c) (a : Nat) (ha : a + 1 < c) : Nat → Fin c :=
  fun i => if i < p then w i else if i = p then ⟨a + 1, ha⟩ else ⟨0, by omega⟩

theorem twinLo_below {c p : Nat} {w : Nat → Fin c} {a : Nat} {ha : a + 1 < c} {i : Nat}
    (h : i < p) : twinLo c p w a ha i = w i := by
  unfold twinLo
  rw [if_pos h]

theorem twinHi_below {c p : Nat} {w : Nat → Fin c} {a : Nat} {ha : a + 1 < c} {i : Nat}
    (h : i < p) : twinHi c p w a ha i = w i := by
  unfold twinHi
  rw [if_pos h]

theorem twinLo_at {c p : Nat} {w : Nat → Fin c} {a : Nat} {ha : a + 1 < c} :
    (twinLo c p w a ha p).1 = a := by
  unfold twinLo
  rw [if_neg (Nat.lt_irrefl p), if_pos rfl]

theorem twinHi_at {c p : Nat} {w : Nat → Fin c} {a : Nat} {ha : a + 1 < c} :
    (twinHi c p w a ha p).1 = a + 1 := by
  unfold twinHi
  rw [if_neg (Nat.lt_irrefl p), if_pos rfl]

theorem twinLo_above {c p : Nat} {w : Nat → Fin c} {a : Nat} {ha : a + 1 < c} {i : Nat}
    (h : p < i) : (twinLo c p w a ha i).1 = c - 1 := by
  unfold twinLo
  rw [if_neg (by omega), if_neg (by omega)]

theorem twinHi_above {c p : Nat} {w : Nat → Fin c} {a : Nat} {ha : a + 1 < c} {i : Nat}
    (h : p < i) : (twinHi c p w a ha i).1 = 0 := by
  unfold twinHi
  rw [if_neg (by omega), if_neg (by omega)]

/-- Identification of threads: the equivalence closure of the elementary twin pairs
(an admission: chosen relation). -/
inductive TwinRel (c : Nat) : Thread c → Thread c → Prop where
  | elem (p : Nat) (w : Nat → Fin c) (a : Nat) (ha : a + 1 < c) :
      TwinRel c (ofSeq (twinLo c p w a ha)) (ofSeq (twinHi c p w a ha))
  | refl (t : Thread c) : TwinRel c t t
  | symm {t u : Thread c} : TwinRel c t u → TwinRel c u t
  | trans {t u v : Thread c} : TwinRel c t u → TwinRel c u v → TwinRel c t v

def twinSetoid (c : Nat) : Setoid (Thread c) :=
  ⟨TwinRel c, ⟨TwinRel.refl, TwinRel.symm, TwinRel.trans⟩⟩

/-- The twin quotient. -/
def TwinQuotient (c : Nat) : Type := Quotient (twinSetoid c)

def toQuotient {c : Nat} (t : Thread c) : TwinQuotient c := Quotient.mk (twinSetoid c) t

theorem twins_distinct_and_related (c p : Nat) (w : Nat → Fin c) (a : Nat) (ha : a + 1 < c) :
    (∀ i, i < p → toSeq (ofSeq (twinLo c p w a ha)) i = toSeq (ofSeq (twinHi c p w a ha)) i) ∧
    toSeq (ofSeq (twinLo c p w a ha)) p ≠ toSeq (ofSeq (twinHi c p w a ha)) p ∧
    ofSeq (twinLo c p w a ha) ≠ ofSeq (twinHi c p w a ha) ∧
    TwinRel c (ofSeq (twinLo c p w a ha)) (ofSeq (twinHi c p w a ha)) := by
  have hne : twinLo c p w a ha p ≠ twinHi c p w a ha p := by
    intro h
    have := congrArg Fin.val h
    rw [twinLo_at, twinHi_at] at this
    omega
  refine ⟨fun i hi => ?_, hne, fun h => hne (congrFun (congrArg toSeq h) p),
    TwinRel.elem p w a ha⟩
  show twinLo c p w a ha i = twinHi c p w a ha i
  rw [twinLo_below hi, twinHi_below hi]

/-- The cylinder of a word `u` of length `n`: threads whose stage `n` is `u`. -/
def Cyl {c : Nat} (n : Nat) (u : Stage c n) (t : Thread c) : Prop := t.1 n = u

/-- The `n`-prefix of a sequence. -/
def prefixOf {c : Nat} (s : Nat → Fin c) (n : Nat) : Stage c n := fun i => s i.1

theorem twin_collapse_cylinders_disjoint (c p : Nat) (w : Nat → Fin c) (a : Nat)
    (ha : a + 1 < c) :
    toQuotient (ofSeq (twinLo c p w a ha)) = toQuotient (ofSeq (twinHi c p w a ha)) ∧
    Cyl (p + 1) (prefixOf (twinLo c p w a ha) (p + 1)) (ofSeq (twinLo c p w a ha)) ∧
    Cyl (p + 1) (prefixOf (twinHi c p w a ha) (p + 1)) (ofSeq (twinHi c p w a ha)) ∧
    ∀ t : Thread c, ¬ (Cyl (p + 1) (prefixOf (twinLo c p w a ha) (p + 1)) t ∧
      Cyl (p + 1) (prefixOf (twinHi c p w a ha) (p + 1)) t) := by
  refine ⟨Quotient.sound (TwinRel.elem p w a ha), rfl, rfl, ?_⟩
  intro t ⟨h1, h2⟩
  have e := congrFun (h1.symm.trans h2) ⟨p, Nat.lt_succ_self p⟩
  have := congrArg Fin.val e
  simp only [prefixOf] at this
  rw [twinLo_at, twinHi_at] at this
  omega

/-- One direction only: distinct quotient points have unrelated representatives. -/
theorem unrelated_of_quotient_ne {c : Nat} {t u : Thread c}
    (h : toQuotient t ≠ toQuotient u) : ¬ TwinRel c t u :=
  fun r => h (Quotient.sound r)

/-- Integer value of the first `m` entries, base `c`. -/
def dval (c : Nat) (s : Nat → Fin c) : Nat → Nat
  | 0 => 0
  | m + 1 => c * dval c s m + (s m).1

theorem dval_twin_diff (c p : Nat) (w : Nat → Fin c) (a : Nat) (ha : a + 1 < c) (k : Nat) :
    dval c (twinHi c p w a ha) (p + 1 + k) = dval c (twinLo c p w a ha) (p + 1 + k) + 1 := by
  have below : ∀ m, m ≤ p → dval c (twinHi c p w a ha) m = dval c (twinLo c p w a ha) m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [dval]
      rw [ih (by omega), twinLo_below (by omega : m < p), twinHi_below (by omega : m < p)]
  induction k with
  | zero =>
    simp only [dval]
    rw [below p (Nat.le_refl p), twinLo_at, twinHi_at]
    omega
  | succ k ih =>
    have e : p + 1 + (k + 1) = (p + 1 + k) + 1 := rfl
    rw [e]
    simp only [dval]
    rw [twinLo_above (by omega : p < p + 1 + k), twinHi_above (by omega : p < p + 1 + k), ih,
      Nat.mul_add, Nat.mul_one]
    have : 0 < c := by omega
    omega

/-- Decided instance over `Fin 2`: `0 1 1 ...` and `1 0 0 ...` at coordinate 0. -/
theorem twin_fixture_binary :
    (twinLo 2 0 (fun _ => 0) 0 (by decide) 1 = 1) ∧ (twinLo 2 0 (fun _ => 0) 0 (by decide) 2 = 1) ∧
    (twinHi 2 0 (fun _ => 0) 0 (by decide) 0 = 1) ∧ (twinHi 2 0 (fun _ => 0) 0 (by decide) 2 = 0) ∧
    (twinLo 2 0 (fun _ => 0) 0 (by decide) 0 = 0) := by
  decide

theorem dval_fixture_binary :
    dval 2 (twinLo 2 0 (fun _ => 0) 0 (by decide)) 3 = 3 ∧
    dval 2 (twinHi 2 0 (fun _ => 0) 0 (by decide)) 3 = 4 := by
  decide

/-! ## 7. Orbit eventual periodicity -/

/-- The orbit of `x` under `g`. -/
def orbit (g : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | t + 1 => g (orbit g x t)

theorem orbit_lt {g : Nat → Nat} {n x : Nat} (hg : ∀ y, y < n → g y < n) (hx : x < n)
    (t : Nat) : orbit g x t < n := by
  induction t with
  | zero => exact hx
  | succ t ih => exact hg _ ih

theorem orbit_add_periodic {g : Nat → Nat} {x i k : Nat} (h : orbit g x (i + k) = orbit g x i)
    (t : Nat) : orbit g x (i + k + t) = orbit g x (i + t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact congrArg g ih

theorem orbit_eventually_periodic {g : Nat → Nat} {n x : Nat} (hg : ∀ y, y < n → g y < n)
    (hx : x < n) :
    ∃ i k, 0 < k ∧ i + k ≤ n ∧ ∀ t, orbit g x (i + k + t) = orbit g x (i + t) := by
  let f : Fin (n + 1) → Fin n := fun j => ⟨orbit g x j.1, orbit_lt hg hx j.1⟩
  obtain ⟨a, b, hab, hf⟩ := WitnessedDifference.ObserverResolution.pigeonhole_resolution_limit
    (Nat.lt_succ_self n) f
  have hv : orbit g x a.1 = orbit g x b.1 := congrArg Fin.val hf
  have ha := a.2
  have hb := b.2
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt =>
    refine ⟨a.1, b.1 - a.1, by omega, by omega, ?_⟩
    have e : a.1 + (b.1 - a.1) = b.1 := by omega
    have := orbit_add_periodic (g := g) (x := x) (i := a.1) (k := b.1 - a.1)
      (by rw [e]; exact hv.symm)
    exact this
  | inr hgt =>
    refine ⟨b.1, a.1 - b.1, by omega, by omega, ?_⟩
    have e : b.1 + (a.1 - b.1) = a.1 := by omega
    have := orbit_add_periodic (g := g) (x := x) (i := b.1) (k := a.1 - b.1)
      (by rw [e]; exact hv)
    exact this

/-- The cyclic map on `[0, n)`. -/
def cyc (n y : Nat) : Nat := if y + 1 = n then 0 else y + 1

theorem cyc_maps (n : Nat) : ∀ y, y < n → cyc n y < n := by
  intro y hy
  unfold cyc
  by_cases h : y + 1 = n
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem cyc_orbit (n : Nat) (t : Nat) (ht : t < n) : orbit (cyc n) 0 t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show cyc n (orbit (cyc n) 0 t) = t + 1
    rw [ih (by omega)]
    unfold cyc
    rw [if_neg (by omega)]

/-- On the cycle every repetition sums to at least `n`: the bound `i + k <= n` cannot be
lowered for a statement uniform in `g` and `x`. -/
theorem cycle_period_sum_ge (n i k : Nat) (hk : 0 < k)
    (h : ∀ t, orbit (cyc n) 0 (i + k + t) = orbit (cyc n) 0 (i + t)) : n ≤ i + k := by
  cases Nat.lt_or_ge (i + k) n with
  | inl hlt =>
    have h0 := h 0
    rw [Nat.add_zero, Nat.add_zero, cyc_orbit n (i + k) hlt, cyc_orbit n i (by omega)] at h0
    omega
  | inr hge => exact hge

/-- The bound is attained on the cycle: some repetition has `i + k = n`. -/
theorem cycle_period_sum_eq (n : Nat) (hn : 0 < n) :
    ∃ i k, 0 < k ∧ i + k = n ∧ ∀ t, orbit (cyc n) 0 (i + k + t) = orbit (cyc n) 0 (i + t) := by
  obtain ⟨i, k, hk, hle, h⟩ := orbit_eventually_periodic (g := cyc n) (cyc_maps n) hn
  exact ⟨i, k, hk, Nat.le_antisymm hle (cycle_period_sum_ge n i k hk h), h⟩

theorem cycle_fixture_four : ∀ t, t < 8 → orbit (cyc 4) 0 t = t % 4 := by
  decide

theorem orbit_succ (t : Nat) : orbit (fun y => y + 1) 0 t = t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (· + 1) ih

/-- Without the hypothesis that `g` maps `[0, n)` into itself, there is no repetition. -/
theorem succ_orbit_not_periodic :
    ¬ ∃ i k, 0 < k ∧ ∀ t, orbit (fun y => y + 1) 0 (i + k + t) = orbit (fun y => y + 1) 0 (i + t) := by
  intro ⟨i, k, hk, h⟩
  have h0 := h 0
  rw [orbit_succ, orbit_succ] at h0
  omega

end WitnessedDifference.PrefixThreads
