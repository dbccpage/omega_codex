import Aleph.«0.2.3.1.10.FiberDescentClassifier»

/-!
# Observer-structure and static/dynamical separations (Wave 4, papers 050/080)

Finite, exact countermodels for the separations the master assignment
(§6E/§6F) asks to keep distinct.  Each theorem is a concrete witness or a
small conditional statement; none is a universal analytic claim.

What this module does **not** establish: any `SO(k)` or Helstrom selection
theorem, CPTP contractivity, a Duhamel/integral bound, a short-time
coefficient, or solver certification.  Those remain analytic Terms /
imported results in the 050/080 ledgers.  Existing owners keep their
territory: `0.4.2.4.0.LipschitzDefect` (defect transfer),
`0.4.2.5.0.ContractiveObservers` (contractive tallies, coupled kernel),
`0.4.2.7.0.SpectralSchatten` (singular-value profiles),
`0.4.2.8.0.ShortTimeFactors` (integer coefficients),
`0.4.2.10.0.ProjectedEvolution` (projected composition law and its
swap/shear failures), and the `0.4.1.10.x` Xi chain (conditional density
lift, saturation slack).  The residue here is the *required-structure
ladder* and the *static vs dynamical / leakage / adaptive / replay /
authority* separations, stated against an independently specified demand.

AuthorityEffect: None.  GenesisEffect: None.
Terms: every carrier, report, demand, evolution and budget below is a
declared finite fixture; no external observer is introduced.

PR #1531 repair: this module now imports the canonical classifier
`0.2.3.1.8.FiberDescentClassifier` and its closing bridge section
restates the static/dynamical separations in that owner's
`KernelLe p d` vs `KernelLe p (d ∘ T)` vocabulary, by applying the
classifier's theorems. No parallel adequacy framework is defined
here; where a bridge statement duplicates a fixture above in
decoder form, the duplication is marked as such.
-/

set_option autoImplicit false

namespace Aleph.ObserverDynamicsSeparation

/-- A collision on the report with a witnessed demand difference admits no
decoder.  (The general kernel-inclusion criterion belongs to the fiber
descent owners; this is only the witness form used by the fixtures.) -/
theorem no_decoder_of_collision {X Y Z : Type} (r : X → Y) (d : X → Z)
    {x x' : X} (hr : r x = r x') (hd : d x ≠ d x') :
    ¬ ∃ g : Y → Z, ∀ a, g (r a) = d a := by
  rintro ⟨g, hg⟩
  exact hd (by rw [← hg x, ← hg x', hr])

/-! ## Required structures: what a weaker report cannot carry (050) -/

/-- Scalar channel sum does not carry the vector demand: `(1,0)` and
`(0,1)` collide under `x + y` and differ as vectors.  A scalar report is
adequate only for demands constant on its fibers. -/
theorem scalar_sum_not_vector_demand :
    ¬ ∃ g : Int → Int × Int, ∀ v, g (v.1 + v.2) = v :=
  no_decoder_of_collision (fun v : Int × Int => v.1 + v.2) id
    (x := (1, 0)) (x' := (0, 1)) rfl (by decide)

/-- Squared Euclidean magnitude does not carry direction or sign:
`(1,0)`, `(0,1)` and `(-1,0)` all read `1`.  Magnitude structure repairs
size discrimination, not orientation. -/
theorem sqNorm_not_vector_demand :
    ¬ ∃ g : Int → Int × Int, ∀ v, g (v.1 * v.1 + v.2 * v.2) = v :=
  no_decoder_of_collision (fun v : Int × Int => v.1 * v.1 + v.2 * v.2) id
    (x := (1, 0)) (x' := (0, 1)) rfl (by decide)

theorem sqNorm_sign_blind :
    ¬ ∃ g : Int → Int × Int, ∀ v, g (v.1 * v.1 + v.2 * v.2) = v :=
  no_decoder_of_collision (fun v : Int × Int => v.1 * v.1 + v.2 * v.2) id
    (x := (1, 0)) (x' := (-1, 0)) rfl (by decide)

/-- A purely quadratic record is sign-blind in one coordinate; adjoining
the linear readout separates the same pair.  Quadratic structure alone is
not a substitute for a signed/linear channel. -/
theorem quadratic_sign_blind :
    ¬ ∃ g : Int → Int, ∀ x, g (x * x) = x :=
  no_decoder_of_collision (fun x : Int => x * x) id
    (x := 1) (x' := -1) rfl (by decide)

theorem quadratic_plus_linear_separates :
    (fun x : Int => (x * x, x)) 1 ≠ (fun x : Int => (x * x, x)) (-1) := by
  decide

/-- An indefinite form has nonzero isotropic vectors: `x² - y²` reads `0`
on `(1,1)`, exactly as on the zero vector.  Indefinite geometry is not a
faithful magnitude gauge without an added cone/positivity restriction. -/
theorem indefinite_isotropic_nonzero :
    ¬ ∃ g : Int → Int × Int, ∀ v, g (v.1 * v.1 - v.2 * v.2) = v :=
  no_decoder_of_collision (fun v : Int × Int => v.1 * v.1 - v.2 * v.2) id
    (x := (1, 1)) (x' := (0, 0)) rfl (by decide)

/-- The positive-definite companion is faithful at zero: vanishing squared
length forces both coordinates to vanish.  This is the exact point where
the indefinite witness above fails. -/
theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  have h1 : x.natAbs * x.natAbs = 0 := by
    have hc := congrArg Int.natAbs h
    simpa [Int.natAbs_mul] using hc
  have h2 : x.natAbs = 0 := by
    cases h3 : x.natAbs with
    | zero => rfl
    | succ n => rw [h3] at h1; simp [Nat.succ_mul] at h1
  exact Int.natAbs_eq_zero.mp h2

theorem positive_form_faithful_at_zero {x y : Int}
    (h : x * x + y * y = 0) : x = 0 ∧ y = 0 := by
  have hx : 0 ≤ x * x := by
    rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _
  have hy : 0 ≤ y * y := by
    rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _
  exact ⟨int_sq_eq_zero (by omega), int_sq_eq_zero (by omega)⟩

/-- Absolute signed area loses orientation: the two ordered frames have
determinants `1` and `-1`, the same absolute value, and different
orientation demand.  Orientation is extra structure, not a corollary of
area magnitude. -/
theorem abs_det_orientation_blind :
    ¬ ∃ g : Nat → Int, ∀ p : (Int × Int) × (Int × Int),
      g (p.1.1 * p.2.2 - p.1.2 * p.2.1).natAbs
        = p.1.1 * p.2.2 - p.1.2 * p.2.1 :=
  no_decoder_of_collision
    (fun p : (Int × Int) × (Int × Int) =>
      (p.1.1 * p.2.2 - p.1.2 * p.2.1).natAbs)
    (fun p : (Int × Int) × (Int × Int) => p.1.1 * p.2.2 - p.1.2 * p.2.1)
    (x := ((1, 0), (0, 1))) (x' := ((0, 1), (1, 0))) rfl (by decide)

/-- Coordinates without a declared frame are ambiguous: the coordinate
report `(1,0)` denotes `(1,0)` in the standard frame and `(0,1)` in the
swapped frame.  A relative-frame report must carry its frame as a Term. -/
theorem frame_coordinates_ambiguous :
    ¬ ∃ g : Int × Int → Int × Int, ∀ c : Bool × (Int × Int),
      g c.2 = if c.1 then (c.2.2, c.2.1) else c.2 :=
  no_decoder_of_collision (fun c : Bool × (Int × Int) => c.2)
    (fun c : Bool × (Int × Int) => if c.1 then (c.2.2, c.2.1) else c.2)
    (x := (false, (1, 0))) (x' := (true, (1, 0))) rfl (by decide)

/-- Population (diagonal) shadow does not carry coherence: the integer
matrices `[[1,1],[1,1]]` and `[[1,0],[0,1]]` have the same diagonal and
different off-diagonal demand.  This is the finite shadow of QM-082-C3:
complete positivity / coherence transport is the non-commutative lift,
not recoverable from populations. -/
theorem population_shadow_coherence_blind :
    ¬ ∃ g : Int × Int → Int, ∀ m : Int × Int × Int × Int,
      g (m.1, m.2.2.2) = m.2.1 :=
  no_decoder_of_collision (fun m : Int × Int × Int × Int => (m.1, m.2.2.2))
    (fun m : Int × Int × Int × Int => m.2.1)
    (x := (1, 1, 1, 1)) (x' := (1, 0, 0, 1)) rfl (by decide)

/-! ## Static adequacy is not dynamical adequacy (080) -/

/-- The first-coordinate report is statically adequate for the
first-coordinate demand (decoder: identity), yet the same report does not
determine that demand after one swap step: `(true,false)` and
`(true,true)` agree now and disagree after evolution.  Static readout
adequacy does not remain sufficient under arbitrary dynamics. -/
theorem static_adequate_dynamically_inadequate :
    (∃ g : Bool → Bool, ∀ x : Bool × Bool, g x.1 = x.1) ∧
    ¬ ∃ g : Bool → Bool, ∀ x : Bool × Bool, g x.1 = (Prod.swap x).1 := by
  refine ⟨⟨id, fun _ => rfl⟩, ?_⟩
  exact no_decoder_of_collision Prod.fst (fun x : Bool × Bool => (Prod.swap x).1)
    (x := (true, false)) (x' := (true, true)) rfl (by decide)

/-- The repair is a hypothesis on the dynamics, not on the report: if the
evolution preserves the reported coordinate, the static decoder also
decodes the evolved demand. -/
theorem dynamical_adequate_of_report_preserving
    (evolve : Bool × Bool → Bool × Bool)
    (hpres : ∀ x, (evolve x).1 = x.1) :
    ∃ g : Bool → Bool, ∀ x, g x.1 = (evolve x).1 :=
  ⟨id, fun x => (hpres x).symm⟩

/-! ## Leakage, defect, fixed points -/

/-- Projection onto the observed axis. -/
def axisProj (v : Int × Int) : Int × Int := (v.1, 0)

/-- Leakage: the unobserved component magnitude discarded by `axisProj`. -/
def leakage (v : Int × Int) : Int := v.2.natAbs

theorem axisProj_idempotent (v : Int × Int) :
    axisProj (axisProj v) = axisProj v := rfl

/-- Zero residual after projection is not fidelity to the protected
demand: `(1,1)` projects to a fixed point with zero further residual,
while leakage is `1` and the projected state is not the demanded state.
A fixed point of the retraction is not obstruction removal. -/
theorem zero_residual_not_fidelity :
    axisProj (axisProj (1, 1)) = axisProj (1, 1) ∧
    leakage (axisProj (1, 1)) = 0 ∧
    leakage (1, 1) = 1 ∧
    axisProj (1, 1) ≠ (1, 1) := by
  decide

/-- Leakage can grow under iteration while the observed report never
changes: each step adds `1` to the unobserved component.  A constant
report trajectory therefore bounds no leakage without a dynamical
hypothesis (contrast `LipschitzDefect.defect_transfer`, where the bound
is supplied). -/
def leakStep (v : Int × Int) : Int × Int := (v.1, v.2 + 1)

theorem leakage_grows_report_constant (n : Nat) :
    (Nat.rec (motive := fun _ => Int × Int) (0, 0)
      (fun _ v => leakStep v) n) = (0, (n : Int)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show leakStep _ = _
    rw [ih]
    simp [leakStep]

/-! ## Noncommuting projections -/

/-- Two idempotent retractions on `Bool × Bool` that do not commute.
Order of projection is part of the dynamics; neither composite is
determined by idempotence of the factors. -/
def projAxis (x : Bool × Bool) : Bool × Bool := (x.1, false)
def projDiag (x : Bool × Bool) : Bool × Bool := (x.2, x.2)

theorem projAxis_idempotent (x : Bool × Bool) :
    projAxis (projAxis x) = projAxis x := by
  cases x with | mk a b => cases a <;> cases b <;> rfl

theorem projDiag_idempotent (x : Bool × Bool) :
    projDiag (projDiag x) = projDiag x := by
  cases x with | mk a b => cases a <;> cases b <;> rfl

theorem projections_do_not_commute :
    projAxis (projDiag (false, true)) ≠ projDiag (projAxis (false, true)) := by
  decide

/-! ## Adaptive refinement and budget -/

/-- Coarse report: first coordinate only.  Refined report: the full pair,
adjoined exactly when a defect witness (a colliding pair with different
demand) is exhibited. -/
def coarseReport (x : Bool × Bool) : Bool := x.1
def refinedReport (x : Bool × Bool) : Bool × Bool := x

theorem adaptive_refinement_separates :
    coarseReport (true, false) = coarseReport (true, true) ∧
    refinedReport (true, false) ≠ refinedReport (true, true) := by
  decide

/-- A budget-`0` policy that refuses refinement leaves the obstruction in
place, while a separating refinement exists.  Budget exhaustion is a
refusal, not mathematical impossibility, and restricted-family
minimality is not absolute minimality. -/
def budgetedReport (budget : Nat) (x : Bool × Bool) : Bool × Bool :=
  if budget = 0 then (x.1, false) else x

theorem budget_exhaustion_not_impossibility :
    budgetedReport 0 (true, false) = budgetedReport 0 (true, true) ∧
    (∃ r : Bool × Bool → Bool × Bool,
      r (true, false) ≠ r (true, true)) := by
  exact ⟨rfl, ⟨id, by decide⟩⟩

/-! ## Replay and authority -/

/-- Replay on one trajectory does not certify the dynamics: identity and
swap agree on the whole replayed trajectory from `(true,true)`, yet
disagree on the demand at `(true,false)`.  A replay receipt is evidence
about the recorded trajectory only. -/
theorem replay_one_trajectory_not_universal :
    (∀ n : Nat, Nat.rec (motive := fun _ => Bool × Bool) (true, true)
        (fun _ x => x) n
      = Nat.rec (motive := fun _ => Bool × Bool) (true, true)
        (fun _ x => Prod.swap x) n) ∧
    (true, false) ≠ Prod.swap (true, false) := by
  constructor
  · intro n
    have key : ∀ m : Nat,
        Nat.rec (motive := fun _ => Bool × Bool) (true, true)
            (fun _ x => x) m = (true, true) ∧
        Nat.rec (motive := fun _ => Bool × Bool) (true, true)
            (fun _ x => Prod.swap x) m = (true, true) := by
      intro m
      induction m with
      | zero => exact ⟨rfl, rfl⟩
      | succ k ih => exact ⟨ih.1, by show Prod.swap _ = _; rw [ih.2]; rfl⟩
    rw [(key n).1, (key n).2]
  · decide

/-- An asserted certificate flag carries no authority: a record can claim
`checked = true` for a false defect bound.  Shape completeness and
caller-asserted replay never authorize verified status. -/
structure AssertedCertificate where
  claimedBound : Nat
  actualDefect : Nat
  checked : Bool

theorem asserted_certificate_not_authority :
    ∃ c : AssertedCertificate,
      c.checked = true ∧ ¬ c.actualDefect ≤ c.claimedBound :=
  ⟨⟨0, 1, true⟩, rfl, by decide⟩

/-- The contrasting checked form: acceptance is recomputed from the
payload, so acceptance implies the bound, and the violating instance is
rejected (positive detection).  Authority follows the checker that ran,
on the exact payload — nothing else. -/
def checkDefectBound (actualDefect claimedBound : Nat) : Bool :=
  decide (actualDefect ≤ claimedBound)

theorem checked_certificate_sound {d b : Nat}
    (h : checkDefectBound d b = true) : d ≤ b := by
  simpa [checkDefectBound] using h

theorem checked_certificate_rejects_violation :
    checkDefectBound 1 0 = false := rfl

theorem checked_certificate_accepts_valid :
    checkDefectBound 0 1 = true := rfl


/-! ## Dynamical adequacy in general (Slice B generalization)

The fixtures above are instances of one criterion, stated here in
plain form (no parallel adequacy definition is introduced): a
report `P` is dynamically adequate for demand `D` under dynamics
`T` iff `D ∘ T` is constant on `P`-fibers, iff no colliding pair
is separated by the evolved demand. The canonical
kernel-inclusion packaging is
`Aleph.Discovery.FiberDescent.KernelLe P (D ∘ T)` in
`0.2.3.1.8.FiberDescentClassifier`, now imported by this module;
the statements below are its decoder/fiber form for this module's
fixtures, and the closing bridge section identifies the two forms
by applying the classifier, not by reproving it. -/

/-- Dynamical adequacy criterion: fiber constancy of the evolved
demand is exactly absence of a dynamical obstruction pair.
Decidable demand equality keeps the reverse direction
constructive; for arbitrary `Q` it is classical. -/
theorem dyn_adequate_iff_no_collision {X R Q : Type} [DecidableEq Q]
    (P : X → R) (D : X → Q) (T : X → X) :
    (∀ a b, P a = P b → D (T a) = D (T b)) ↔
      ¬ ∃ a b, P a = P b ∧ D (T a) ≠ D (T b) := by
  constructor
  · rintro h ⟨a, b, hab, hne⟩
    exact hne (h a b hab)
  · intro h a b hab
    by_cases hd : D (T a) = D (T b)
    · exact hd
    · exact absurd ⟨a, b, hab, hd⟩ h

/-- A dynamical decoder exists only if the evolved demand is
constant on report fibers (forward half, no hypotheses). The
converse needs a default demand value for unrealized reports;
see the empty-boundary countermodel below. -/
theorem dyn_fiberConstant_of_decoder {X R Q : Type}
    {P : X → R} {D : X → Q} {T : X → X}
    (h : ∃ g : R → Q, ∀ a, g (P a) = D (T a)) :
    ∀ a b, P a = P b → D (T a) = D (T b) := by
  obtain ⟨g, hg⟩ := h
  intro a b hab
  rw [← hg a, ← hg b, hab]

/-- Pointwise report preservation `P (T a) = P a` lets the static
decoder itself decode the evolved demand. This generalizes
`dynamical_adequate_of_report_preserving` from
`Bool × Bool`/first-coordinate to arbitrary report/demand.
Preservation is sufficient, not necessary (next theorem); the
exact criterion is fiber constancy of `D ∘ T` above. -/
theorem dyn_decoder_of_static_of_report_preserving {X R Q : Type}
    {P : X → R} {D : X → Q} {T : X → X}
    (hstatic : ∃ g : R → Q, ∀ a, g (P a) = D a)
    (hpres : ∀ a, P (T a) = P a) :
    ∃ g : R → Q, ∀ a, g (P a) = D (T a) := by
  obtain ⟨g, hg⟩ := hstatic
  exact ⟨g, fun a => by rw [← hpres a]; exact hg (T a)⟩

/-- Pointwise preservation is stronger than needed: negating the
reported coordinate preserves fibers (fiber law holds, dynamical
decoder `not` exists) but does not preserve the report pointwise. -/
theorem report_preserving_not_necessary :
    (∃ g : Bool → Bool, ∀ x : Bool × Bool,
        g x.1 = (fun y : Bool × Bool => y.1) ((fun z : Bool × Bool =>
          (!z.1, z.2)) x)) ∧
      ¬ ∀ x : Bool × Bool,
          ((fun z : Bool × Bool => (!z.1, z.2)) x).1 = x.1 :=
  ⟨⟨fun b => !b, fun _ => rfl⟩,
    fun h => Bool.noConfusion (h (true, false))⟩

/-- Static adequacy does not imply dynamical adequacy, integer
form: first-coordinate report/demand, swap dynamics. -/
theorem static_not_dyn_int :
    (∃ g : Int → Int, ∀ v : Int × Int, g v.1 = v.1) ∧
      ¬ ∃ g : Int → Int, ∀ v : Int × Int, g v.1 = (Prod.swap v).1 :=
  ⟨⟨id, fun _ => rfl⟩,
    no_decoder_of_collision Prod.fst (fun v : Int × Int => (Prod.swap v).1)
      (x := (1, 0)) (x' := (1, 1)) rfl (by decide)⟩

/-- Dynamical adequacy does not imply static adequacy: collapsing
dynamics. The evolved demand is constant, the static demand is
the obstructed second coordinate. -/
theorem dyn_not_static :
    (∃ g : Bool → Bool, ∀ x : Bool × Bool,
        g x.1 = (fun y : Bool × Bool => y.2)
          ((fun _ : Bool × Bool => (false, false)) x)) ∧
      ¬ ∃ g : Bool → Bool, ∀ x : Bool × Bool, g x.1 = x.2 :=
  ⟨⟨fun _ => false, fun _ => rfl⟩,
    no_decoder_of_collision Prod.fst Prod.snd
      (x := (true, false)) (x' := (true, true)) rfl (by decide)⟩

/-- Empty boundary: fiber constancy holds vacuously, but no total
decoder `Unit → Empty` exists. Fiber constancy is realized-image
decoding, not ambient decoding, without an inhabitedness
hypothesis. -/
theorem dyn_empty_no_ambient_decoder :
    (∀ a b : Empty, (fun _ : Empty => ()) a = (fun _ : Empty => ()) b →
        (fun e : Empty => (Empty.elim e : Empty)) (id a) =
          (fun e : Empty => (Empty.elim e : Empty)) (id b)) ∧
      ¬ ∃ g : Unit → Empty, ∀ a : Empty, g () = a.elim :=
  ⟨fun a => Empty.elim a, fun h => by obtain ⟨g, -⟩ := h; exact Empty.elim (g ())⟩

/-- Nonsurjective report, integer form: dynamical decoders need
not be unique off the realized image. -/
theorem dyn_decoder_not_unique_int :
    ∃ g₁ g₂ : Int → Int,
      (∀ a : Int, g₁ ((fun _ : Int => 0) a) =
          (fun _ : Int => 0) (id a)) ∧
      (∀ a : Int, g₂ ((fun _ : Int => 0) a) =
          (fun _ : Int => 0) (id a)) ∧
      g₁ ≠ g₂ :=
  ⟨fun _ => 0, id, fun _ => rfl, fun _ => rfl,
    fun h => by have h' := congrFun h 1; simp at h'⟩

/-! ## Restricted search / replay coverage

A decoder (or replay) verified on a listed set of states extends
to all states exactly under representative coverage: every state
has a listed representative with the same report and the same
evolved demand. Without coverage, restricted success is not
universal adequacy. -/

/-- Representative coverage extends a restricted dynamical decoder
to a universal one. -/
theorem dyn_decoder_of_restricted_representatives {X R Q : Type}
    {P : X → R} {D : X → Q} {T : X → X} {l : List X} {g : R → Q}
    (hrep : ∀ a, ∃ a' ∈ l, P a' = P a ∧ D (T a') = D (T a))
    (hcheck : ∀ a ∈ l, g (P a) = D (T a)) :
    ∀ a, g (P a) = D (T a) := by
  intro a
  obtain ⟨a', ha', hP, hD⟩ := hrep a
  rw [← hP, hcheck a' ha', hD]

/-- Without coverage the extension fails: identity decoder checks
on the single listed state `(true, true)` for swap dynamics, yet
no universal dynamical decoder exists, and `(true, false)` has
no representative in the list. This is the restricted-quantifier
fence behind `replay_one_trajectory_not_universal`, in decoder
form. -/
theorem restricted_decoder_not_universal :
    (∀ x ∈ [(true, true)], id x.1 = (Prod.swap x).1) ∧
      (¬ ∃ g : Bool → Bool, ∀ x : Bool × Bool, g x.1 = (Prod.swap x).1) ∧
      ¬ ∀ a : Bool × Bool, ∃ a' ∈ [(true, true)],
          a'.1 = a.1 ∧ (Prod.swap a').1 = (Prod.swap a).1 := by
  refine ⟨by simp, static_adequate_dynamically_inadequate.2,
    fun hrep => ?_⟩
  obtain ⟨a', ha', -, hD⟩ := hrep (true, false)
  simp at ha'
  rw [ha'] at hD
  exact Bool.noConfusion hD

/-! ## Bridge to the canonical classifier (PR #1531 repair)

Static adequacy is `KernelLe p d`; dynamical adequacy under `T`
is `KernelLe p (d ∘ T)`. Both are the classifier owner's
predicate (`0.2.3.1.8.FiberDescentClassifier`,
`Aleph.Discovery.FiberDescent.KernelLe`); this section defines no
adequacy notion of its own and proves nothing the classifier has
not already proved — each statement is an application of a named
classifier theorem, translating this module's decoder/fiber
fixtures into kernel-inclusion form. Duplicates are marked:
several fixtures above (`static_adequate_dynamically_inadequate`,
`dyn_not_static`, `dyn_adequate_iff_no_collision`, …) are the
decoder-form shadows of classifier countermodels, retained as
finite fixtures; the kernel-form originals live in the
classifier and are cited, not reproved, below. -/

/-- Static adequacy, fiber form, is the classifier's
`KernelLe p d`. Definitional (`KernelLe` unfolds to fiber
constancy); the classifier's `kernelLe_iff_fiberConstant` is the
same identification under the owner's `FiberConstant` name. -/
theorem static_adequate_iff_kernelLe {X R Q : Type}
    (p : X → R) (d : X → Q) :
    (∀ a b, p a = p b → d a = d b) ↔
      Aleph.Discovery.FiberDescent.KernelLe p d :=
  Iff.rfl

/-- Dynamical adequacy, fiber form, is the classifier's
`KernelLe p (d ∘ T)`: the evolved demand, not the static demand,
must be constant on report fibers. Application of the
classifier's `dyn_kernelLe_iff_fiberConstant`; duplicate in
content of the fiber half of `dyn_adequate_iff_no_collision`
above, which is its no-collision-pair form. -/
theorem dyn_adequate_iff_kernelLe_comp {X R Q : Type}
    (p : X → R) (d : X → Q) (T : X → X) :
    (∀ a b, p a = p b → d (T a) = d (T b)) ↔
      Aleph.Discovery.FiberDescent.KernelLe p (d ∘ T) :=
  (Aleph.Discovery.FiberDescent.dyn_kernelLe_iff_fiberConstant p d T).symm

/-- Static ambient decoder, exact boundary: a total decoder
exists iff `KernelLe p d` and a demand value exists whenever a
report value does. Application of the classifier's
`ambient_factors_iff_kernelLe_and_nonempty`; this is the general
form behind the decoder existences in the fixtures above. -/
theorem static_decoder_iff_kernelLe_and_nonempty {X R Q : Type}
    (p : X → R) (d : X → Q) :
    (∃ g : R → Q, ∀ a, g (p a) = d a) ↔
      Aleph.Discovery.FiberDescent.KernelLe p d ∧
        (Nonempty R → Nonempty Q) :=
  Aleph.Discovery.FiberDescent.ambient_factors_iff_kernelLe_and_nonempty p d

/-- Dynamical ambient decoder, exact boundary: a total decoder
for the evolved demand exists iff `KernelLe p (d ∘ T)` and the
same inhabitedness boundary. Application of the classifier's
`dyn_ambient_factors_iff`. The forward half duplicates
`dyn_fiberConstant_of_decoder` above; the reverse half is what
that fixture could not state without the classifier, and
`dyn_empty_no_ambient_decoder` is its empty-boundary failure. -/
theorem dyn_decoder_iff_kernelLe_comp_and_nonempty {X R Q : Type}
    (p : X → R) (d : X → Q) (T : X → X) :
    (∃ g : R → Q, ∀ a, g (p a) = d (T a)) ↔
      Aleph.Discovery.FiberDescent.KernelLe p (d ∘ T) ∧
        (Nonempty R → Nonempty Q) :=
  Aleph.Discovery.FiberDescent.dyn_ambient_factors_iff p d T

/-- No dynamical obstruction pair is exactly
`KernelLe p (d ∘ T)`. Application of the classifier's
`dyn_no_obstruction_iff`; duplicate in content of
`dyn_adequate_iff_no_collision` above, which states the same
criterion with an explicit colliding pair and a `DecidableEq Q`
hypothesis instead of the owner's obstruction predicate `O`. -/
theorem dyn_adequate_iff_no_obstruction {X R Q : Type}
    (p : X → R) (d : X → Q) (T : X → X) :
    (∀ a b, ¬ Aleph.Obstruction.O p (d ∘ T) a b) ↔
      Aleph.Discovery.FiberDescent.KernelLe p (d ∘ T) :=
  Aleph.Discovery.FiberDescent.dyn_no_obstruction_iff p d T

/-- Static adequacy does not imply dynamical adequacy, kernel
form: `KernelLe fst fst` holds, `KernelLe fst (fst ∘ swap)`
fails. This is the classifier's `static_not_dyn_countermodel`
cited verbatim; it duplicates, in kernel form, the decoder-form
fixtures `static_adequate_dynamically_inadequate` and
`static_not_dyn_int` above. -/
theorem static_kernelLe_not_dyn_kernelLe :
    Aleph.Discovery.FiberDescent.KernelLe
        (Prod.fst : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool) ∧
      ¬ Aleph.Discovery.FiberDescent.KernelLe
        (Prod.fst : Bool × Bool → Bool)
        ((Prod.fst : Bool × Bool → Bool) ∘
          (Prod.swap : Bool × Bool → Bool × Bool)) :=
  Aleph.Discovery.FiberDescent.static_not_dyn_countermodel

/-- Dynamical adequacy does not imply static adequacy, kernel
form: collapsing dynamics. The classifier's
`dyn_not_static_countermodel` cited verbatim; duplicate in
kernel form of `dyn_not_static` above. Together with the
previous theorem: `KernelLe p d` and `KernelLe p (d ∘ T)` are
independent in general; neither may be substituted for the
other. -/
theorem dyn_kernelLe_not_static_kernelLe :
    ¬ Aleph.Discovery.FiberDescent.KernelLe
        (Prod.fst : Bool × Bool → Bool) (Prod.snd : Bool × Bool → Bool) ∧
      Aleph.Discovery.FiberDescent.KernelLe
        (Prod.fst : Bool × Bool → Bool)
        (Prod.snd ∘ fun _ : Bool × Bool => (false, false)) :=
  Aleph.Discovery.FiberDescent.dyn_not_static_countermodel

/-- The sufficient repair, kernel form: static adequacy plus the
fiber law for `T` gives dynamical adequacy. Application of the
classifier's `dyn_kernelLe_of_static_of_fiberLaw`; this
generalizes `dynamical_adequate_of_report_preserving` and
`dyn_decoder_of_static_of_report_preserving` above, whose
pointwise preservation hypothesis is strictly stronger than the
fiber law (cf. `report_preserving_not_necessary` and the
classifier's `dyn_fiberLaw_not_necessary`). -/
theorem dyn_kernelLe_of_static_kernelLe_of_fiberLaw {X R Q : Type}
    {p : X → R} {d : X → Q} {T : X → X}
    (hstatic : Aleph.Discovery.FiberDescent.KernelLe p d)
    (hlaw : ∀ a b, p a = p b → p (T a) = p (T b)) :
    Aleph.Discovery.FiberDescent.KernelLe p (d ∘ T) :=
  Aleph.Discovery.FiberDescent.dyn_kernelLe_of_static_of_fiberLaw
    hstatic hlaw

/-- Pointwise report preservation as a corollary of the fiber-law
repair: `p (T a) = p a` for all `a` implies the fiber law, so
static adequacy then gives `KernelLe p (d ∘ T)`. This is the
kernel form of `dyn_decoder_of_static_of_report_preserving`
above, derived through the classifier rather than reproved. -/
theorem dyn_kernelLe_of_static_kernelLe_of_report_preserving
    {X R Q : Type} {p : X → R} {d : X → Q} {T : X → X}
    (hstatic : Aleph.Discovery.FiberDescent.KernelLe p d)
    (hpres : ∀ a, p (T a) = p a) :
    Aleph.Discovery.FiberDescent.KernelLe p (d ∘ T) :=
  dyn_kernelLe_of_static_kernelLe_of_fiberLaw hstatic
    (fun a b hab => by rw [hpres a, hpres b]; exact hab)

/-- The coarsest admissible repair for dynamical adequacy adjoins
the evolved demand: `Joint p (d ∘ T)` is admissible for
`KernelLe · (d ∘ T)` and every admissible refinement refines it.
Application of the classifier's `dyn_joint_coarsest`. Note the
classifier's cost fence: coarsest is refinement-order
minimality only, not storage/description/alphabet minimality. -/
theorem dyn_coarsest_admissible_repair {X R Q : Type}
    (p : X → R) (d : X → Q) (T : X → X) :
    Aleph.Discovery.FiberDescent.AdmissibleRefinement p (d ∘ T)
        (Aleph.Refinement.Joint p (d ∘ T)) ∧
      ∀ {S : Type} (s : X → S),
        Aleph.Discovery.FiberDescent.AdmissibleRefinement p (d ∘ T) s →
          Aleph.Discovery.FiberDescent.Refines s
            (Aleph.Refinement.Joint p (d ∘ T)) :=
  Aleph.Discovery.FiberDescent.dyn_joint_coarsest p d T

#print axioms static_adequate_iff_kernelLe
#print axioms dyn_adequate_iff_kernelLe_comp
#print axioms static_decoder_iff_kernelLe_and_nonempty
#print axioms dyn_decoder_iff_kernelLe_comp_and_nonempty
#print axioms dyn_adequate_iff_no_obstruction
#print axioms static_kernelLe_not_dyn_kernelLe
#print axioms dyn_kernelLe_not_static_kernelLe
#print axioms dyn_kernelLe_of_static_kernelLe_of_fiberLaw
#print axioms dyn_kernelLe_of_static_kernelLe_of_report_preserving
#print axioms dyn_coarsest_admissible_repair

#print axioms dyn_adequate_iff_no_collision
#print axioms dyn_fiberConstant_of_decoder
#print axioms dyn_decoder_of_static_of_report_preserving
#print axioms report_preserving_not_necessary
#print axioms static_not_dyn_int
#print axioms dyn_not_static
#print axioms dyn_empty_no_ambient_decoder
#print axioms dyn_decoder_not_unique_int
#print axioms dyn_decoder_of_restricted_representatives
#print axioms restricted_decoder_not_universal


end Aleph.ObserverDynamicsSeparation
