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

end Aleph.ObserverDynamicsSeparation
