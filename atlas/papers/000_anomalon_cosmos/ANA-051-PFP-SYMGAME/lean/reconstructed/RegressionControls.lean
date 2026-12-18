import Frontier
import RecoveredMechanisms
import Recovered

/- ANA-051 PR #1508 closure, R4 regression controls.
Every control exercises an actual reconstructed definition (no standalone
arithmetic mirrors).  A control passes iff this file elaborates: `#guard`
checks are evaluated at compile time and `example`s are kernel-checked.
AuthorityEffect: None.  Exact Int/Nat/Bool only; Lean core only. -/
namespace Ana051.RegressionControls

/-! ## C1-C3. Wrong task / epoch / digest are refused
(`Ana051B.verifyToken`, `Ana051.PFP.checkBound`) -/
#guard Ana051B.verifyToken 1 2 3 ⟨1, 2, 3⟩ == true
#guard Ana051B.verifyToken 1 2 3 ⟨9, 2, 3⟩ == false  -- wrong task
#guard Ana051B.verifyToken 1 2 3 ⟨1, 9, 3⟩ == false  -- wrong epoch
#guard Ana051B.verifyToken 1 2 3 ⟨1, 2, 9⟩ == false  -- wrong digest
-- The limited predicate really does ignore the digest (defect boundary):
#guard Ana051B.verifyTaskEpoch 1 2 ⟨1, 2, 999⟩ == true
example : Ana051B.verifyToken 1 2 3 ⟨9, 2, 3⟩ = false :=
  Ana051B.replay_other_task_refuses (by decide)
example : Ana051B.verifyToken 1 2 3 ⟨1, 9, 3⟩ = false :=
  Ana051B.stale_epoch_refuses (by decide)
example : Ana051B.verifyToken 1 2 3 ⟨1, 2, 9⟩ = false :=
  Ana051B.substituted_digest_refuses (by decide)
-- Bound checking: exact submission admitted, each single-field deviation refused.
example : (Ana051.PFP.checkBound [⟨0, 0, 1, 2, 3, 4, 42⟩] ⟨0, 0, 1, 2, 3, 4, 42⟩
    ⟨⟨0, ⟨0, 0, 42⟩, .direct, none, .none⟩, 1, 2, 3, 4⟩).isSome = true := rfl
example : Ana051.PFP.checkBound [⟨0, 0, 1, 2, 3, 4, 42⟩] ⟨0, 0, 1, 2, 3, 4, 42⟩
    ⟨⟨0, ⟨9, 0, 42⟩, .direct, none, .none⟩, 1, 2, 3, 4⟩ = none :=
  Ana051.PFP.checkBound_refuses_task_mismatch (by decide)
example : Ana051.PFP.checkBound [⟨0, 0, 1, 2, 3, 4, 42⟩] ⟨0, 0, 1, 2, 3, 4, 42⟩
    ⟨⟨0, ⟨0, 0, 42⟩, .direct, none, .none⟩, 1, 2, 3, 9⟩ = none :=
  Ana051.PFP.checkBound_refuses_stale_epoch (by decide)
example : Ana051.PFP.checkBound [⟨0, 0, 1, 2, 3, 4, 42⟩] ⟨0, 0, 1, 2, 3, 4, 42⟩
    ⟨⟨0, ⟨0, 0, 7⟩, .direct, some ⟨0, 999⟩, .none⟩, 1, 2, 3, 4⟩ = none :=
  Ana051.PFP.authorized_spec_refuses_wrong_payload

/-! ## C4. Self-supplied digest / expected value is vacuous
The expected digest must be independently supplied; checking a token
against its own digest passes even a forged digest, while the
independent expectation refuses it. -/
example (t : Ana051B.CustodyToken) :
    Ana051B.verifyToken t.task t.epoch t.digest t = true :=
  Ana051B.verifyToken_self_digest_vacuous t
#guard Ana051B.verifyToken 1 2 999 ⟨1, 2, 999⟩ == true   -- self-supplied
#guard Ana051B.verifyToken 1 2 3 ⟨1, 2, 999⟩ == false    -- independent
example : ∃ (expected : Nat → Int) (p : Ana051.PFP.Proposal),
    (Ana051.PFP.check expected p).isSome ∧ p.claim.payload ≠ 42 :=
  Ana051.PFP.supplied_expected_can_accept_wrong

/-! ## C5. Equal digest, distinct payloads: digest ≠ identity -/
example : (1, 0) ≠ (0, 1) ∧
    Ana051B.verifyPayload (fun p : Nat × Nat => p.1 + p.2) 1 2 1 ⟨1, 2, 1⟩ (1, 0) = true ∧
    Ana051B.verifyPayload (fun p : Nat × Nat => p.1 + p.2) 1 2 1 ⟨1, 2, 1⟩ (0, 1) = true := by
  decide
example : Ana051.PFP.replay [⟨1, 0, .direct⟩] = Ana051.PFP.replay [⟨0, 1, .direct⟩] ∧
    ([⟨1, 0, .direct⟩] : Ana051.PFP.CustodyChain) ≠ [⟨0, 1, .direct⟩] :=
  ⟨Ana051.PFP.replay_collision.1, Ana051.PFP.replay_collision.2.1⟩
example : Ana051.PFP.replayGate [⟨1, 0, .direct⟩] 1 = true ∧
    Ana051.PFP.replayGate [⟨0, 1, .direct⟩] 1 = true := by decide

/-! ## Concrete groups for C6/C7 (instances local to this file) -/
/-- Additive `Int` as an `Ana051B.Group'`. -/
instance : Ana051B.Group' Int where
  mul := (· + ·)
  one := 0
  inv := fun a => -a
  mul_assoc a b c := by omega
  one_mul a := by omega
  mul_one a := by omega
  inv_mul a := by omega
  mul_inv a := by omega

/-- `S3 = ⟨r, s | r^3 = s^2 = e, s r s = r⁻¹⟩`, elements `r^i s^j`,
    multiplication table written out; group laws by exhaustive cases. -/
inductive S3 where | e | r | r2 | s | rs | r2s deriving DecidableEq, Repr
def S3.mul : S3 → S3 → S3
  | .e, b => b
  | .r, .e => .r | .r, .r => .r2 | .r, .r2 => .e
  | .r, .s => .rs | .r, .rs => .r2s | .r, .r2s => .s
  | .r2, .e => .r2 | .r2, .r => .e | .r2, .r2 => .r
  | .r2, .s => .r2s | .r2, .rs => .s | .r2, .r2s => .rs
  | .s, .e => .s | .s, .r => .r2s | .s, .r2 => .rs
  | .s, .s => .e | .s, .rs => .r2 | .s, .r2s => .r
  | .rs, .e => .rs | .rs, .r => .s | .rs, .r2 => .r2s
  | .rs, .s => .r | .rs, .rs => .e | .rs, .r2s => .r2
  | .r2s, .e => .r2s | .r2s, .r => .rs | .r2s, .r2 => .s
  | .r2s, .s => .r2 | .r2s, .rs => .r | .r2s, .r2s => .e
def S3.inv : S3 → S3
  | .e => .e | .r => .r2 | .r2 => .r | .s => .s | .rs => .rs | .r2s => .r2s
instance : Ana051B.Group' S3 where
  mul := S3.mul
  one := .e
  inv := S3.inv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

/-! ## C6. Nontrivial closed holonomy obstructs every gauge -/
example : Ana051B.Group'.holonomy (G := Int)
      [⟨(), (), 1⟩] = 1 ∧
    Ana051B.Group'.IsWalk (G := Int) () () [⟨(), (), 1⟩] ∧
    ¬ ∃ α : Unit → Int, Ana051B.Group'.SatisfiesGauge (G := Int) α [⟨(), (), 1⟩] :=
  ⟨rfl, ⟨rfl, rfl⟩,
   Ana051B.Group'.loop_holonomy_obstruction () [⟨(), (), 1⟩] ⟨rfl, rfl⟩ (by decide)⟩
-- Triangle form: nonzero curl is exactly non-exactness (no potential).
example : Ana051.Omega.curl (fun | .e0 => 2 | .e1 => -1 | .e2 => (4 : Int)) = 5 ∧
    ¬ ∃ s : Ana051.Omega.V3 → Int,
      Ana051.Omega.d0 s = (fun | .e0 => 2 | .e1 => -1 | .e2 => (4 : Int)) := by
  refine ⟨rfl, ?_⟩
  rw [Ana051.Omega.exact_iff_curl_zero]
  decide
example : Ana051.Discrete.holonomy [1, 2] = 3 ∧ Ana051.Discrete.holonomy [1, 2] ≠ 0 := by
  decide

/-! ## C6b. Holonomy converse preserved and exercised
Trivial closed-walk holonomy + rooted paths + reverse-edge compatibility
⇒ gauge (`gauge_of_trivial_closed_holonomy`), its connected form, and the
gauge-or-obstruction dichotomy.  The converse is applied, not merely cited,
on a one-vertex loop of transport `0`. -/
example : ∃ α : Unit → Int,
    Ana051B.Group'.SatisfiesGauge (G := Int) α [⟨(), (), 0⟩] := by
  refine Ana051B.Group'.gauge_of_trivial_closed_holonomy (G := Int)
    [⟨(), (), 0⟩] id ?_ ?_ ?_ ?_ id (fun _ => []) ?_ ?_ ?_ ?_
  · intro e he; simpa using he
  · intro e he; simp at he; subst he; rfl
  · intro e he; simp at he; subst he; rfl
  · intro e he; simp at he; subst he; rfl
  · intro v; rfl
  · intro v e he; cases he
  · intro e he; rfl
  · intro v C _hwalk hCE
    have key : ∀ C : List (Ana051B.Group'.Edge (G := Int) Unit),
        (∀ e ∈ C, e ∈ [⟨(), (), 0⟩]) →
        Ana051B.Group'.holonomy (G := Int) C = 0 := by
      intro C
      induction C with
      | nil => intro _; rfl
      | cons e rest ih =>
        intro hCE
        have he : e ∈ [⟨(), (), 0⟩] := hCE e (by simp)
        have ht : e.transport = 0 := by simp at he; subst he; rfl
        show Ana051B.Group'.holonomy (G := Int) (e :: rest) = 0
        simp only [Ana051B.Group'.holonomy]
        rw [ih (fun e' hm => hCE e' (List.mem_cons_of_mem e hm)), ht]
        rfl
    exact key C hCE
-- Dichotomy on the obstructed loop of C6: the obstruction branch holds.
example : (∃ α : Unit → Int,
      Ana051B.Group'.SatisfiesGauge (G := Int) α [⟨(), (), 1⟩, ⟨(), (), -1⟩]) ∨
    Nonempty (Ana051B.Group'.HolonomyObstruction (G := Int) [⟨(), (), 1⟩, ⟨(), (), -1⟩]) :=
  Ana051B.Group'.gauge_or_obstruction (G := Int) [⟨(), (), 1⟩, ⟨(), (), -1⟩]
    (fun e => ⟨e.dst, e.src, -e.transport⟩)
    (by intro e he; simp at he; rcases he with rfl | rfl <;> simp)
    (by intro e he; simp at he; rcases he with rfl | rfl <;> rfl)
    (by intro e he; simp at he; rcases he with rfl | rfl <;> rfl)
    (by intro e he; simp at he; rcases he with rfl | rfl <;> rfl)
    id (fun _ => []) (fun _ => rfl) (fun _ e he => by cases he) (fun _ _ => rfl)
example : ¬ ∃ α : Unit → Int,
    Ana051B.Group'.SatisfiesGauge (G := Int) α [⟨(), (), 1⟩, ⟨(), (), -1⟩] :=
  Ana051B.Group'.obstruction_excludes_gauge
    ⟨(), [⟨(), (), 1⟩], ⟨rfl, rfl⟩, fun e he => by simp at he; subst he; simp, by decide⟩

/-! ## C7. Noncommuting transports: holonomy depends on order -/
example : S3.mul .r .s ≠ S3.mul .s .r := by decide
example : Ana051B.Group'.holonomy (G := S3) [⟨(), (), S3.r⟩, ⟨(), (), S3.s⟩] ≠
    Ana051B.Group'.holonomy (G := S3) [⟨(), (), S3.s⟩, ⟨(), (), S3.r⟩] := by decide
example : (Ana051B.swap12 ∘ Ana051B.swap01) 0 ≠ (Ana051B.swap01 ∘ Ana051B.swap12) 0 :=
  Ana051B.holonomy_order_matters
example : Ana051.Recovered.Holonomy.holonomy Ana051.Recovered.Holonomy.funMonoid
      [(fun _ => true), (fun b => !b)] ≠
    Ana051.Recovered.Holonomy.holonomy Ana051.Recovered.Holonomy.funMonoid
      [(fun b => !b), (fun _ => true)] := by
  intro h
  have := congrFun h false
  simp [Ana051.Recovered.Holonomy.holonomy, Ana051.Recovered.Holonomy.funMonoid] at this

/-! ## C8. Disconnected components
No walk joins the components, so the connectedness hypothesis of
`gauge_of_connected` is unsatisfiable here; the componentwise converse
(C6b form, rooted path per component) still yields a gauge. -/
example : ¬ Ana051B.Group'.Reachable (G := Int) ([] : List (Ana051B.Group'.Edge (G := Int) Bool))
    false true := by
  rintro ⟨es, hwalk, hE⟩
  cases es with
  | nil => cases hwalk
  | cons e rest => exact absurd (hE e (by simp)) (by simp)
example : ¬ ∀ v : Bool,
    Ana051B.Group'.Reachable (G := Int) ([] : List (Ana051B.Group'.Edge (G := Int) Bool))
      false v := by
  intro h
  exact (by
    rintro ⟨es, hwalk, hE⟩
    cases es with
    | nil => cases hwalk
    | cons e rest => exact absurd (hE e (by simp)) (by simp) :
    ¬ Ana051B.Group'.Reachable (G := Int) ([] : List (Ana051B.Group'.Edge (G := Int) Bool))
      false true) (h true)
example : ∃ α : Bool → Int, Ana051B.Group'.SatisfiesGauge (G := Int) α
    [⟨false, false, 0⟩, ⟨true, true, 0⟩] := by
  refine Ana051B.Group'.gauge_of_trivial_closed_holonomy (G := Int)
    [⟨false, false, 0⟩, ⟨true, true, 0⟩] id ?_ ?_ ?_ ?_ id (fun _ => []) ?_ ?_ ?_ ?_
  · intro e he; simpa using he
  · intro e he; simp at he; rcases he with rfl | rfl <;> rfl
  · intro e he; simp at he; rcases he with rfl | rfl <;> rfl
  · intro e he; simp at he; rcases he with rfl | rfl <;> rfl
  · intro v; rfl
  · intro v e he; cases he
  · intro e he; simp at he; rcases he with rfl | rfl <;> rfl
  · intro v C _hwalk hCE
    have key : ∀ C : List (Ana051B.Group'.Edge (G := Int) Bool),
        (∀ e ∈ C, e ∈ [⟨false, false, 0⟩, ⟨true, true, 0⟩]) →
        Ana051B.Group'.holonomy (G := Int) C = 0 := by
      intro C
      induction C with
      | nil => intro _; rfl
      | cons e rest ih =>
        intro hCE
        have he : e ∈ [⟨false, false, 0⟩, ⟨true, true, 0⟩] := hCE e (by simp)
        have ht : e.transport = 0 := by
          simp at he; rcases he with rfl | rfl <;> rfl
        show Ana051B.Group'.holonomy (G := Int) (e :: rest) = 0
        simp only [Ana051B.Group'.holonomy]
        rw [ih (fun e' hm => hCE e' (List.mem_cons_of_mem e hm)), ht]
        rfl
    exact key C hCE

/-! ## C9. Partial retraction outside the old image refuses -/
example : Ana051.diagonalRetraction.forget (3, 5) = none ∧
    Ana051.diagonalRetraction.retract (3, 5) = none ∧
    Ana051.diagonalRetraction.forget (3, 3) = some 3 ∧
    (∀ n : Nat, Ana051.diagonalRetraction.lift n ≠ (3, 5)) :=
  ⟨Ana051.diagonal_nonDescent.1, rfl, rfl, Ana051.diagonal_nonDescent.2⟩
example : Ana051.diagonalSection.down (3, 5) = none ∧
    Ana051.diagonalSection.down (3, 3) = some 3 := ⟨rfl, rfl⟩
example : ¬ ∃ r : Ana051.Discrete.TotalRetraction Nat (Nat × Nat),
    r.toPartial = Ana051.diagonalRetraction := Ana051.diagonal_not_total
-- Partial ≠ exact: a lax partial retraction accepts off-image `(3,5)`.
example : Ana051.laxDiagonal.forget (3, 5) = some 3 ∧
    ¬ ∀ a b, Ana051.laxDiagonal.forget b = some a → Ana051.laxDiagonal.lift a = b :=
  ⟨rfl, Ana051.laxDiagonal_not_exact⟩

/-! ## C10. Locally valid leaves, invalid composition -/
#guard (Ana051B.RepairTree.node (.leaf true) (.leaf true) false).leavesOk == true
#guard (Ana051B.RepairTree.node (.leaf true) (.leaf true) false).compsOk == false
#guard (Ana051B.RepairTree.node (.leaf true) (.leaf true) false).allOk == false
example : (Ana051B.RepairTree.node (.leaf true) (.leaf true) false).allOk = false :=
  Ana051B.leaves_ok_not_sufficient
example : ¬ ((Ana051B.Ctx.left 1 .hole (.leaf 1)).plug (.leaf 2)).WellColoured :=
  Ana051B.graft_colour_mismatch_countermodel
example : ¬ ∀ (Tree : Type) (leavesCheck wholeChecks : Tree → Prop),
    Ana051.Frontier.OperadicRepairCompleteness Tree leavesCheck wholeChecks :=
  Ana051.Frontier.operadicCompleteness_false_as_stated

/-! ## C11. Nonterminating repair / positive-defect fixed point -/
-- Fuel-bounded nonterminating step never decides, at any fuel.
example : ∀ fuel s : Nat, Ana051B.runFuel (fun n => some (n + 1)) fuel s = none := by
  intro fuel
  induction fuel with
  | zero => intro s; rfl
  | succ fuel ih => intro s; simp [Ana051B.runFuel, ih]
-- Fixed point with defect `1` forever: termination ≠ zero defect.
example : ∀ n, (fun _ : Unit => 1) (Ana051.Frontier.iter id n ()) = 1 ∧
    Ana051.Frontier.iter id n () = () := Ana051.Frontier.singleton_constant_defect_one
example : id () = () ∧ (fun _ : Unit => 1) () ≠ 0 :=
  Ana051.Frontier.fixed_point_not_zero_defect
example : (fun _ : Bool => 0) false = 0 ∧ Bool.not false ≠ false :=
  Ana051.Frontier.zero_defect_not_fixed
example : ¬ ∀ (State : Type) (step : State → State) (defect : State → Nat),
    Ana051.Frontier.GeneralConvergenceConjecture State step defect :=
  Ana051.Frontier.generalConvergence_false_as_stated

/-! ## C12. Raw G38 is not a grammatical packet -/
example : Ana051.glyphUniverse.length = 38 := Ana051.glyph_universe_count
example : Ana051.parse "<" = some [.leftAngle] ∧ ¬ Ana051.Grammatical [.leftAngle] :=
  ⟨Ana051.raw_angle_parses_without_balancing, Ana051.raw_angle_not_grammatical⟩
example : Ana051.parse "A" = some [.A] ∧ ¬ Ana051.Grammatical [.A] := by
  refine ⟨by decide, ?_⟩
  rintro ⟨p, hp⟩
  have h := Ana051.Packet.encode_length_ge_two p
  rw [hp] at h
  simp at h
example : Ana051.admitCandidate .ground "<>" =
    .admitted ⟨.ground, [.leftAngle, .rightAngle], rfl⟩ := rfl
example : Ana051.admitCandidate .ground "<" = .refused .notGrammatical := rfl
example : Ana051.admitCandidate .ground "a" = .refused .notG38 :=
  Ana051.admitCandidate_refuses_nonG38 (by decide)
example : Ana051.Grammatical [.leftAngle, .rightAngle] :=
  ⟨.ground, rfl⟩

end Ana051.RegressionControls
