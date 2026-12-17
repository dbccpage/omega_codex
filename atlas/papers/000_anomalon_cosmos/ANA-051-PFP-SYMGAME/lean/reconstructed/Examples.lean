import Frontier

/- ANA-051 examples, repaired (slice B): every example exercises an
actual kernel definition (packet admission, decoder, fiber collision,
non-descent, rewrite normalization, triangle repair, forged-evidence
rejection, replay collision, budget exhaustion, normal-form
preservation).  The previous standalone arithmetic mirrors are gone.
AuthorityEffect: None. -/
namespace Ana051.Examples
open Ana051

/-! ## Packet admission: valid and invalid -/
example : admitCandidate .ground "<>" =
    .admitted ⟨.ground, [.leftAngle, .rightAngle], rfl⟩ := rfl
example : admitCandidate .ground "<" = .refused .notGrammatical := rfl
example : admitCandidate .ground "a" = .refused .notG38 :=
  admitCandidate_refuses_nonG38 (by decide)
example : parse "<" = some [.leftAngle] ∧ ¬ Grammatical [.leftAngle] :=
  ⟨raw_angle_parses_without_balancing, raw_angle_not_grammatical⟩

/-! ## Decoder and fiber collision -/
/-- Constructive decoder from the supplied `fstSection`: decoding the
    realized report of `(3,9)` through `p ↦ p.1 + 1` gives `4`, and the
    section-based decoder provably decodes (fiber-constancy checked). -/
example : decoderOfSection _ (fun p : Nat × Nat => p.1 + 1) fstSection
    (Image.of _ (3, 9)) = 4 := rfl
example : Decodes (Prod.fst : Nat × Nat → Nat) (fun p => p.1 + 1)
    (decoderOfSection _ (fun p : Nat × Nat => p.1 + 1) fstSection) :=
  decodes_of_section fstSection (fun a b hab => by
    have hab' : a.1 = b.1 := hab
    rw [hab'])
/-- Fiber collision: constant report, query distinguishes first/third,
    so no decoder exists; extending the report removes the collision
    for the query but still hides identity. -/
example : ¬ Factors fixtureReport fixtureQuery := fixture_not_factors
example : FiberConstant fixtureExtended fixtureQuery :=
  fixture_extended_decodes
example : ObstructionAt fixtureExtended id .first .second :=
  fixture_extended_hides_identity
example : checkFiberConstant (Prod.fst : Nat × Nat → Nat)
    (fun p => p.1 + 1) [(0, 0), (0, 5), (1, 2)] = true := by decide
example : checkFiberConstant fixtureReport fixtureQuery
    [.first, .third] = false := by decide

/-! ## Non-descent -/
example : diagonalRetraction.forget (3, 5) = none ∧
    diagonalSection.down (3, 5) = none ∧
    diagonalSection.down (3, 3) = some 3 :=
  ⟨diagonal_nonDescent.1, rfl, rfl⟩
example : ¬ ∃ r : Discrete.TotalRetraction Nat (Nat × Nat),
    r.toPartial = diagonalRetraction := diagonal_not_total

/-! ## Rewrite normalization -/
/-- `aa ↦ a` normalization: `[1,1,1]` reaches the normal form `[1]`
    (path exhibited), `[0]` is already normal, and confluence
    (Newman WF via the length measure) makes normal forms unique. -/
example : Path (SemiThueStep [collapseRule]) [1, 1, 1] [1] :=
  .step (SemiThueStep.in_context (rule := collapseRule)
      (rules := [collapseRule]) (by decide) [] [1])
    (.single (SemiThueStep.in_context (rule := collapseRule)
      (rules := [collapseRule]) (by decide) [] []))
example : NormalForm (SemiThueStep [collapseRule]) [0] := by
  rintro b ⟨rule, hmem, l, r, ha, -⟩
  simp at hmem
  subst hmem
  have hlen := congrArg List.length ha
  simp [collapseRule] at hlen
  omega
/-- Deterministic decrement rewriting `n+1 ↦ n`: terminating (measure
    `id`), locally confluent (unique successor), hence confluent by
    Newman WF, with unique normal form `0` from `3`. -/
def decStep : Nat → Nat → Prop := fun a b => b + 1 = a
example : Confluent decStep :=
  newman_wf (terminating_of_measure id (fun a b h => by
      have h' : b + 1 = a := h
      simp only [id]; omega))
    (fun a b c hb hc => ⟨b, .refl, by
      have hb' : b + 1 = a := hb
      have hc' : c + 1 = a := hc
      have : b = c := by omega
      subst this; exact .refl⟩)
example : IsNormalFormOf decStep 3 0 ∧
    ∀ c, IsNormalFormOf decStep 3 c → c = 0 := by
  have hconf : Confluent decStep :=
    newman_wf (terminating_of_measure id (fun a b h => by
        have h' : b + 1 = a := h
        simp only [id]; omega))
      (fun a b c hb hc => ⟨b, .refl, by
        have hb' : b + 1 = a := hb
        have hc' : c + 1 = a := hc
        have : b = c := by omega
        subst this; exact .refl⟩)
  have hnf : IsNormalFormOf decStep 3 0 :=
    ⟨.step rfl (.step rfl (.single rfl)), fun b hb => by have hb' : b + 1 = 0 := hb; omega⟩
  exact ⟨hnf, fun c hc => (normalForm_unique (a := 3) (b := 0) (c := c) hconf hnf hc).symm⟩

/-! ## Triangle repair -/
/-- `x = (2,-1,4)`: curl `5`, repaired residual `5`, and no potential
    does better; with curl `0` repair reaches zero defect. -/
example : Omega.curl (fun | .e0 => 2 | .e1 => -1 | .e2 => (4 : Int)) = 5 ∧
    Omega.l1Nat (Omega.residual
      (fun | .e0 => 2 | .e1 => -1 | .e2 => (4 : Int))
      (Omega.potential (fun | .e0 => 2 | .e1 => -1 | .e2 => (4 : Int)))) = 5 :=
  ⟨rfl, Omega.l1_residual_attained _⟩
example : Omega.l1Nat (Omega.residual
      (fun | .e0 => 1 | .e1 => 1 | .e2 => (-2 : Int))
      (Omega.potential (fun | .e0 => 1 | .e1 => 1 | .e2 => (-2 : Int)))) = 0 := by
  rw [Omega.l1_residual_attained]; rfl

/-! ## Forged evidence rejected; replay collision -/
example : PFP.checkBound [⟨0, 0, 1, 2, 3, 4, 42⟩] ⟨0, 0, 1, 2, 3, 4, 42⟩
    ⟨⟨0, ⟨0, 0, 7⟩, .direct, some ⟨0, 999⟩, .none⟩, 1, 2, 3, 4⟩ = none :=
  PFP.authorized_spec_refuses_wrong_payload
example : PFP.replay [⟨1, 0, .direct⟩] = PFP.replay [⟨0, 1, .direct⟩] ∧
    ([⟨1, 0, .direct⟩] : PFP.CustodyChain) ≠ [⟨0, 1, .direct⟩] :=
  ⟨PFP.replay_collision.1, PFP.replay_collision.2.1⟩
example : PFP.appendBound [⟨0, 5, .direct, 0, 3, 4⟩]
    ⟨0, 6, .direct, 0, 3, 4⟩ 3 4 = none :=
  PFP.appendBound_refuses_replay (by decide)

/-! ## Budget exhaustion -/
example : Omega.runSteps 3 5 = none := Omega.budget_exhaustion 3 5 (by decide)
example : Omega.runSteps 5 3 = some 2 := Omega.runSteps_exact 5 3 (by decide)
example : Omega.advance ⟨2, 10⟩ 2 1 = none :=
  Omega.advance_refuses_no_progress (by decide)

/-! ## Normal-form preservation -/
example : NormalForms.signNF (-7) = 7 ∧
    NormalForms.listCost ([-3, 4].map NormalForms.signNF) =
      NormalForms.listCost [-3, 4] :=
  ⟨rfl, NormalForms.listCost_map_signNF _⟩
example : NormalForms.signSystem.Equiv (-7) 7 ∧
    NormalForms.signSystem.IsCanonical (NormalForms.signNF (-7)) :=
  ⟨rfl, NormalForms.signSystem.nf_isCanonical _⟩

/-! ## Frontier countermodels, exercised -/
example : ¬ ∀ (State : Type) (step : State → State) (defect : State → Nat),
    Frontier.GeneralConvergenceConjecture State step defect :=
  Frontier.generalConvergence_false_as_stated
example : Frontier.NewmanWF := Frontier.newmanWF_proved
end Ana051.Examples
