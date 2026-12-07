import Init

namespace Chalmers.UnifiedPullbackObstruction

structure Pullback (U V X : Type) (r : U → X) (s : V → X) where
  phys : U
  phen : V
  compat : r phys = s phen

def InImage {α β : Type} (f : α → β) (pred : α → Prop) (y : β) : Prop :=
  ∃ a : α, pred a ∧ f a = y

def CompatibleNullLift {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) : Prop :=
  ∃ p : Pullback U V X r s, p.phys = u ∧ nullSet p.phen

def HasNullLiftOver {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) : Prop :=
  ∃ v : V, nullSet v ∧ s v = r u

theorem no_null_lift_over_iff_not_in_image
    {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) :
    (¬ HasNullLiftOver r s nullSet u) ↔ ¬ InImage s nullSet (r u) := by
  constructor
  · intro hno ⟨v, hv0, hsv⟩
    exact hno ⟨v, hv0, hsv⟩
  · intro hni ⟨v, hv0, hsv⟩
    exact hni ⟨v, hv0, hsv⟩

theorem no_compatible_null_lift_iff_not_in_image
    {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) :
    (¬ CompatibleNullLift r s nullSet u) ↔ ¬ InImage s nullSet (r u) := by
  constructor
  · intro hno ⟨v, hv0, hsv⟩
    exact hno ⟨⟨u, v, hsv.symm⟩, rfl, hv0⟩
  · intro hni ⟨p, hpu, hv0⟩
    apply hni
    refine ⟨p.phen, hv0, ?_⟩
    exact p.compat.symm.trans (congrArg r hpu)

def FiberDisjointImages {W U : Type} (q : W → U) (e : W → Bool) : Prop :=
  ¬ ∃ u : U, InImage q (fun w => e w = false) u ∧ InImage q (fun w => e w = true) u

def FiberConstant {W U : Type} (q : W → U) (e : W → Bool) : Prop :=
  ∀ w0 w1 : W, q w0 = q w1 → e w0 = e w1

theorem fixed_history_null_counterpart_iff
    {W U : Type} (q : W → U) (e : W → Bool) (u : U) :
    (∃ w : W, q w = u ∧ e w = false) ↔ InImage q (fun w => e w = false) u := by
  constructor
  · intro ⟨w, hqw, hew⟩
    exact ⟨w, hew, hqw⟩
  · intro ⟨w, hew, hqw⟩
    exact ⟨w, hqw, hew⟩

theorem fiber_disjoint_iff_fiber_constant
    {W U : Type} (q : W → U) (e : W → Bool) :
    FiberDisjointImages q e ↔ FiberConstant q e := by
  constructor
  · intro hdisj w0 w1 hq
    cases h0 : e w0 <;> cases h1 : e w1
    · rfl
    · exfalso
      exact hdisj ⟨q w0, ⟨w0, h0, rfl⟩, ⟨w1, h1, hq.symm⟩⟩
    · exfalso
      exact hdisj ⟨q w0, ⟨w1, h1, hq.symm⟩, ⟨w0, h0, rfl⟩⟩
    · rfl
  · intro hconst ⟨u, ⟨w0, h0, hq0⟩, ⟨w1, h1, hq1⟩⟩
    have heq : e w0 = e w1 := hconst w0 w1 (hq0.trans hq1.symm)
    rw [h0, h1] at heq
    exact Bool.noConfusion heq

theorem fiber_disjoint_iff_predicate_extractor
    {W U : Type} (q : W → U) (e : W → Bool) :
    FiberDisjointImages q e ↔ ∃ ext : U → Prop, ∀ w : W, ext (q w) ↔ e w = true := by
  constructor
  · intro hdisj
    have hconst : FiberConstant q e := (fiber_disjoint_iff_fiber_constant q e).mp hdisj
    refine ⟨fun u => ∃ w' : W, q w' = u ∧ e w' = true, ?_⟩
    intro w
    constructor
    · intro ⟨w', hqw', hew'⟩
      exact (hconst w w' hqw'.symm).trans hew'
    · intro hew
      exact ⟨w, rfl, hew⟩
  · intro ⟨ext, hext⟩ ⟨u, ⟨w0, h0, hq0⟩, ⟨w1, h1, hq1⟩⟩
    have hp1 : ext (q w1) := (hext w1).mpr h1
    have hp0 : ext (q w0) := hq0.symm ▸ hq1 ▸ hp1
    have ht0 : e w0 = true := (hext w0).mp hp0
    rw [h0] at ht0
    exact Bool.noConfusion ht0

def finAny : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ || finAny n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

theorem fin_any_eq_true_iff :
    ∀ (n : Nat) (f : Fin n → Bool), finAny n f = true ↔ ∃ i : Fin n, f i = true
  | 0, _ => by
      constructor
      · intro h
        exact Bool.noConfusion h
      · intro ⟨i, _⟩
        exact Fin.elim0 i
  | n + 1, f => by
      simp only [finAny, Bool.or_eq_true]
      constructor
      · intro h
        cases h with
        | inl h0 => exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
        | inr hr =>
            have ⟨j, hj⟩ := (fin_any_eq_true_iff n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).mp hr
            exact ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, hj⟩
      · intro ⟨i, hi⟩
        cases i with
        | mk val isLt =>
            cases val with
            | zero => exact Or.inl hi
            | succ k =>
                apply Or.inr
                exact (fin_any_eq_true_iff n (fun j => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).mpr
                  ⟨⟨k, Nat.lt_of_succ_lt_succ isLt⟩, hi⟩

theorem fiber_disjoint_iff_bool_extractor
    {n : Nat} {U : Type} [DecidableEq U] (q : Fin n → U) (e : Fin n → Bool) :
    FiberDisjointImages q e ↔ ∃ g : U → Bool, ∀ w : Fin n, g (q w) = e w := by
  constructor
  · intro hdisj
    have hconst : FiberConstant q e := (fiber_disjoint_iff_fiber_constant q e).mp hdisj
    refine ⟨fun u => finAny n (fun w => decide (q w = u) && e w), ?_⟩
    intro w
    cases hw : e w
    · apply Bool.eq_false_iff.mpr
      intro htrue
      have ⟨w', hw'⟩ := (fin_any_eq_true_iff n (fun j => decide (q j = q w) && e j)).mp htrue
      rw [Bool.and_eq_true, decide_eq_true_eq] at hw'
      have heq : e w = e w' := hconst w w' hw'.1.symm
      rw [hw, hw'.2] at heq
      exact Bool.noConfusion heq
    · apply (fin_any_eq_true_iff n (fun j => decide (q j = q w) && e j)).mpr
      refine ⟨w, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨rfl, hw⟩
  · intro ⟨g, hg⟩
    apply (fiber_disjoint_iff_fiber_constant q e).mpr
    intro w0 w1 hq
    rw [← hg w0, ← hg w1, hq]

abbrev Dist (α : Type) : Type := List (α × Nat)

def mapDist {α β : Type} (f : α → β) (d : Dist α) : Dist β :=
  d.map (fun xw => (f xw.1, xw.2))

def scaleDist {α : Type} (factor : Nat) (d : Dist α) : Dist α :=
  d.map (fun xw => (xw.1, factor * xw.2))

def bindDist {α β : Type} : Dist α → (α → Dist β) → Dist β
  | [], _ => []
  | xw :: rest, k => scaleDist xw.2 (k xw.1) ++ bindDist rest k

def eventWeight {α : Type} (pred : α → Bool) : Dist α → Nat
  | [] => 0
  | xw :: rest => (if pred xw.1 then xw.2 else 0) + eventWeight pred rest

inductive AdaptiveProtocol (I O : Type) where
  | halt : AdaptiveProtocol I O
  | act : I → (O → AdaptiveProtocol I O) → AdaptiveProtocol I O

def runKernel {I S O : Type} (kernel : I → S → Dist S) (readout : S → O) :
    AdaptiveProtocol I O → S → Dist (List O)
  | .halt, _ => [([], 1)]
  | .act i next, s =>
      bindDist (kernel i s) (fun s' =>
        let o := readout s'
        mapDist (fun tr => o :: tr) (runKernel kernel readout (next o) s'))

def liftKernel {I U : Type} (kernel : I → U → Dist U) (i : I) (ub : U × Bool) : Dist (U × Bool) :=
  mapDist (fun u' => (u', ub.2)) (kernel i ub.1)

def liftReadout {U O : Type} (readout : U → O) (ub : U × Bool) : O :=
  readout ub.1

theorem bind_map_dist {α β γ : Type} (f : α → β) (d : Dist α) (k : β → Dist γ) :
    bindDist (mapDist f d) k = bindDist d (fun a => k (f a)) := by
  induction d with
  | nil => rfl
  | cons xw rest ih =>
      exact congrArg (fun tail => scaleDist xw.2 (k (f xw.1)) ++ tail) ih

theorem bind_dist_congr {α β : Type} (d : Dist α) (k1 k2 : α → Dist β)
    (hk : ∀ a : α, k1 a = k2 a) :
    bindDist d k1 = bindDist d k2 := by
  induction d with
  | nil => rfl
  | cons xw rest ih =>
      rw [bindDist, bindDist, hk xw.1, ih]

theorem dark_copy_dist_eq_base
    {I U O : Type} (kernel : I → U → Dist U) (readout : U → O) :
    ∀ (p : AdaptiveProtocol I O) (u : U) (b : Bool),
      runKernel (liftKernel kernel) (liftReadout readout) p (u, b) =
        runKernel kernel readout p u
  | .halt, _, _ => rfl
  | .act i next, u, b => by
      simp only [runKernel, liftKernel, liftReadout, bind_map_dist]
      apply bind_dist_congr (kernel i u)
      intro u'
      rw [dark_copy_dist_eq_base kernel readout (next (readout u')) u' b]

theorem dark_copy_preserves_all_protocol_distributions
    {I U O : Type} (kernel : I → U → Dist U) (readout : U → O)
    (p : AdaptiveProtocol I O) (u : U) :
    runKernel (liftKernel kernel) (liftReadout readout) p (u, false) =
      runKernel (liftKernel kernel) (liftReadout readout) p (u, true) ∧
    ∀ pred : List O → Bool,
      eventWeight pred (runKernel (liftKernel kernel) (liftReadout readout) p (u, false)) =
        eventWeight pred (runKernel (liftKernel kernel) (liftReadout readout) p (u, true)) := by
  have hf := dark_copy_dist_eq_base kernel readout p u false
  have ht := dark_copy_dist_eq_base kernel readout p u true
  refine ⟨hf.trans ht.symm, ?_⟩
  intro pred
  rw [hf, ht]

def runStepTrace {I S O : Type} (step : I → S → S) (readout : S → O) :
    AdaptiveProtocol I O → S → List O
  | .halt, _ => []
  | .act i next, s =>
      let s' := step i s
      let o := readout s'
      o :: runStepTrace step readout (next o) s'

def liftStep {I U : Type} (step : I → U → U) (i : I) (ub : U × Bool) : U × Bool :=
  (step i ub.1, ub.2)

theorem dark_copy_deterministic_trace_invariant
    {I U O : Type} (step : I → U → U) (readout : U → O) :
    ∀ (p : AdaptiveProtocol I O) (u : U),
      runStepTrace (liftStep step) (liftReadout readout) p (u, false) =
        runStepTrace (liftStep step) (liftReadout readout) p (u, true)
  | .halt, _ => rfl
  | .act i next, u => by
      simp only [runStepTrace, liftStep, liftReadout]
      rw [dark_copy_deterministic_trace_invariant step readout (next (readout (step i u))) (step i u)]

structure QOrder (Q : Type) where
  le : Q → Q → Prop
  lt : Q → Q → Prop
  bot : Q
  le_refl : ∀ q : Q, le q q
  le_trans : ∀ a b c : Q, le a b → le b c → le a c
  lt_iff_le_not_le : ∀ a b : Q, lt a b ↔ le a b ∧ ¬ le b a
  bot_le : ∀ q : Q, le bot q

theorem qorder_not_lt_bot {Q : Type} (ord : QOrder Q) (q : Q) : ¬ ord.lt q ord.bot := by
  intro hlt
  have ⟨_, hnle⟩ := (ord.lt_iff_le_not_le q ord.bot).mp hlt
  exact hnle (ord.bot_le q)

def StrictMirroring {Occ R Q : Type}
    (rLt : R → R → Prop) (ord : QOrder Q) (v : Occ → R) (phi : Occ → Q) : Prop :=
  ∀ p q : Occ, rLt (v p) (v q) → ord.lt (phi p) (phi q)

def WeakMonotonicity {Occ R Q : Type}
    (rLe : R → R → Prop) (ord : QOrder Q) (v : Occ → R) (phi : Occ → Q) : Prop :=
  ∀ p q : Occ, rLe (v p) (v q) → ord.le (phi p) (phi q)

theorem strict_mirroring_excludes_bot
    {Occ R Q : Type} (rLt : R → R → Prop) (ord : QOrder Q)
    (v : Occ → R) (phi : Occ → Q) (c o : Occ)
    (hsm : StrictMirroring rLt ord v phi) (hcontrast : rLt (v c) (v o)) :
    phi o ≠ ord.bot := by
  intro hbot
  have hlt : ord.lt (phi c) (phi o) := hsm c o hcontrast
  rw [hbot] at hlt
  exact qorder_not_lt_bot ord (phi c) hlt

/-- Consumes `QOrder.le_trans` to propagate strict-mirroring order across a 3-occasion chain. -/
theorem strict_mirroring_three_occasion_order_trans
    {Occ R Q : Type} (rLt : R → R → Prop) (ord : QOrder Q)
    (v : Occ → R) (phi : Occ → Q) (a b c : Occ)
    (hsm : StrictMirroring rLt ord v phi)
    (hab : rLt (v a) (v b)) (hbc : rLt (v b) (v c)) :
    ord.le (phi a) (phi c) ∧ phi b ≠ ord.bot ∧ phi c ≠ ord.bot := by
  have hle_ab : ord.le (phi a) (phi b) :=
    ((ord.lt_iff_le_not_le (phi a) (phi b)).mp (hsm a b hab)).1
  have hle_bc : ord.le (phi b) (phi c) :=
    ((ord.lt_iff_le_not_le (phi b) (phi c)).mp (hsm b c hbc)).1
  exact ⟨ord.le_trans (phi a) (phi b) (phi c) hle_ab hle_bc,
    strict_mirroring_excludes_bot rLt ord v phi a b hsm hab,
    strict_mirroring_excludes_bot rLt ord v phi b c hsm hbc⟩

theorem weak_monotonicity_allows_constant_bot
    {Occ R Q : Type} (rLe : R → R → Prop) (ord : QOrder Q) (v : Occ → R) :
    WeakMonotonicity rLe ord v (fun _ => ord.bot) := by
  intro _ _ _
  exact ord.le_refl ord.bot

inductive TwoOcc where
  | refTrial
  | wordRevisionTrial
  deriving DecidableEq, Repr

inductive PhenLevel where
  | bot
  | dimRim
  | vividRim
  deriving DecidableEq, Repr

def phenRank : PhenLevel → Nat
  | .bot => 0
  | .dimRim => 1
  | .vividRim => 2

def phenQOrder : QOrder PhenLevel where
  le a b := phenRank a ≤ phenRank b
  lt a b := phenRank a < phenRank b
  bot := .bot
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ hab hbc := Nat.le_trans hab hbc
  lt_iff_le_not_le a b := by
    constructor
    · intro hlt
      exact ⟨Nat.le_of_lt hlt, Nat.not_le_of_gt hlt⟩
    · intro ⟨hle, hnle⟩
      exact Nat.lt_of_le_of_ne hle (fun heq => hnle (heq ▸ Nat.le_refl _))
  bot_le _ := Nat.zero_le _

def ratingCode : TwoOcc → Nat
  | .refTrial => 0
  | .wordRevisionTrial => 1

def constantDarkPhi : TwoOcc → PhenLevel :=
  fun _ => .bot

def litWitnessPhi : TwoOcc → PhenLevel
  | .refTrial => .dimRim
  | .wordRevisionTrial => .vividRim

theorem finite_weak_monotonicity_collapse_witness :
    ratingCode .refTrial < ratingCode .wordRevisionTrial ∧
    WeakMonotonicity (· ≤ ·) phenQOrder ratingCode constantDarkPhi ∧
    constantDarkPhi .wordRevisionTrial = phenQOrder.bot ∧
    ¬ StrictMirroring (· < ·) phenQOrder ratingCode constantDarkPhi ∧
    StrictMirroring (· < ·) phenQOrder ratingCode litWitnessPhi ∧
    litWitnessPhi .wordRevisionTrial ≠ phenQOrder.bot := by
  refine ⟨by decide, weak_monotonicity_allows_constant_bot (· ≤ ·) phenQOrder ratingCode, rfl, ?_, ?_, by decide⟩
  · intro hsm
    exact strict_mirroring_excludes_bot (· < ·) phenQOrder ratingCode constantDarkPhi
      .refTrial .wordRevisionTrial hsm (by decide) rfl
  · intro p q hpq
    cases p <;> cases q <;> simp only [ratingCode, litWitnessPhi, phenQOrder, phenRank] at hpq ⊢
    · exact False.elim (Nat.lt_irrefl 0 hpq)
    · decide
    · exact False.elim (Nat.not_lt_zero 1 hpq)
    · exact False.elim (Nat.lt_irrefl 1 hpq)

inductive SubjectCase where
  | originalSubject
  | darkDuplicate
  deriving DecidableEq, Repr

def ConditionalStrictMirroring
    {Agent Occ R Q : Type}
    (Bridge : Agent → Prop) (rLt : R → R → Prop) (ord : QOrder Q)
    (v : Agent → Occ → R) (phi : Agent → Occ → Q) : Prop :=
  ∀ a : Agent, Bridge a → StrictMirroring rLt ord (v a) (phi a)

theorem conditional_sm_requires_bridge_license
    {Agent Occ R Q : Type}
    (Bridge : Agent → Prop) (rLt : R → R → Prop) (ord : QOrder Q)
    (v : Agent → Occ → R) (phi : Agent → Occ → Q) (a : Agent) (c o : Occ)
    (hcsm : ConditionalStrictMirroring Bridge rLt ord v phi)
    (hbridge : Bridge a) (hcontrast : rLt (v a c) (v a o)) :
    phi a o ≠ ord.bot :=
  strict_mirroring_excludes_bot rLt ord (v a) (phi a) c o (hcsm a hbridge) hcontrast

def PresenceBridge : SubjectCase → Prop
  | .originalSubject => True
  | .darkDuplicate => False

def sharedRating : SubjectCase → TwoOcc → Nat :=
  fun _ occ => ratingCode occ

def sharedPresenceAssertion : SubjectCase → Bool :=
  fun _ => true

def boundaryPhi : SubjectCase → TwoOcc → PhenLevel
  | .originalSubject, occ => litWitnessPhi occ
  | .darkDuplicate, _ => .bot

theorem presence_premise_boundary_separation :
    (∀ s : SubjectCase, sharedRating s .refTrial < sharedRating s .wordRevisionTrial) ∧
    (sharedPresenceAssertion .originalSubject = sharedPresenceAssertion .darkDuplicate) ∧
    ConditionalStrictMirroring PresenceBridge (· < ·) phenQOrder sharedRating boundaryPhi ∧
    PresenceBridge .originalSubject ∧
    boundaryPhi .originalSubject .wordRevisionTrial ≠ phenQOrder.bot ∧
    ¬ PresenceBridge .darkDuplicate ∧
    ¬ StrictMirroring (· < ·) phenQOrder (sharedRating .darkDuplicate) (boundaryPhi .darkDuplicate) ∧
    boundaryPhi .darkDuplicate .wordRevisionTrial = phenQOrder.bot := by
  refine ⟨?_, rfl, ?_, trivial, by decide, (fun h => h), ?_, rfl⟩
  · intro s
    cases s <;> decide
  · intro s hb
    cases s with
    | originalSubject =>
        exact finite_weak_monotonicity_collapse_witness.2.2.2.2.1
    | darkDuplicate =>
        exact False.elim hb
  · exact finite_weak_monotonicity_collapse_witness.2.2.2.1

def isNullPhen : PhenLevel → Prop
  | .bot => True
  | _ => False

def trivialStalkR : Unit → Unit := fun _ => ()
def trivialStalkS : PhenLevel → Unit := fun _ => ()

def couplingStalkR : Unit → Bool := fun _ => true

def couplingStalkS : PhenLevel → Bool
  | .bot => false
  | _ => true

theorem finite_inhabited_pullback_coexistence_and_exclusion :
    (∃ pLit : Pullback Unit PhenLevel Unit trivialStalkR trivialStalkS,
      pLit.phys = () ∧ ¬ isNullPhen pLit.phen) ∧
    CompatibleNullLift trivialStalkR trivialStalkS isNullPhen () ∧
    (∃ pLit : Pullback Unit PhenLevel Bool couplingStalkR couplingStalkS,
      pLit.phys = () ∧ ¬ isNullPhen pLit.phen) ∧
    ¬ CompatibleNullLift couplingStalkR couplingStalkS isNullPhen () := by
  refine ⟨⟨⟨(), .vividRim, rfl⟩, rfl, (fun h => h)⟩,
          ⟨⟨(), .bot, rfl⟩, rfl, trivial⟩,
          ⟨⟨(), .vividRim, rfl⟩, rfl, (fun h => h)⟩,
          ?_⟩
  apply (no_compatible_null_lift_iff_not_in_image couplingStalkR couplingStalkS isNullPhen ()).mpr
  intro ⟨v, hv0, hsv⟩
  cases v with
  | bot => exact Bool.noConfusion hsv
  | dimRim => exact hv0
  | vividRim => exact hv0

end Chalmers.UnifiedPullbackObstruction

#print axioms Chalmers.UnifiedPullbackObstruction.no_null_lift_over_iff_not_in_image
#print axioms Chalmers.UnifiedPullbackObstruction.no_compatible_null_lift_iff_not_in_image
#print axioms Chalmers.UnifiedPullbackObstruction.fixed_history_null_counterpart_iff
#print axioms Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_fiber_constant
#print axioms Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_predicate_extractor
#print axioms Chalmers.UnifiedPullbackObstruction.fin_any_eq_true_iff
#print axioms Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_bool_extractor
#print axioms Chalmers.UnifiedPullbackObstruction.bind_map_dist
#print axioms Chalmers.UnifiedPullbackObstruction.bind_dist_congr
#print axioms Chalmers.UnifiedPullbackObstruction.dark_copy_dist_eq_base
#print axioms Chalmers.UnifiedPullbackObstruction.dark_copy_preserves_all_protocol_distributions
#print axioms Chalmers.UnifiedPullbackObstruction.dark_copy_deterministic_trace_invariant
#print axioms Chalmers.UnifiedPullbackObstruction.qorder_not_lt_bot
#print axioms Chalmers.UnifiedPullbackObstruction.strict_mirroring_excludes_bot
#print axioms Chalmers.UnifiedPullbackObstruction.strict_mirroring_three_occasion_order_trans
#print axioms Chalmers.UnifiedPullbackObstruction.weak_monotonicity_allows_constant_bot
#print axioms Chalmers.UnifiedPullbackObstruction.finite_weak_monotonicity_collapse_witness
#print axioms Chalmers.UnifiedPullbackObstruction.conditional_sm_requires_bridge_license
#print axioms Chalmers.UnifiedPullbackObstruction.presence_premise_boundary_separation
#print axioms Chalmers.UnifiedPullbackObstruction.finite_inhabited_pullback_coexistence_and_exclusion
