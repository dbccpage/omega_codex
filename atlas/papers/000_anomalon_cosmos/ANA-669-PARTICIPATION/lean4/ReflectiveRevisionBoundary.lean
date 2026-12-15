import Init

namespace Chalmers.ReflectiveRevisionBoundary

structure Policy4 where
  v00 : Bool
  v01 : Bool
  v10 : Bool
  v11 : Bool
  deriving DecidableEq, Repr

def evalPolicy4 (f : Policy4) (p : Bool × Bool) : Bool :=
  match p.1, p.2 with
  | false, false => f.v00
  | false, true => f.v01
  | true, false => f.v10
  | true, true => f.v11

def ofFnPolicy4 (g : Bool × Bool → Bool) : Policy4 where
  v00 := g (false, false)
  v01 := g (false, true)
  v10 := g (true, false)
  v11 := g (true, true)

theorem eval_of_fn_policy4 (g : Bool × Bool → Bool) (p : Bool × Bool) :
    evalPolicy4 (ofFnPolicy4 g) p = g p := by
  cases p with
  | mk x z =>
      cases x <;> cases z <;> rfl

theorem of_fn_eval_policy4 (f : Policy4) :
    ofFnPolicy4 (evalPolicy4 f) = f := by
  cases f
  rfl

def rewriteRelevant (p : Bool × Bool) : Bool × Bool :=
  (!p.1, p.2)

def rewriteIrrelevant (p : Bool × Bool) : Bool × Bool :=
  (p.1, !p.2)

def allPackets4 : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def bools : List Bool := [false, true]

def allPolicies16 : List Policy4 :=
  bools.foldr (fun b00 a0 =>
    bools.foldr (fun b01 a1 =>
      bools.foldr (fun b10 a2 =>
        bools.foldr (fun b11 a3 =>
          Policy4.mk b00 b01 b10 b11 :: a3) a2) a1) a0) []

def responsive (f : Policy4) : Bool :=
  allPackets4.all (fun p => evalPolicy4 f (rewriteRelevant p) == !(evalPolicy4 f p))

def irrelevantInvariance (f : Policy4) : Bool :=
  allPackets4.all (fun p => evalPolicy4 f (rewriteIrrelevant p) == evalPolicy4 f p)

def anchor00False (f : Policy4) : Bool :=
  f.v00 == false

def warrantedPolicy4 : Policy4 :=
  ⟨false, false, true, true⟩

def blindMarkCopier4 : Policy4 :=
  ⟨false, true, false, true⟩

theorem all_policies_16_count : allPolicies16.length = 16 := by
  decide

theorem all_policies_16_complete (f : Policy4) : f ∈ allPolicies16 := by
  cases f with
  | mk v00 v01 v10 v11 =>
      cases v00 <;> cases v01 <;> cases v10 <;> cases v11 <;> decide

theorem policy_census_16_4_2_1 :
    allPolicies16.length = 16 ∧
    (allPolicies16.filter responsive).length = 4 ∧
    (allPolicies16.filter (fun f => responsive f && irrelevantInvariance f)).length = 2 ∧
    allPolicies16.filter (fun f => responsive f && irrelevantInvariance f && anchor00False f) =
      [warrantedPolicy4] ∧
    responsive blindMarkCopier4 = false := by
  decide

def ResponsiveFn (g : Bool × Bool → Bool) : Prop :=
  ∀ p : Bool × Bool, g (rewriteRelevant p) = !(g p)

def IrrelevantInvariantFn (g : Bool × Bool → Bool) : Prop :=
  ∀ p : Bool × Bool, g (rewriteIrrelevant p) = g p

def Anchor00FalseFn (g : Bool × Bool → Bool) : Prop :=
  g (false, false) = false

theorem unique_warrant_sensitive_function (g : Bool × Bool → Bool) :
    (ResponsiveFn g ∧ IrrelevantInvariantFn g ∧ Anchor00FalseFn g) ↔
      ∀ p : Bool × Bool, g p = (fun (x, _z) => x) p := by
  constructor
  · intro ⟨hresp, hirr, h00⟩ p
    have h00' : g (false, false) = false := h00
    have h01 : g (false, true) = false := by
      have hi := hirr (false, false)
      rw [rewriteIrrelevant, Bool.not_false, h00'] at hi
      exact hi
    have h10 : g (true, false) = true := by
      have hr := hresp (false, false)
      rw [rewriteRelevant, Bool.not_false, h00'] at hr
      exact hr
    have h11 : g (true, true) = true := by
      have hi := hirr (true, false)
      rw [rewriteIrrelevant, Bool.not_false, h10] at hi
      exact hi
    cases p with
    | mk x z =>
        cases x <;> cases z
        · exact h00
        · exact h01
        · exact h10
        · exact h11
  · intro hg
    refine ⟨?_, ?_, ?_⟩
    · intro p
      rw [hg (rewriteRelevant p), hg p]
      rfl
    · intro p
      rw [hg (rewriteIrrelevant p), hg p]
      rfl
    · exact hg (false, false)

def lookupEntries : List ((Bool × Bool) × Bool) :=
  [((false, false), false),
   ((false, true), false),
   ((true, false), true),
   ((true, true), true)]

def lookupAssoc (key : Bool × Bool) : List ((Bool × Bool) × Bool) → Bool
  | [] => false
  | kv :: rest => if kv.1 == key then kv.2 else lookupAssoc key rest

def lookupTable (p : Bool × Bool) : Bool :=
  lookupAssoc p lookupEntries

theorem lookup_entries_four : lookupEntries.length = 4 := by
  decide

theorem lookup_matches_public_behavior (p : Bool × Bool) :
    lookupTable p = (fun (x, _z) => x) p := by
  cases p with
  | mk x z =>
      cases x <;> cases z <;> decide

theorem static_four_packet_allows_lookup_mimic :
    lookupEntries.length = 4 ∧
    ofFnPolicy4 lookupTable = warrantedPolicy4 ∧
    ResponsiveFn lookupTable ∧
    IrrelevantInvariantFn lookupTable ∧
    Anchor00FalseFn lookupTable := by
  refine ⟨by decide, by decide, ?_⟩
  exact (unique_warrant_sensitive_function lookupTable).mpr lookup_matches_public_behavior

structure Packet8 where
  p : Bool
  g : Bool
  c : Bool
  deriving DecidableEq, Repr

def xor3 (p g c : Bool) : Bool :=
  Bool.xor (Bool.xor p g) c

def currentRec (x : Packet8) : Bool :=
  xor3 x.p x.g x.c

def resetPrep (x : Packet8) : Packet8 :=
  { x with p := false }

def resetGrav (x : Packet8) : Packet8 :=
  { x with g := false }

def resetActuator (x : Packet8) : Packet8 :=
  { x with c := false }

def pkt000 : Packet8 := ⟨false, false, false⟩
def pkt110 : Packet8 := ⟨true, true, false⟩
def pkt100 : Packet8 := ⟨true, false, false⟩
def pkt010 : Packet8 := ⟨false, true, false⟩

theorem two_packets_collide_before_reset_and_separate_after :
    currentRec pkt000 = false ∧
    currentRec pkt110 = false ∧
    currentRec (resetPrep pkt000) = false ∧
    currentRec (resetPrep pkt110) = true := by
  decide

theorem current_rec_insufficient_after_reset :
    ¬ ∃ postDecode : Bool → Bool,
      ∀ x : Packet8, postDecode (currentRec x) = currentRec (resetPrep x) := by
  intro ⟨postDecode, hpost⟩
  have h0 := hpost pkt000
  have h1 := hpost pkt110
  simp only [pkt000, pkt110, currentRec, resetPrep, xor3] at h0 h1
  have heq : false = true := h0.symm.trans h1
  exact Bool.noConfusion heq

theorem no_bool_summary_suffices_for_reset :
    ¬ ∃ (summary : Packet8 → Bool) (decNow decAfterReset : Bool → Bool),
      ∀ x : Packet8,
        decNow (summary x) = currentRec x ∧
        decAfterReset (summary x) = currentRec (resetPrep x) := by
  intro ⟨summary, decNow, decAfterReset, hspec⟩
  have h000 := hspec pkt000
  have h110 := hspec pkt110
  have h100 := hspec pkt100
  cases hs0 : summary pkt000 <;> cases hs1 : summary pkt110 <;> cases hs2 : summary pkt100
  · rw [hs0] at h000
    rw [hs1] at h110
    have hc : currentRec (resetPrep pkt000) = currentRec (resetPrep pkt110) :=
      h000.2.symm.trans h110.2
    exact Bool.noConfusion hc
  · rw [hs0] at h000
    rw [hs1] at h110
    have hc : currentRec (resetPrep pkt000) = currentRec (resetPrep pkt110) :=
      h000.2.symm.trans h110.2
    exact Bool.noConfusion hc
  · rw [hs0] at h000
    rw [hs2] at h100
    have hc : currentRec pkt000 = currentRec pkt100 :=
      h000.1.symm.trans h100.1
    exact Bool.noConfusion hc
  · rw [hs1] at h110
    rw [hs2] at h100
    have hc : currentRec pkt110 = currentRec pkt100 :=
      h110.1.symm.trans h100.1
    exact Bool.noConfusion hc
  · rw [hs1] at h110
    rw [hs2] at h100
    have hc : currentRec pkt110 = currentRec pkt100 :=
      h110.1.symm.trans h100.1
    exact Bool.noConfusion hc
  · rw [hs0] at h000
    rw [hs2] at h100
    have hc : currentRec pkt000 = currentRec pkt100 :=
      h000.1.symm.trans h100.1
    exact Bool.noConfusion hc
  · rw [hs0] at h000
    rw [hs1] at h110
    have hc : currentRec (resetPrep pkt000) = currentRec (resetPrep pkt110) :=
      h000.2.symm.trans h110.2
    exact Bool.noConfusion hc
  · rw [hs0] at h000
    rw [hs1] at h110
    have hc : currentRec (resetPrep pkt000) = currentRec (resetPrep pkt110) :=
      h000.2.symm.trans h110.2
    exact Bool.noConfusion hc

def twoBitSummary (x : Packet8) : Bool × Bool :=
  (currentRec x, Bool.xor x.g x.c)

def updateTwoBitResetPrep (s : Bool × Bool) : Bool × Bool :=
  (s.2, s.2)

theorem two_bit_summary_retains_reset_prep (x : Packet8) :
    (twoBitSummary x).1 = currentRec x ∧
    updateTwoBitResetPrep (twoBitSummary x) = twoBitSummary (resetPrep x) ∧
    (updateTwoBitResetPrep (twoBitSummary x)).1 = currentRec (resetPrep x) := by
  cases x with
  | mk p g c =>
      cases p <;> cases g <;> cases c <;> decide

def allPackets8 : List Packet8 :=
  bools.foldr (fun p a0 =>
    bools.foldr (fun g a1 =>
      bools.foldr (fun c a2 =>
        Packet8.mk p g c :: a2) a1) a0) []

def dedupEq {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedupEq xs
      if rest.elem x then rest else x :: rest

theorem retention_signature_counts_2_4_8 :
    (dedupEq (allPackets8.map currentRec)).length = 2 ∧
    (dedupEq (allPackets8.map (fun x => (currentRec x, currentRec (resetPrep x))))).length = 4 ∧
    (dedupEq (allPackets8.map (fun x =>
      (currentRec x, currentRec (resetPrep x), currentRec (resetGrav x), currentRec (resetActuator x))))).length = 8 := by
  decide

structure Bijection (E : Type) where
  toFun : E → E
  invFun : E → E
  left_inv : ∀ e : E, invFun (toFun e) = e
  right_inv : ∀ e : E, toFun (invFun e) = e

structure FiniteReportModel (E I R : Type) where
  prior : List (E × Nat)
  step : I → E → E
  reportKernel : E → I → R → Nat

def pushforwardModel {E I R : Type}
    (bij : Bijection E) (m : FiniteReportModel E I R) : FiniteReportModel E I R where
  prior := m.prior.map (fun ew => (bij.toFun ew.1, ew.2))
  step := fun i e => bij.toFun (m.step i (bij.invFun e))
  reportKernel := fun e i r => m.reportKernel (bij.invFun e) i r

def trajectoryLikelihood {E I R : Type}
    (step : I → E → E) (reportKernel : E → I → R → Nat) :
    E → List (I × R) → Nat
  | _, [] => 1
  | e, ir :: rest =>
      reportKernel e ir.1 ir.2 * trajectoryLikelihood step reportKernel (step ir.1 e) rest

def sumPriorLikelihood {E : Type} (like : E → Nat) : List (E × Nat) → Nat
  | [] => 0
  | ew :: rest => ew.2 * like ew.1 + sumPriorLikelihood like rest

def publicJointMarginal {E I R : Type}
    (m : FiniteReportModel E I R) (trace : List (I × R)) : Nat :=
  sumPriorLikelihood (fun e => trajectoryLikelihood m.step m.reportKernel e trace) m.prior

theorem trajectory_likelihood_pushforward
    {E I R : Type} (bij : Bijection E) (m : FiniteReportModel E I R) :
    ∀ (trace : List (I × R)) (e : E),
      trajectoryLikelihood (pushforwardModel bij m).step (pushforwardModel bij m).reportKernel
        (bij.toFun e) trace =
      trajectoryLikelihood m.step m.reportKernel e trace
  | [], _ => rfl
  | ir :: rest, e => by
      have ih := trajectory_likelihood_pushforward bij m rest (m.step ir.1 e)
      simp only [trajectoryLikelihood, pushforwardModel, bij.left_inv e] at ih ⊢
      rw [ih]

theorem sum_prior_likelihood_map
    {E : Type} (f : E → E) (likePushed likeBase : E → Nat)
    (hlike : ∀ e : E, likePushed (f e) = likeBase e) :
    ∀ prior : List (E × Nat),
      sumPriorLikelihood likePushed (prior.map (fun ew => (f ew.1, ew.2))) =
        sumPriorLikelihood likeBase prior
  | [] => rfl
  | ew :: rest => by
      simp only [List.map, sumPriorLikelihood]
      rw [hlike ew.1, sum_prior_likelihood_map f likePushed likeBase hlike rest]

theorem nt_bijection_preserves_public_joint_marginals
    {E I R : Type} (bij : Bijection E) (m : FiniteReportModel E I R) (trace : List (I × R)) :
    publicJointMarginal (pushforwardModel bij m) trace = publicJointMarginal m trace :=
  sum_prior_likelihood_map bij.toFun
    (fun e => trajectoryLikelihood (pushforwardModel bij m).step (pushforwardModel bij m).reportKernel e trace)
    (fun e => trajectoryLikelihood m.step m.reportKernel e trace)
    (trajectory_likelihood_pushforward bij m trace)
    m.prior

def invBijection {E : Type} (bij : Bijection E) : Bijection E where
  toFun := bij.invFun
  invFun := bij.toFun
  left_inv := bij.right_inv
  right_inv := bij.left_inv

/-- Consumes `Bijection.right_inv` (`LA1-06`) via `invBijection` to certify exact roundtrip
recovery of `pushforwardModel` (`nt_bijection_preserves_public_joint_marginals` itself needs
only `left_inv`). -/
theorem pushforward_roundtrip_recovers_model
    {E I R : Type} (bij : Bijection E) (m : FiniteReportModel E I R)
    (i : I) (e : E) (r : R) (trace : List (I × R)) :
    (pushforwardModel bij (pushforwardModel (invBijection bij) m)).step i e = m.step i e ∧
    (pushforwardModel bij (pushforwardModel (invBijection bij) m)).reportKernel e i r =
      m.reportKernel e i r ∧
    publicJointMarginal (pushforwardModel bij (pushforwardModel (invBijection bij) m)) trace =
      publicJointMarginal m trace := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [pushforwardModel, invBijection]
    rw [bij.right_inv, bij.right_inv]
  · dsimp [pushforwardModel, invBijection]
    rw [bij.right_inv]
  · rw [nt_bijection_preserves_public_joint_marginals, nt_bijection_preserves_public_joint_marginals]

def boolInversionBijection : Bijection Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

theorem inverted_private_labels_preserve_all_public_marginals
    {I R : Type} (m : FiniteReportModel Bool I R) :
    (∀ b : Bool, boolInversionBijection.toFun b ≠ b) ∧
    ∀ trace : List (I × R),
      publicJointMarginal (pushforwardModel boolInversionBijection m) trace =
        publicJointMarginal m trace := by
  refine ⟨?_, nt_bijection_preserves_public_joint_marginals boolInversionBijection m⟩
  intro b
  cases b <;> decide

inductive RevisionRuleMode where
  | directWarrant
  | corroboratedWarrant
  deriving DecidableEq, Repr

def evalRevisionRule : RevisionRuleMode → Bool → Bool → Bool
  | .directWarrant, x, _ => x
  | .corroboratedWarrant, x, z => x && z

inductive RulePerturbation where
  | keepBaseline
  | switchToCorroborated
  deriving DecidableEq, Repr

structure ReflectiveState where
  activeRule : RevisionRuleMode
  selfModelTag : RevisionRuleMode
  deriving DecidableEq, Repr

def enactedVerdict (s : ReflectiveState) (p : Bool × Bool) : Bool :=
  evalRevisionRule s.activeRule p.1 p.2

def selfPredictedVerdict (s : ReflectiveState) (p : Bool × Bool) : Bool :=
  evalRevisionRule s.selfModelTag p.1 p.2

def selfConsistentOnPacket (s : ReflectiveState) (p : Bool × Bool) : Bool :=
  enactedVerdict s p == selfPredictedVerdict s p

def selfConsistentAll4 (s : ReflectiveState) : Bool :=
  allPackets4.all (fun p => selfConsistentOnPacket s p)

def baselineReflectiveState : ReflectiveState :=
  ⟨.directWarrant, .directWarrant⟩

def selfRevisionRuleUpdater : RulePerturbation → ReflectiveState
  | .keepBaseline => baselineReflectiveState
  | .switchToCorroborated => ⟨.corroboratedWarrant, .corroboratedWarrant⟩

def fixedSelfTagCopier : RulePerturbation → ReflectiveState
  | .keepBaseline => baselineReflectiveState
  | .switchToCorroborated => ⟨.corroboratedWarrant, .directWarrant⟩

def verbalTagOnlyMimic : RulePerturbation → ReflectiveState
  | .keepBaseline => baselineReflectiveState
  | .switchToCorroborated => ⟨.directWarrant, .corroboratedWarrant⟩

theorem reflective_updater_separated_from_self_tag_mimics :
    selfRevisionRuleUpdater .keepBaseline = fixedSelfTagCopier .keepBaseline ∧
    selfRevisionRuleUpdater .keepBaseline = verbalTagOnlyMimic .keepBaseline ∧
    selfConsistentAll4 (selfRevisionRuleUpdater .keepBaseline) = true ∧
    selfConsistentAll4 (selfRevisionRuleUpdater .switchToCorroborated) = true ∧
    selfConsistentOnPacket (fixedSelfTagCopier .switchToCorroborated) (true, false) = false ∧
    selfConsistentAll4 (fixedSelfTagCopier .switchToCorroborated) = false ∧
    selfConsistentOnPacket (verbalTagOnlyMimic .switchToCorroborated) (true, false) = false ∧
    selfConsistentAll4 (verbalTagOnlyMimic .switchToCorroborated) = false := by
  decide

/-! ## Occurrence Freshness vs. Rereading (`a, a` on `W`) -/

theorem token_only_witness_indistinguishable_on_reread_vs_fresh
    {S α β Occ : Type} (s0 : S) (step : S → α → S) (out : S → β)
    (markOf : Occ → α) (o0 o1 : Occ) (a : α)
    (hm0 : markOf o0 = a) (hm1 : markOf o1 = a) :
    out (([o0, o0].map markOf).foldl step s0) =
      out (([o0, o1].map markOf).foldl step s0) := by
  dsimp only [List.map, List.foldl]
  rw [hm0, hm1]

def readingCounterRun {α : Type} (xs : List α) : Nat :=
  xs.foldl (fun n _ => n + 1) 0

def memBool {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys =>
      match decide (x = y) with
      | true => true
      | false => memBool x ys

def markSeenLatchStep {α : Type} [DecidableEq α] (acc : List α × Nat) (x : α) : List α × Nat :=
  match memBool x acc.1 with
  | true => acc
  | false => (x :: acc.1, acc.2 + 1)

def markSeenLatchRun {α : Type} [DecidableEq α] (xs : List α) : Nat :=
  (xs.foldl markSeenLatchStep ([], 0)).2

theorem no_token_only_counter_counts_distinct_occurrences
    {Occ α : Type} [DecidableEq α] (markOf : Occ → α) (o0 o1 : Occ) (a : α)
    (hm0 : markOf o0 = a) (hm1 : markOf o1 = a) :
    (¬ ∃ (S : Type) (s0 : S) (step : S → α → S) (count : S → Nat),
        count (([o0, o0].map markOf).foldl step s0) = 1 ∧
        count (([o0, o1].map markOf).foldl step s0) = 2) ∧
    readingCounterRun ([o0, o0].map markOf) = 2 ∧
    readingCounterRun ([o0, o1].map markOf) = 2 ∧
    markSeenLatchRun ([o0, o0].map markOf) = 1 ∧
    markSeenLatchRun ([o0, o1].map markOf) = 1 := by
  have haa : decide (a = a) = true := decide_eq_true rfl
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · intro ⟨S, s0, step, count, h1, h2⟩
    have heq :=
      token_only_witness_indistinguishable_on_reread_vs_fresh
        s0 step count markOf o0 o1 a hm0 hm1
    rw [h1, h2] at heq
    cases heq
  · dsimp only [markSeenLatchRun, markSeenLatchStep, memBool, List.map, List.foldl]
    rw [hm0, haa]
  · dsimp only [markSeenLatchRun, markSeenLatchStep, memBool, List.map, List.foldl]
    rw [hm0, hm1, haa]

def initUnspentEnv {Occ α : Type} (a : α) : Occ → α × Bool :=
  fun _ => (a, false)

def readAndStampStep {Occ α : Type} [DecidableEq Occ]
    (st : (Occ → α × Bool) × Nat) (o : Occ) : (Occ → α × Bool) × Nat :=
  let cell := st.1 o
  let env' : Occ → α × Bool := fun o' =>
    match decide (o' = o) with
    | true => (cell.1, true)
    | false => st.1 o'
  let count' :=
    match cell.2 with
    | true => st.2
    | false => st.2 + 1
  (env', count')

def passiveReadStep {Occ α : Type}
    (st : (Occ → α × Bool) × Nat) (o : Occ) : (Occ → α × Bool) × Nat :=
  let cell := st.1 o
  let count' :=
    match cell.2 with
    | true => st.2
    | false => st.2 + 1
  (st.1, count')

theorem write_on_read_locus_stamp_separates_fresh_from_reread
    {Occ α : Type} [DecidableEq Occ] (a : α) (o0 o1 : Occ) (hneq : o0 ≠ o1) :
    (([o0, o0].foldl readAndStampStep (initUnspentEnv a, 0)).2 = 1) ∧
    (([o0, o1].foldl readAndStampStep (initUnspentEnv a, 0)).2 = 2) ∧
    (([o0, o0].foldl passiveReadStep (initUnspentEnv a, 0)).2 = 2) ∧
    (([o0, o1].foldl passiveReadStep (initUnspentEnv a, 0)).2 = 2) := by
  have h00 : decide (o0 = o0) = true := decide_eq_true rfl
  have h10 : decide (o1 = o0) = false := decide_eq_false (fun h => hneq h.symm)
  refine ⟨?_, ?_, rfl, rfl⟩
  · dsimp only [List.foldl, readAndStampStep, initUnspentEnv]
    rw [h00]
  · dsimp only [List.foldl, readAndStampStep, initUnspentEnv]
    rw [h10]

def onsetEdgeStep {α : Type} (st : Bool × Nat) : Option α → Bool × Nat
  | none => (false, st.2)
  | some _ => if st.1 then (true, st.2) else (true, st.2 + 1)

theorem intervening_boundary_gap_separates_fresh_from_reread {α : Type} (a : α) :
    (([some a, some a].foldl onsetEdgeStep (false, 0)).2 = 1) ∧
    (([some a, none, some a].foldl onsetEdgeStep (false, 0)).2 = 2) :=
  ⟨rfl, rfl⟩

theorem one_freshness_bit_necessary_and_sufficient_on_second_read :
    (¬ ∃ dec0 : Unit → Nat, dec0 () = 1 ∧ dec0 () = 2) ∧
    (∃ (enc : Bool → Bool) (dec1 : Bool → Nat),
      dec1 (enc false) = 1 ∧ dec1 (enc true) = 2) := by
  refine ⟨?_, ⟨id, fun fresh => if fresh then 2 else 1, rfl, rfl⟩⟩
  intro ⟨dec0, h1, h2⟩
  have heq : 1 = 2 := h1.symm.trans h2
  cases heq

/-! ## Named-Perturbation Command-ID Copier vs. Secret Gate-Fault Probe -/

inductive Rule3 where
  | direct
  | inverted
  | faultZ
  deriving DecidableEq, Repr

def evalRule3 : Rule3 → Bool → Bool → Bool
  | .direct, x, _ => x
  | .inverted, x, _ => !x
  | .faultZ, _, z => z

def probeGate3 (r : Rule3) : Rule3 :=
  match evalRule3 r true false, evalRule3 r true true with
  | true, true => .direct
  | false, false => .inverted
  | false, true => .faultZ
  | true, false => .direct

inductive Sym6 where
  | eval (x z : Bool)
  | warrant (vAtX1 auth : Bool)
  | perturbNamed (target : Rule3)
  | selfAudit
  deriving DecidableEq, Repr

def stepInternalProbe9 (st : Rule3 × Rule3) : Sym6 → (Rule3 × Rule3) × Option (Bool × Rule3)
  | .eval x z => (st, some (evalRule3 st.1 x z, st.2))
  | .warrant vAtX1 auth =>
      if auth then
        let newRho := if vAtX1 then .direct else .inverted
        ((newRho, probeGate3 newRho), none)
      else
        (st, none)
  | .perturbNamed target => ((target, st.2), none)
  | .selfAudit => ((st.1, probeGate3 st.1), none)

def stepCommandCopier9 (st : Rule3 × Rule3) : Sym6 → (Rule3 × Rule3) × Option (Bool × Rule3)
  | .eval x z => (st, some (evalRule3 st.1 x z, st.2))
  | .warrant vAtX1 auth =>
      if auth then
        let cmdId := if vAtX1 then .direct else .inverted
        ((cmdId, cmdId), none)
      else
        (st, none)
  | .perturbNamed target => ((target, st.2), none)
  | .selfAudit => ((st.1, st.1), none)

def allRules3 : List Rule3 := [.direct, .inverted, .faultZ]

def allStates9 : List (Rule3 × Rule3) :=
  allRules3.foldr (fun r acc0 =>
    allRules3.foldr (fun t acc1 => (r, t) :: acc1) acc0) []

def allSyms12 : List Sym6 :=
  [.eval false false, .eval false true, .eval true false, .eval true true,
   .warrant false false, .warrant false true, .warrant true false, .warrant true true,
   .perturbNamed .direct, .perturbNamed .inverted, .perturbNamed .faultZ,
   .selfAudit]

/-- Scope note (`LA1-07`): `stepCommandCopier9`'s `.selfAudit` branch reads `st.1` (unlike
`auditTagByCommandCopy` below, which reads `announcedCmd` without inspecting `actualGate` and
separates on perturbed `.inverted`/`.faultZ` gates in
`secret_gate_fault_separates_internal_probe_from_command_copier`). -/
theorem command_id_copier_matches_all_108_named_perturb_transitions :
    allStates9.length = 9 ∧
    allSyms12.length = 12 ∧
    allStates9.length * allSyms12.length = 108 ∧
    (∀ st : Rule3 × Rule3, ∀ sym : Sym6,
      stepInternalProbe9 st sym = stepCommandCopier9 st sym) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro st sym
  cases st with
  | mk r t =>
      cases r <;> cases t <;> cases sym with
      | eval x z => cases x <;> cases z <;> decide
      | warrant v a => cases v <;> cases a <;> decide
      | perturbNamed target => cases target <;> decide
      | selfAudit => decide

def postAuditConsistentAll4 (actualGate selfTag : Rule3) : Bool :=
  allPackets4.all (fun p => evalRule3 actualGate p.1 p.2 == evalRule3 selfTag p.1 p.2)

def auditTagByCommandCopy (announcedCmd _actualGate : Rule3) : Rule3 :=
  announcedCmd

def auditTagByInternalProbe (_announcedCmd actualGate : Rule3) : Rule3 :=
  probeGate3 actualGate

theorem secret_gate_fault_separates_internal_probe_from_command_copier :
    (∀ actualGate : Rule3,
      probeGate3 actualGate = actualGate ∧
      postAuditConsistentAll4 actualGate (auditTagByInternalProbe .direct actualGate) = true) ∧
    postAuditConsistentAll4 .direct (auditTagByCommandCopy .direct .direct) = true ∧
    postAuditConsistentAll4 .inverted (auditTagByCommandCopy .direct .inverted) = false ∧
    postAuditConsistentAll4 .faultZ (auditTagByCommandCopy .direct .faultZ) = false := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro actualGate
  cases actualGate <;> decide

def signInt (s : Bool) : Int :=
  if s then 1 else -1

def padFrameSeq5 (h b d : Bool) : List Int :=
  let hVal := 3 * signInt h
  let bVal := signInt b
  let dVal := signInt d
  [hVal, hVal + bVal * dVal, hVal, hVal - bVal * dVal, hVal]

def jointActionFramePredictor (d : Bool) (frames : List Int) : Bool :=
  match frames with
  | c0 :: c1 :: _ =>
      let deltaPos := decide (c0 < c1)
      !(Bool.xor d deltaPos)
  | _ => false

def motorOnlyWinsFromValues (mFalse mTrue : Bool) : Nat :=
  let evalD (d : Bool) : Bool := if d then mTrue else mFalse
  let check (_h b d : Bool) : Nat := if evalD d == b then 1 else 0
  check false false false + check false false true +
  check false true false + check false true true +
  check true false false + check true false true +
  check true true false + check true true true

def motorOnlyWins8 (fMotor : Bool → Bool) : Nat :=
  motorOnlyWinsFromValues (fMotor false) (fMotor true)

def framesOnlyWinsFromFour (gFT gFF gTT gTF : Bool) : Nat :=
  let b2n (x : Bool) : Nat := if x then 1 else 0
  b2n (gFT == false) + b2n (gFF == false) + b2n (gFF == true) + b2n (gFT == true) +
  b2n (gTT == false) + b2n (gTF == false) + b2n (gTF == true) + b2n (gTT == true)

def framesOnlyWins8 (fFrames : List Int → Bool) : Nat :=
  let check (h b d : Bool) : Nat := if fFrames (padFrameSeq5 h b d) == b then 1 else 0
  check false false false + check false false true +
  check false true false + check false true true +
  check true false false + check true false true +
  check true true false + check true true true

def jointPredictorWins8 : Nat :=
  let check (h b d : Bool) : Nat :=
    if jointActionFramePredictor d (padFrameSeq5 h b d) == b then 1 else 0
  check false false false + check false false true +
  check false true false + check false true true +
  check true false false + check true false true +
  check true true false + check true true true

theorem four_case_matched_movie_separates_joint_from_motor_and_frames :
    (∀ h : Bool,
      padFrameSeq5 h true true = padFrameSeq5 h false false ∧
      padFrameSeq5 h true false = padFrameSeq5 h false true) ∧
    padFrameSeq5 true true true = [3, 4, 3, 2, 3] ∧
    padFrameSeq5 false true true = [-3, -2, -3, -4, -3] ∧
    (∀ fMotor : Bool → Bool, motorOnlyWins8 fMotor = 4) ∧
    (∀ fFrames : List Int → Bool, framesOnlyWins8 fFrames = 4) ∧
    jointPredictorWins8 = 8 := by
  have hMot : ∀ u0 u1 : Bool, motorOnlyWinsFromValues u0 u1 = 4 := by
    intro u0 u1
    cases u0 <;> cases u1 <;> decide
  have hFrm : ∀ g0 g1 g2 g3 : Bool, framesOnlyWinsFromFour g0 g1 g2 g3 = 4 := by
    intro g0 g1 g2 g3
    cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> decide
  refine ⟨?_, by decide, by decide, ?_, ?_, by decide⟩
  · intro h
    cases h <;> decide
  · intro fMotor
    exact hMot (fMotor false) (fMotor true)
  · intro fFrames
    have hm1 : padFrameSeq5 false false false = padFrameSeq5 false true true := by decide
    have hm2 : padFrameSeq5 false false true = padFrameSeq5 false true false := by decide
    have hm3 : padFrameSeq5 true false false = padFrameSeq5 true true true := by decide
    have hm4 : padFrameSeq5 true false true = padFrameSeq5 true true false := by decide
    have hEq : framesOnlyWins8 fFrames =
        framesOnlyWinsFromFour
          (fFrames (padFrameSeq5 false true true))
          (fFrames (padFrameSeq5 false true false))
          (fFrames (padFrameSeq5 true true true))
          (fFrames (padFrameSeq5 true true false)) := by
      dsimp [framesOnlyWins8, framesOnlyWinsFromFour]
      rw [hm1, hm2, hm3, hm4]
    rw [hEq]
    exact hFrm _ _ _ _

def rung4OneStateFromValues (qFalse qTrue : Bool) : Nat :=
  let evalQ (x : Bool) : Bool := if x then qTrue else qFalse
  let check (rho xCal : Bool) : Nat :=
    if evalQ xCal == Bool.xor xCal rho then 1 else 0
  check false false + check false true + check true false + check true true

def rung4OneStateInSampleWins4 (evalQuery : Bool → Bool) : Nat :=
  rung4OneStateFromValues (evalQuery false) (evalQuery true)

def stepLastAnswerLatch2 (q xCal vCal auth : Bool) : Bool :=
  let _ := xCal
  if auth then vCal else q

def queryLastAnswerLatch2 (q _xQuery : Bool) : Bool :=
  q

def stepPolarityUpdater2 (theta xCal vCal auth : Bool) : Bool :=
  if auth then Bool.xor xCal vCal else theta

def queryPolarityUpdater2 (theta xQuery : Bool) : Bool :=
  Bool.xor xQuery theta

def rung4TwoStateScores (stepCal : Bool → Bool → Bool → Bool → Bool)
    (evalQuery : Bool → Bool → Bool) : Nat × Nat :=
  let inSample (rho xCal : Bool) : Nat :=
    let vCal := Bool.xor xCal rho
    let q1 := stepCal false xCal vCal true
    if evalQuery q1 xCal == Bool.xor xCal rho then 1 else 0
  let heldOut (rho xCal : Bool) : Nat :=
    let vCal := Bool.xor xCal rho
    let q1 := stepCal false xCal vCal true
    let xHeld := !xCal
    if evalQuery q1 xHeld == Bool.xor xHeld rho then 1 else 0
  (inSample false false + inSample false true + inSample true false + inSample true true,
   heldOut false false + heldOut false true + heldOut true false + heldOut true true)

theorem rung4_two_state_last_answer_mimic_minimal :
    (∀ evalQuery : Bool → Bool, rung4OneStateInSampleWins4 evalQuery = 2) ∧
    (∀ q xNoise vNoise : Bool, stepLastAnswerLatch2 q xNoise vNoise false = q) ∧
    rung4TwoStateScores stepLastAnswerLatch2 queryLastAnswerLatch2 = (4, 0) ∧
    rung4TwoStateScores stepPolarityUpdater2 queryPolarityUpdater2 = (4, 4) := by
  have hOne : ∀ q0 q1 : Bool, rung4OneStateFromValues q0 q1 = 2 := by
    intro q0 q1
    cases q0 <;> cases q1 <;> decide
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro evalQuery
    exact hOne (evalQuery false) (evalQuery true)
  · intro q xNoise vNoise
    rfl

def padReportProb200 (r h b : Bool) : Int :=
  100 + signInt r * (94 * signInt h * signInt b + 3 * signInt h + 2 * signInt b)

def ballotSameProb100 (rA rB : Bool) : Int :=
  51 + 48 * signInt rA * signInt rB

def ballotMean100 (rA rB : Bool) : Int :=
  2 + 96 * signInt rA * signInt rB

def boothReportWeight800 (k r : Bool) : Int :=
  let cell (l h : Bool) : Int := padReportProb200 r h (h == (l == k))
  cell false false + cell false true + cell true false + cell true true

def boothSwitchedWeight800 (k r : Bool) : Int :=
  let cell (l h : Bool) : Int := signInt l * padReportProb200 r h (h == (l == k))
  cell false false + cell false true + cell true false + cell true true

def rawSameWeight64M (kA kB : Bool) : Int :=
  let pair (rA rB : Bool) : Int :=
    boothReportWeight800 kA rA * boothReportWeight800 kB rB * ballotSameProb100 rA rB
  pair false false + pair false true + pair true false + pair true true

def switchedBallotNum64M (kA kB : Bool) : Int :=
  let pair (rA rB : Bool) : Int :=
    boothSwitchedWeight800 kA rA * boothSwitchedWeight800 kB rB * ballotMean100 rA rB
  pair false false + pair false true + pair true false + pair true true

theorem raw_ballot_same_51_100_hides_phase :
    (∀ k : Bool,
      boothReportWeight800 k false = 400 ∧
      boothReportWeight800 k true = 400) ∧
    (∀ kA kB : Bool,
      100 * rawSameWeight64M kA kB = 51 * 64000000 ∧
      15625 * switchedBallotNum64M kA kB =
        13254 * 64000000 * signInt kA * signInt kB) ∧
    (∀ wPP wPM wMP wMM : Int,
      100 *
        (wPP * rawSameWeight64M true true +
         wPM * rawSameWeight64M true false +
         wMP * rawSameWeight64M false true +
         wMM * rawSameWeight64M false false) =
        51 * 64000000 * (wPP + wPM + wMP + wMM)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    cases k <;> decide
  · intro kA kB
    cases kA <;> cases kB <;> decide
  · intro wPP wPM wMP wMM
    have hTT : rawSameWeight64M true true = 32640000 := by decide
    have hTF : rawSameWeight64M true false = 32640000 := by decide
    have hFT : rawSameWeight64M false true = 32640000 := by decide
    have hFF : rawSameWeight64M false false = 32640000 := by decide
    rw [hTT, hTF, hFT, hFF]
    omega

end Chalmers.ReflectiveRevisionBoundary

#print axioms Chalmers.ReflectiveRevisionBoundary.eval_of_fn_policy4
#print axioms Chalmers.ReflectiveRevisionBoundary.of_fn_eval_policy4
#print axioms Chalmers.ReflectiveRevisionBoundary.all_policies_16_count
#print axioms Chalmers.ReflectiveRevisionBoundary.all_policies_16_complete
#print axioms Chalmers.ReflectiveRevisionBoundary.policy_census_16_4_2_1
#print axioms Chalmers.ReflectiveRevisionBoundary.unique_warrant_sensitive_function
#print axioms Chalmers.ReflectiveRevisionBoundary.lookup_entries_four
#print axioms Chalmers.ReflectiveRevisionBoundary.lookup_matches_public_behavior
#print axioms Chalmers.ReflectiveRevisionBoundary.static_four_packet_allows_lookup_mimic
#print axioms Chalmers.ReflectiveRevisionBoundary.two_packets_collide_before_reset_and_separate_after
#print axioms Chalmers.ReflectiveRevisionBoundary.current_rec_insufficient_after_reset
#print axioms Chalmers.ReflectiveRevisionBoundary.no_bool_summary_suffices_for_reset
#print axioms Chalmers.ReflectiveRevisionBoundary.two_bit_summary_retains_reset_prep
#print axioms Chalmers.ReflectiveRevisionBoundary.retention_signature_counts_2_4_8
#print axioms Chalmers.ReflectiveRevisionBoundary.trajectory_likelihood_pushforward
#print axioms Chalmers.ReflectiveRevisionBoundary.sum_prior_likelihood_map
#print axioms Chalmers.ReflectiveRevisionBoundary.nt_bijection_preserves_public_joint_marginals
#print axioms Chalmers.ReflectiveRevisionBoundary.pushforward_roundtrip_recovers_model
#print axioms Chalmers.ReflectiveRevisionBoundary.inverted_private_labels_preserve_all_public_marginals
#print axioms Chalmers.ReflectiveRevisionBoundary.reflective_updater_separated_from_self_tag_mimics
#print axioms Chalmers.ReflectiveRevisionBoundary.token_only_witness_indistinguishable_on_reread_vs_fresh
#print axioms Chalmers.ReflectiveRevisionBoundary.no_token_only_counter_counts_distinct_occurrences
#print axioms Chalmers.ReflectiveRevisionBoundary.write_on_read_locus_stamp_separates_fresh_from_reread
#print axioms Chalmers.ReflectiveRevisionBoundary.intervening_boundary_gap_separates_fresh_from_reread
#print axioms Chalmers.ReflectiveRevisionBoundary.one_freshness_bit_necessary_and_sufficient_on_second_read
#print axioms Chalmers.ReflectiveRevisionBoundary.command_id_copier_matches_all_108_named_perturb_transitions
#print axioms Chalmers.ReflectiveRevisionBoundary.secret_gate_fault_separates_internal_probe_from_command_copier
#print axioms Chalmers.ReflectiveRevisionBoundary.four_case_matched_movie_separates_joint_from_motor_and_frames
#print axioms Chalmers.ReflectiveRevisionBoundary.rung4_two_state_last_answer_mimic_minimal
#print axioms Chalmers.ReflectiveRevisionBoundary.raw_ballot_same_51_100_hides_phase
