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
#print axioms Chalmers.ReflectiveRevisionBoundary.inverted_private_labels_preserve_all_public_marginals
#print axioms Chalmers.ReflectiveRevisionBoundary.reflective_updater_separated_from_self_tag_mimics
