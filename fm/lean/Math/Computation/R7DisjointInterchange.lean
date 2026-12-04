import Computation.R7NativeBoundary

/-! Rank 15 of OWE-350. Two disjoint copies of the native DER-702 swap in
arbitrary contexts, with actual move lists and DER-14901 tape replays. -/
namespace OmegaCodex.Computation.R7DisjointInterchange

open ReachCertificate (Move swapRules applyMove check)
open R7NativeBoundary (Wire NativeAccept swapTransport)
open WitnessedDifference.ReachCheckerAsReach (Mark checkerRules encodeCheckerWord
  checker_accept_of_check_true checker_refuse_of_check_false reachChecker_iff_check detRun)
open WitnessedDifference.WitnessedIdentityGroupoid (WPath2 wpath2_of_eq)

def twoSites (before first gap second after : Wire) : Wire :=
  before ++ (first ++ (gap ++ (second ++ after)))

def leftOffset (before : Wire) : Move := (0, before.length)

def rightOffset (before gap : Wire) : Move := (0, before.length + 2 + gap.length)

/-- The DER-702 checker tests the left side at the specified offset. -/
theorem at_site (before after : Wire) :
    applyMove swapRules (before ++ ([1,2] ++ after)) (leftOffset before) =
      some (before ++ ([2,1] ++ after)) := by
  simp [leftOffset, applyMove, swapRules, ReachCertificate.stripPrefix,
    List.append_assoc]

private theorem at_left (before gap other after : Wire) :
    applyMove swapRules (twoSites before [1,2] gap other after) (leftOffset before) =
      some (twoSites before [2,1] gap other after) :=
  at_site before (gap ++ (other ++ after))

private theorem at_right (before other gap after : Wire) (width : other.length = 2) :
    applyMove swapRules (twoSites before other gap [1,2] after) (rightOffset before gap) =
      some (twoSites before other gap [2,1] after) := by
  simpa only [twoSites, rightOffset, leftOffset, List.length_append, width, List.append_assoc, Nat.add_assoc]
    using at_site (before ++ other ++ gap) after

private theorem check_pair {s m t : Wire} {a b : Move}
    (first : applyMove swapRules s a = some m) (second : applyMove swapRules m b = some t) :
    check swapRules s t [a,b] = true := by
  apply (ReachCertificate.check_true_iff ..).mpr
  simp [ReachCertificate.run, first, second]

/-- Both orders pass in DER-14901 for every choice of surrounding and intervening
words. They hold even when these contexts contain further redexes. -/
theorem disjoint_native (before gap after : Wire) :
    let s := twoSites before [1,2] gap [1,2] after
    let t := twoSites before [2,1] gap [2,1] after
    let a := leftOffset before
    let b := rightOffset before gap
    NativeAccept swapRules s t [a,b] ∧ NativeAccept swapRules s t [b,a] := by
  constructor
  · exact checker_accept_of_check_true (check_pair (at_left ..) (at_right _ _ _ _ rfl))
  · exact checker_accept_of_check_true (check_pair (at_right _ _ _ _ rfl) (at_left ..))

theorem move_lists_differ (before gap : Wire) :
    [leftOffset before, rightOffset before gap] ≠ [rightOffset before gap, leftOffset before] := by
  intro eq
  have h := congrArg (fun (c : List Move) => (c[0]?).map Prod.snd) eq
  simp [leftOffset, rightOffset] at h
  omega

/-- Equality compares the explicit maps on named marks, after fixing the raw
paired readout. This also supplies a witnessed groupoid 2-path. -/
theorem disjoint_transport (before gap after : Wire) :
    let both := disjoint_native before gap after
    swapTransport both.1 = swapTransport both.2 ∧
    Nonempty (WPath2 (swapTransport both.1) (swapTransport both.2)) := by
  let both := disjoint_native before gap after
  have equal := R7NativeBoundary.swapTransport_unique both.2 (swapTransport both.1) (fun _ => rfl)
  exact ⟨equal, ⟨wpath2_of_eq equal⟩⟩

/-- Reusing the first offset immediately encounters the new prefix 21. -/
theorem reused_offset_refused (before gap after : Wire) :
    let s := twoSites before [1,2] gap [1,2] after
    let t := twoSites before [2,1] gap [2,1] after
    let c := [leftOffset before, leftOffset before]
    Rewriting.Reach (Rewriting.inRules checkerRules) (encodeCheckerWord swapRules s t c)
      [.refuseMark] ∧ ¬ NativeAccept swapRules s t c := by
  have stale : applyMove swapRules (twoSites before [2,1] gap [1,2] after) (leftOffset before) =
      none := by
    simp [twoSites, leftOffset, applyMove, swapRules, ReachCertificate.stripPrefix]
  have failed : check swapRules (twoSites before [1,2] gap [1,2] after)
      (twoSites before [2,1] gap [2,1] after) [leftOffset before, leftOffset before] = false := by
    simp [check, ReachCertificate.run, at_left, stale]
  refine ⟨checker_refuse_of_check_false failed, ?_⟩
  intro accepted
  have good := (reachChecker_iff_check ..).mp accepted
  rw [failed] at good
  contradiction

/-- The fixture also checks the two distinct intermediate words. -/
theorem fixture_moves :
    applyMove swapRules [1,2,1,2] (0,0) = some [2,1,1,2] ∧
    applyMove swapRules [1,2,1,2] (0,2) = some [1,2,2,1] ∧
    NativeAccept swapRules [1,2,1,2] [2,1,2,1] [(0,0),(0,2)] ∧
    NativeAccept swapRules [1,2,1,2] [2,1,2,1] [(0,2),(0,0)] := by
  exact ⟨rfl, rfl, disjoint_native [] [] []⟩

/-- Each executable guard checks the last nonterminal tape and the first
terminal tape. Both terminal marks are irreducible in the source machine. -/
private def firstTerminalAt (c : List Move) (lastStep : Nat) (terminal : Mark) : Bool :=
  let tape := encodeCheckerWord swapRules [1,2,1,2] [2,1,2,1] c
  detRun (lastStep - 1) tape != [terminal] && detRun lastStep tape == [terminal]

#guard firstTerminalAt [(0,0),(0,2)] 969 .acceptMark
#guard firstTerminalAt [(0,2),(0,0)] 971 .acceptMark
#guard firstTerminalAt [(0,0),(0,0)] 518 .refuseMark

#print axioms at_site
#print axioms disjoint_native
#print axioms move_lists_differ
#print axioms disjoint_transport
#print axioms reused_offset_refused
#print axioms fixture_moves

end OmegaCodex.Computation.R7DisjointInterchange
