import Aleph.«0.4.1.13.4.FiniteObstruction»
import Aleph.«0.8.6.0.0.ProposalFidelityCore»

/-!
# PFP 007 — ExecutableLessons
Source: `ANA-050-PFP/007_pfp_executable_lessons_and_evidence_boundaries/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: ac2859bc930a3c0a7097d1d6114653e3768c083f
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

G007-02,03,12: exact normalized triangle and the sign mutant that survives the cycle check. Scaling is explicit and preserves all coordinates, not just the period.

Retained obligations / evidence (not implied by the Lean fragment):
G007-01,04–11,13–14 retain source routes, source-bound historical receipts and instructional boundaries. Keep legacy Expressivity.lean, GrammarCeiling.lean, GrammarDepthCeiling.lean and axiom reports; their actual declarations are not replaced by the worksheet. No learner-effect claim.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.plaquette_d1_d0
#check Aleph.Discovery.Pfp.tri_isPhi_three
#check Aleph.Discovery.Pfp.violatesOn_iff
#check Aleph.Discovery.Pfp.clean_scan_iff_preserves

namespace PFPReview.F007

/-- §3: scale the rational example by 3. The report (1,1,1) stands for
(1/3,1/3,1/3); potential (0,1,2) stands for (0,1/3,2/3). -/
def delta (a b c : Int) : Int × Int × Int := (b-a,c-b,a-c)
def subtract (x y : Int × Int × Int) : Int × Int × Int :=
  (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)
def cycle (x : Int × Int × Int) : Int := x.1 + x.2.1 + x.2.2

theorem potential_shift (a b c k : Int) :
    delta (a+k) (b+k) (c+k) = delta a b c := by
  have h1 : b+k-(a+k) = b-a := by omega
  have h2 : c+k-(b+k) = c-b := by omega
  have h3 : a+k-(c+k) = a-c := by omega
  simp [delta,h1,h2,h3]

theorem differential_cycle_zero (a b c : Int) :
    cycle (delta a b c) = 0 := by
  simp [cycle,delta]
  omega

theorem lesson_coordinates :
    subtract (1,1,1) (delta 0 1 2) = (0,0,3) := by decide

theorem wrong_sign_same_cycle :
    cycle (subtract (1,1,1) (delta 0 1 2)) =
    cycle (subtract (1,1,1) (delta 0 (-1) (-2))) := by decide

theorem coordinate_check_rejects_mutant :
    subtract (1,1,1) (delta 0 (-1) (-2)) ≠ (0,0,3) := by decide

end PFPReview.F007
