import Aleph.«0.4.1.13.4.FiniteObstruction»

/-!
# PFP 005 — PractitionerManual
Source: `ANA-050-PFP/005_pfp_practitioners_field_manual/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: e28c9eb473a58c999476c370ab193886886ddb92
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

G005-01–03 weighted triangle and claim replacement. Minimality is already certified by Aleph tri_isPhi_three rather than redefined with a single-edge score. G005-06,12,17–18: abstract atomic score/rollback contract.

Retained obligations / evidence (not implied by the Lean fragment):
G005-04,05,07–19 native routing, exact-type parser, concrete snapshots, capstone and educational evidence must be retained. The abstract cut is not the actual Python governor. No replay of original session performed.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.triEdges
#check Aleph.Discovery.Pfp.tri_cost_zero_proposal
#check Aleph.Discovery.Pfp.tri_cost_optimal_proposal
#check Aleph.Discovery.Pfp.tri_dual_balanced
#check Aleph.Discovery.Pfp.tri_isPhi_three
#check Aleph.Discovery.Pfp.report_replacement_changes_question
#check Aleph.Discovery.Pfp.cycle_lower_bound
#check Aleph.Discovery.Pfp.cycle_attainment
#check Aleph.Discovery.Pfp.exact_of_isPhi_zero

namespace PFPReview.F005

/-- §2–4: the signed triangle is expressed in units of one. Every
potential change has zero sum. These are exact coordinate calculations. -/
def period (c : Int × Int × Int) : Int := c.1 + c.2.1 + c.2.2

def residual (c : Int × Int × Int) (a b d : Int) : Int × Int × Int :=
  (c.1 - (b-a), c.2.1 - (d-b), c.2.2 - (a-d))

theorem residual_period (c : Int × Int × Int) (a b d : Int) :
    period (residual c a b d) = period c := by
  rcases c with ⟨x,y,z⟩
  simp [period, residual]
  omega

theorem repaired_claims_exact : residual (-2,1,1) 0 (-2) (-1) = (0,0,0) := by decide

/-- Weighted residual uses the source weights (1,2,3). In the exact
manual fixture, replacing claims is a separate operation from re-gauging. -/
def weighted (r : Int × Int × Int) : Nat :=
  r.1.natAbs + 2 * r.2.1.natAbs + 3 * r.2.2.natAbs

theorem manual_zero_cost : weighted (residual (1,1,1) 0 0 0) = 6 := by decide
theorem manual_optimal_witness : weighted (residual (1,1,1) 0 (-2) (-1)) = 3 := by decide
theorem manual_replacement_cost_zero : weighted (residual (-2,1,1) 0 (-2) (-1)) = 0 := by decide

/-- §4–5: a replacement is committed only on a complete candidate and a
non-increasing supplied checked score. Scoring failure is a refusal. -/
def cut {C : Type} (score : C → Option Nat) (old candidate : C) : C :=
  match score old, score candidate with
  | some m, some n => if n ≤ m then candidate else old
  | _, _ => old

theorem cut_rollback_on_error {C : Type} (score : C → Option Nat)
    (old candidate : C) (h : score candidate = none) :
    cut score old candidate = old := by
  unfold cut
  rw [h]
  cases score old <;> rfl

theorem cut_increase_refused {C : Type} (score : C → Option Nat)
    (old candidate : C) (m n : Nat) (hm : score old = some m)
    (hn : score candidate = some n) (h : m < n) :
    cut score old candidate = old := by
  simp [cut, hm, hn, Nat.not_le_of_gt h]

theorem cut_stationary_can_change_claims :
    cut (fun _ : Bool => some 3) false true = true := by decide

end PFPReview.F005
