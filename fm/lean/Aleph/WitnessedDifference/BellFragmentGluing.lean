import WitnessedDifference.BellFragmentBoundary

/-!
DER-9165. Boundary-preserving gluing of the two DER-9161 Bell fragments.
For every shared B0/B1 numerator t the conditional-independence gluing of the
two explicit fragment joints is the four-bit joint d + p*chsh + t*b0*b1 at
scale 16*d (the division by the shared table cancels). It has the isotropic
report, keeps the shared moment 16*t, and is nonnegative exactly on the
common interval. The carrier, scaling and reconstruction interface are
supplied as in DER-9161.
-/
namespace WitnessedDifference.BellFragmentGluing

open WitnessedDifference
open WitnessedDifference.SignedBellReconstruction
open WitnessedDifference.BellFragmentBoundary

def bb (z : Assignment) : Int := sign z.b0 * sign z.b1

/-- The conditional-independence gluing of the two explicit fragments. The
    division by the shared table cancels; integer scale 16*d. -/
def glued (d p t : Int) : List (Assignment × Int) :=
  assignments.map fun z => (z, d + chsh z * p + bb z * t)

theorem glued_report (d p t : Int) : report (glued d p t) = isotropicReport d p := by
  unfold report isotropicReport
  congr <;> simp [glued, assignments, chsh, bb, sign, total, moment] <;> omega

theorem glued_boundary (d p t : Int) : moment bb (glued d p t) = 16*t := by
  simp [glued, assignments, chsh, bb, sign, moment]
  omega

theorem glued_nonneg_iff (d p t : Int) (hp : 0 ≤ p) :
    Nonnegative (glued d p t) ↔ 2*p - d ≤ t ∧ t ≤ d - 2*p := by
  simp only [Nonnegative, glued, assignments, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [chsh, bb, sign]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
    simp at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    refine ⟨?_, ?_⟩ <;> omega
  · rintro ⟨h0,h1⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp <;> omega

/-- Two pointwise facets: a0(b0+b1) - b0b1 ≤ 1 and a1(b0-b1) + b0b1 ≤ 1. -/
theorem boundary_bounds (ws : List (Assignment × Int)) (hn : Nonnegative ws) :
    moment (fun z => sign z.a0 * sign z.b0) ws + moment (fun z => sign z.a0 * sign z.b1) ws
        - moment bb ws ≤ total ws ∧
    moment (fun z => sign z.a1 * sign z.b0) ws - moment (fun z => sign z.a1 * sign z.b1) ws
        + moment bb ws ≤ total ws := by
  induction ws with
  | nil => decide
  | cons e rest ih =>
    have he := hn e List.mem_cons_self
    have ht := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    rcases e with ⟨⟨a0,a1,b0,b1⟩,w⟩
    rcases ht with ⟨h0,h1⟩
    refine ⟨?_, ?_⟩ <;>
      simp only [moment, total, List.map_cons, List.sum_cons] at * <;>
      cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      simp [bb, sign] at h0 h1 he ⊢ <;> omega

/-- Boundary-preserving version of the bridge: for each t separately. -/
theorem boundary_preserving_joint (d p t : Int) (hp : 0 ≤ p) :
    (∃ ws, report ws = isotropicReport d p ∧ Nonnegative ws ∧ moment bb ws = 16*t) ↔
      2*p - d ≤ t ∧ t ≤ d - 2*p := by
  constructor
  · rintro ⟨ws, hr, hn, hb⟩
    obtain ⟨h0, h1⟩ := boundary_bounds ws hn
    have ht := congrArg Report.scale hr
    have g00 := congrArg Report.gamma00 hr
    have g01 := congrArg Report.gamma01 hr
    have g10 := congrArg Report.gamma10 hr
    have g11 := congrArg Report.gamma11 hr
    change total ws = 16*d at ht
    change moment (fun z => sign z.a0 * sign z.b0) ws = 16*p at g00
    change moment (fun z => sign z.a0 * sign z.b1) ws = 16*p at g01
    change moment (fun z => sign z.a1 * sign z.b0) ws = 16*p at g10
    change moment (fun z => sign z.a1 * sign z.b1) ws = -16*p at g11
    refine ⟨?_, ?_⟩ <;> omega
  · intro h
    exact ⟨glued d p t, glued_report d p t, (glued_nonneg_iff d p t hp).mpr h, glued_boundary d p t⟩

/-- The two fragments accept the same t exactly when a nonnegative four-bit
    joint keeps that t. -/
theorem fragments_iff_boundary_preserving_joint (d p t : Int) (hp : 0 ≤ p) :
    (FirstFragment d p t ∧ SecondFragment d p t) ↔
      (∃ ws, report ws = isotropicReport d p ∧ Nonnegative ws ∧ moment bb ws = 16*t) := by
  rw [first_fragment_interval d p t hp, second_fragment_interval d p t hp,
    boundary_preserving_joint d p t hp]
  constructor
  · rintro ⟨⟨h0,_⟩,⟨_,h1⟩⟩
    exact ⟨h0, h1⟩
  · rintro ⟨h0,h1⟩
    exact ⟨⟨h0, by omega⟩, ⟨by omega, h1⟩⟩

open NoisyTriangleMarginals in
/-- Explicit fragment weights at total 8*d; dir = 1 for A0, -1 for A1. -/
def frag (dir d p t : Int) : NoisyTriangleMarginals.Weighted :=
  [false, true].flatMap fun a => [false, true].flatMap fun b0 => [false, true].map fun b1 =>
    ((a, b0, b1), d + p * sign a * (sign b0 + dir * sign b1) + t * sign b0 * sign b1)

open NoisyTriangleMarginals in
theorem frag_first_reports (d p t : Int) :
    FullReports (frag 1 d p t) (2*d) (d-p) (d-t) (d-p) := by
  unfold FullReports
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [frag, NoisyTriangleMarginals.total, count, m01, m12, m02, weight, sign] <;> omega

open NoisyTriangleMarginals in
theorem frag_second_reports (d p t : Int) :
    FullReports (frag (-1) d p t) (2*d) (d-p) (d-t) (d+p) := by
  unfold FullReports
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [frag, NoisyTriangleMarginals.total, count, m01, m12, m02, weight, sign] <;> omega

def marginalA0 (ws : List (Assignment × Int)) : NoisyTriangleMarginals.Weighted :=
  ws.map fun e => ((e.1.a0, e.1.b0, e.1.b1), e.2)
def marginalA1 (ws : List (Assignment × Int)) : NoisyTriangleMarginals.Weighted :=
  ws.map fun e => ((e.1.a1, e.1.b0, e.1.b1), e.2)

def cell (s x : NoisyTriangleMarginals.State) : Bool :=
  (x.1 == s.1) && (x.2.1 == s.2.1) && (x.2.2 == s.2.2)

open NoisyTriangleMarginals in
/-- Every cell of each triple marginal of the glued joint is twice the fragment cell. -/
theorem glued_marginals (d p t : Int) (s : State) :
    count (cell s) (marginalA0 (glued d p t)) =
      2 * count (cell s) (frag 1 d p t) ∧
    count (cell s) (marginalA1 (glued d p t)) =
      2 * count (cell s) (frag (-1) d p t) := by
  rcases s with ⟨a,b0,b1⟩
  refine ⟨?_, ?_⟩ <;> cases a <;> cases b0 <;> cases b1 <;>
    simp [cell, marginalA0, marginalA1, glued, frag, assignments, count, weight, chsh, bb, sign] <;>
    omega

#print axioms glued_report
#print axioms glued_boundary
#print axioms glued_nonneg_iff
#print axioms boundary_bounds
#print axioms boundary_preserving_joint
#print axioms fragments_iff_boundary_preserving_joint
#print axioms frag_first_reports
#print axioms frag_second_reports
#print axioms glued_marginals

end WitnessedDifference.BellFragmentGluing
